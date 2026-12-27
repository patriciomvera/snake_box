import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s37360 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506559) (lf 7453250294686092181516) (lf 90117)) (node (lf 30239321546787) (lf 119852807815192) (lf 909835988728627270) (lf 30239321546787)) (node (lf 5704933443) (lf 11543314486) (lf 5704933443) (lf 5704933443)) (node (lf 1085498367919587504) (lf 1144040757645852744) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1206973497100812292) (lf 139646432772107) (lf 7969903248337021779988) (lf 1206973497100812292)) (node (lf 12819226795) (lf 10469769256) (lf 12819226795) (lf 12819226795)) (node (lf 1777876) (lf 1053962171115716698) (lf 1777876) (lf 1777876)) (node (lf 140204243271902) (lf 9372062998708729348180) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 7748434236364146507923) (lf 6711509003) (lf 6125057710773940551712) (lf 7748434236364146507923)) (node (lf 106115691389089) (lf 1053958871507091540) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913024067) (lf 128649974775862) (lf 6913024067) (lf 6913024067)) (node (lf 3162411) (lf 1144050653250650212) (lf 3162411) (lf 3162411))) (node (node (lf 990879889489084556) (lf 1144046255204073483) (lf 882806693175001126) (lf 990879889489084556)) (node (lf 99739700883462732043010058) (lf 136352327729192) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458493610) (lf 131954281152608) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3539287) (lf 1103489672657010736) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1204359) (lf 9060401176) (lf 8781559983183671934988) (lf 1204359)) (node (lf 26940786663461) (lf 136347495530520) (lf 1044943977952362558) (lf 26940786663461)) (node (lf 1531270608053633044) (lf 119859653738586) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023603) (lf 136347495612492) (lf 2023603) (lf 2023603))) (node (node (lf 9961593105864873607178) (lf 12886007862) (lf 8191093041535610290198) (lf 9961593105864873607178)) (node (lf 132504104607917) (lf 131952939335792) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510733373595) (lf 1117021361992040554) (lf 121510733373595) (lf 121510733373595)) (node (lf 3514795) (lf 1053968763756265558) (lf 3514795) (lf 3514795))) (node (node (lf 47830433718291) (lf 1117009263874179083) (lf 7969885240535582031904) (lf 47830433718291)) (node (lf 14161584323) (lf 139648446742624) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 1117024657037197366) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408183) (lf 1103490769752735756) (lf 3408183) (lf 3408183))) (node (node (lf 12819112095) (lf 136349911810072) (lf 8191246172719034187814) (lf 12819112095)) (node (lf 1495239061920104516) (lf 126450682921000) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826572574767) (lf 1144050657679884408) (lf 69826572574767) (lf 69826572574767)) (node (lf 3375461) (lf 1103500669115629636) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483134469) (lf 10470088758) (lf 1044923084412551188) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 119853479051288) (lf 1044957172494745668) (lf 8633859947400709554314)) (node (lf 52232775721031) (lf 131952938975304) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 139646433263692) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 139647037456438) (lf 1071957876451164182) (lf 1187857)) (node (lf 11437512784544503578646) (lf 116561118724180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690001999) (lf 6711476278) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211535) (lf 1117012562409193562) (lf 3211535) (lf 3211535))) (node (node (lf 2214797335) (lf 119856096378970) (lf 855785095276511268) (lf 2214797335)) (node (lf 14228693186) (lf 12886310952) (lf 14228693186) (lf 14228693186)) (node (lf 9076870068535266394310) (lf 119859653066828) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227975) (lf 1103489670912180246) (lf 3227975) (lf 3227975))) (node (node (lf 106113677893777) (lf 11543347224) (lf 891813893100847152) (lf 106113677893777)) (node (lf 14027448523) (lf 126450683002920) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735759) (lf 1053958868151468104) (lf 140203907735759) (lf 140203907735759)) (node (lf 3244399) (lf 6124985642184786214924) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4899282961) (lf 136349911810059) (lf 7969786154746709934100) (lf 4899282961)) (node (lf 1433647) (lf 1117019159478976536) (lf 1044957173300052048) (lf 1433647)) (node (lf 66526963769431) (lf 1035944474071318612) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933496) (lf 8855419056655101018196) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14027202705) (lf 9060401224) (lf 8191327228716233981974) (lf 14027202705)) (node (lf 104465551409306) (lf 126454307012680) (lf 104465551409306) (lf 104465551409306)) (node (lf 1144036915530023070) (lf 1053958868151468086) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3244315) (lf 1080990361923141728) (lf 3244315) (lf 3244315))) (node (node (lf 120407060603027) (lf 139646433230859) (lf 1044943976207532068) (lf 120407060603027)) (node (lf 126457193447558) (lf 116553870131240) (lf 126457193447558) (lf 126457193447558)) (node (lf 58830516477995) (lf 119859653066838) (lf 58830516477995) (lf 58830516477995)) (node (lf 3178833) (lf 134705745002532) (lf 3178833) (lf 3178833))) (node (node (lf 15235063971) (lf 131948911968280) (lf 7969930285327948841008) (lf 15235063971)) (node (lf 62128917192781) (lf 139646433230888) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 1080983764853276744) (lf 62129856716849) (lf 62129856716849)) (node (lf 3252619) (lf 7969669056758351577100) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155659) (lf 10470088728) (lf 8191147079233580695564) (lf 155659)) (node (lf 56628540153895) (lf 128649974579224) (lf 127556637884486) (lf 56628540153895)) (node (lf 5839151123) (lf 119858310889526) (lf 5839151123) (lf 5839151123)) (node (lf 974931) (lf 1117024657037197384) (lf 974931) (lf 974931))) (node (node (lf 95118293049477) (lf 11543314443) (lf 7010456384819777716246) (lf 95118293049477)) (node (lf 16040583343) (lf 136349911810088) (lf 16040583343) (lf 16040583343)) (node (lf 16644776148) (lf 11543543904) (lf 16644776148) (lf 16644776148)) (node (lf 1148553160883421374) (lf 1117012562409111638) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1677893637) (lf 136347495530507) (lf 6494001599448057430048) (lf 1677893637)) (node (lf 106115624272048) (lf 10469769302) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007363) (lf 126450683117622) (lf 15504007363) (lf 15504007363)) (node (lf 3326251) (lf 9372063008604333998182) (lf 3326251) (lf 3326251))) (node (node (lf 2214846491) (lf 10469310488) (lf 972878685722574886) (lf 2214846491)) (node (lf 120410416439491) (lf 5771952168) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906726061) (lf 128655746220132) (lf 15906726061) (lf 15906726061)) (node (lf 3473755) (lf 134705745100848) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335435) (lf 9060483096) (lf 5903633724897170210836) (lf 1335435)) (node (lf 1333091880732508196) (lf 1035944469373550616) (lf 7674737355146901635140) (lf 1333091880732508196)) (node (lf 119311307530389) (lf 128655746760810) (lf 119311307530389) (lf 119311307530389)) (node (lf 1108019663920054450) (lf 1053962166686400588) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1433745) (lf 116557292929078) (lf 7305658333195195957270) (lf 1433745)) (node (lf 1080961229026328720) (lf 10469572662) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 999920078253867210) (lf 12885491766) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211529) (lf 1117021358502264918) (lf 3211529) (lf 3211529))) (node (node (lf 47830836371475) (lf 9060483158) (lf 7969930276531855818784) (lf 47830836371475)) (node (lf 15235342531) (lf 136349911810148) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777123) (lf 116561118134344) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211583) (lf 134705744805900) (lf 3211583) (lf 3211583))) (node (node (lf 14966579355) (lf 4832165912) (lf 8191291208715307974694) (lf 14966579355)) (node (lf 1495239061920055308) (lf 139646433067048) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826438324271) (lf 6443073608) (lf 69826438324271) (lf 69826438324271)) (node (lf 3506533) (lf 1103500669249847366) (lf 3506533) (lf 3506533)))) (node (node (node (lf 10000375941) (lf 10469572619) (lf 7231862348601457147924) (lf 10000375941)) (node (lf 95119232770189) (lf 6711672856) (lf 8191291226307494019142) (lf 95119232770189)) (node (lf 52232641470487) (lf 11543429196) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114783975) (lf 1117021358502264908) (lf 17114783975) (lf 17114783975))) (node (node (lf 5435957261) (lf 116561118134283) (lf 7674728322658879438870) (lf 5435957261)) (node (lf 16644571321) (lf 12886179940) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701855) (lf 136347495497782) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326223) (lf 9371981937213971415130) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233365) (lf 1117012562409111563) (lf 972878685588357156) (lf 48930482233365)) (node (lf 116561454579844) (lf 11543429160) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870068535266164902) (lf 128655746220108) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408201) (lf 1103475377529241626) (lf 3408201) (lf 3408201))) (node (node (lf 864779649745649808) (lf 11543543832) (lf 127555698294832) (lf 864779649745649808)) (node (lf 13893198023) (lf 139646433148968) (lf 13893198023) (lf 13893198023)) (node (lf 131407411994799) (lf 119852807929928) (lf 131407411994799) (lf 131407411994799)) (node (lf 3375473) (lf 7010429357724455305228) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1188989886728896516) (lf 12886007848) (lf 972878684514615316) (lf 1188989886728896516)) (node (lf 7449485359) (lf 1144042956669141016) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882073) (lf 1144030865128407124) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007261) (lf 1117009263874277460) (lf 2007261) (lf 2007261))) (node (node (lf 1812111379) (lf 9060515912) (lf 7969732114849716273178) (lf 1812111379)) (node (lf 1432213954964602910) (lf 139648446742600) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 53332287299617) (lf 6443155510) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178785) (lf 1117021358502264928) (lf 3178785) (lf 3178785))) (node (node (lf 8043492070650799079562) (lf 136348770959460) (lf 8191291207615796346916) (lf 8043492070650799079562)) (node (lf 48933166964805) (lf 6711328808) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630361895557480490) (lf 131954281152598) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3293521) (lf 134702523793446) (lf 3293521) (lf 3293521))) (node (node (lf 15235113123) (lf 116561118134296) (lf 882809992917844030) (lf 15235113123)) (node (lf 101553310987325458780586000) (lf 136347495727144) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 202317723467824) (lf 126450683084872) (lf 202317723467824) (lf 202317723467824)) (node (lf 3449251) (lf 7453178237092054122508) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 11542921227) (lf 127555697999884) (lf 548883)) (node (lf 10847144912193109426215) (lf 116553870311448) (lf 127557308973136) (lf 10847144912193109426215)) (node (lf 14698569923) (lf 128654404042806) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 116554675683404) (lf 679987) (lf 679987))) (node (node (lf 774704907278172292) (lf 119858310889483) (lf 7305631311597431685142) (lf 774704907278172292)) (node (lf 1369121227842846736) (lf 11544002632) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 50033349713947) (lf 139649520484448) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227907) (lf 128649974775894) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670533) (lf 116554004594699) (lf 1044926383752790048) (lf 117108525670533)) (node (lf 1597507) (lf 136349911810134) (lf 1597507) (lf 1597507)) (node (lf 1053968771877191842) (lf 139646433263670) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3309873) (lf 9372063014101892137072) (lf 3309873) (lf 3309873))) (node (node (lf 2080595991) (lf 10469572632) (lf 7969849215037097885734) (lf 2080595991)) (node (lf 1053955576127045770) (lf 131948912115752) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856929895) (lf 1080990367291932774) (lf 62129856929895) (lf 62129856929895)) (node (lf 3318163) (lf 134704134553680) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 126450682494987) (lf 7674521155976508391444) (lf 1597603)) (node (lf 1342130966160039946) (lf 6443155480) (lf 7674755369545411149892) (lf 1342130966160039946)) (node (lf 121510599237781) (lf 11543347272) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523817079) (lf 126450683084876) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695883) (lf 9060483126) (lf 828759098526138390) (lf 1695883)) (node (lf 450611) (lf 10469802038) (lf 450611) (lf 450611)) (node (lf 999919527894007962) (lf 128655746220086) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326217) (lf 119853479100506) (lf 3326217) (lf 3326217))) (node (node (lf 10256777044239291965458) (lf 126450683002891) (lf 7305658340891777351716) (lf 10256777044239291965458)) (node (lf 1613893) (lf 1144040759659315302) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 12885721160) (lf 131407277777095) (lf 131407277777095)) (node (lf 3350935) (lf 134702523645972) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 6442778648) (lf 1044957170481479718) (lf 1318945)) (node (lf 6376005711) (lf 116554944118824) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332299202606) (lf 131948912148552) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3424615) (lf 134705745363024) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221666949) (lf 116558702215179) (lf 1044925283435839508) (lf 13221666949)) (node (lf 130304007577765) (lf 139646433230872) (lf 1044953874094030918) (lf 130304007577765)) (node (lf 103367511432038939215151126) (lf 126455380754508) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 25233924214) (lf 981901273039814740) (lf 25233924214) (lf 25233924214))) (node (node (lf 3288604689) (lf 12885721099) (lf 7969885235038023893014) (lf 3288604689)) (node (lf 12819259563) (lf 136352328024184) (lf 12819259563) (lf 12819259563)) (node (lf 105785658223678075989245982) (lf 6711509046) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211543) (lf 9372026973210245202010) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 6711672843) (lf 1044939578160955428) (lf 1269787)) (node (lf 56630687883331) (lf 126455380754472) (lf 56630687883331) (lf 56630687883331)) (node (lf 136355549880550) (lf 981901279884951636) (lf 136355549880550) (lf 136355549880550)) (node (lf 3195211) (lf 134702523744288) (lf 3195211) (lf 3195211))) (node (node (lf 2617548835) (lf 139649520484376) (lf 7674728336952530599984) (lf 2617548835)) (node (lf 16040714439) (lf 1080983764853276712) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452463) (lf 128649974693960) (lf 140203773452463) (lf 140203773452463)) (node (lf 3482023) (lf 7674512144379207122956) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 9060401192) (lf 7453367392674450538516) (lf 221195)) (node (lf 4228243495) (lf 11544002600) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865737) (lf 126455380754518) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826438225983) (lf 1117009263874310228) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403094675) (lf 131950455947336) (lf 8191120065332397817882) (lf 10403094675)) (node (lf 12953575583) (lf 10469802060) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738332016672) (lf 136347495612470) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326241) (lf 1144050653250650208) (lf 3326241) (lf 3326241))) (node (node (lf 121506572230805) (lf 1117019159478976523) (lf 1044957170347261988) (lf 121506572230805)) (node (lf 5973286983) (lf 139646432886824) (lf 5973286983) (lf 5973286983)) (node (lf 131407546245291) (lf 119859653148762) (lf 131407546245291) (lf 131407546245291)) (node (lf 3424597) (lf 1103496269055787046) (lf 3424597) (lf 3424597))) (node (node (lf 6778331173) (lf 12885721112) (lf 127556101013566) (lf 6778331173)) (node (lf 14027440272) (lf 1117019159478976552) (lf 14027440272) (lf 14027440272)) (node (lf 132507192074449) (lf 139646433230920) (lf 132507192074449) (lf 132507192074449)) (node (lf 3187075) (lf 7453223273088327909388) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 4832034827) (lf 7969885229540465754124) (lf 1138821)) (node (lf 1035923583015338118) (lf 6711509016) (lf 127558248497246) (lf 1035923583015338118)) (node (lf 46734814781461) (lf 12886310984) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007251) (lf 1117009263874179148) (lf 2007251) (lf 2007251))) (node (node (lf 385035) (lf 128654404042763) (lf 6125057705276382412822) (lf 385035)) (node (lf 106114751783085) (lf 11544002656) (lf 106114751783085) (lf 106114751783085)) (node (lf 1558295504352788506) (lf 139649520484452) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326211) (lf 126450683117654) (lf 3326211) (lf 3326211))) (node (node (lf 116558232961156) (lf 116554944118795) (lf 127555698163744) (lf 116558232961156)) (node (lf 6644359235) (lf 10469802080) (lf 6644359235) (lf 6644359235)) (node (lf 1603336999258325028) (lf 1144040757645852726) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473717) (lf 1103472078054785036) (lf 3473717) (lf 3473717))) (node (node (lf 6375596055) (lf 119857237147672) (lf 8191237165519779430438) (lf 6375596055)) (node (lf 44535388921925) (lf 5771984936) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574823) (lf 1117021363334217834) (lf 69826572574823) (lf 69826572574823)) (node (lf 3440993) (lf 1103512763341062206) (lf 3440993) (lf 3440993)))) (node (node (node (lf 172037) (lf 136348770959384) (lf 7969687075554907602964) (lf 172037)) (node (lf 11611234467) (lf 131948912230424) (lf 1044949475913236548) (lf 11611234467)) (node (lf 9003002018649834406036) (lf 11543511112) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800679) (lf 126450683117644) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433759) (lf 126453166161974) (lf 936849887629803542) (lf 1433759)) (node (lf 303125) (lf 136349911810102) (lf 303125) (lf 303125)) (node (lf 121510666338460) (lf 116553870278710) (lf 121510666338460) (lf 121510666338460)) (node (lf 3260685) (lf 1117012562409160794) (lf 3260685) (lf 3260685))) (node (node (lf 10604437638) (lf 139647037456470) (lf 828759099465662500) (lf 10604437638)) (node (lf 55531042086981) (lf 1117024659453182064) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608413863) (lf 136352327729224) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227973) (lf 1103512760522489876) (lf 3227973) (lf 3227973))) (node (node (lf 10625756950164884619280) (lf 136347495235608) (lf 127555698245674) (lf 10625756950164884619280)) (node (lf 7449731147) (lf 1144030862041055272) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090831) (lf 981901273039798344) (lf 132507192090831) (lf 132507192090831)) (node (lf 3441003) (lf 5534689831825006821388) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1368199) (lf 10469769227) (lf 7969741118750436147220) (lf 1368199)) (node (lf 1062946280693907620) (lf 136347495727128) (lf 1044949476315889738) (lf 1062946280693907620)) (node (lf 48934106603593) (lf 116559775973460) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775456441) (lf 1117009263874195540) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11879456909) (lf 136352327729163) (lf 7969930271034297679894) (lf 11879456909)) (node (lf 12752142506) (lf 10469687368) (lf 12752142506) (lf 12752142506)) (node (lf 122610177917086) (lf 136347495530550) (lf 122610177917086) (lf 122610177917086)) (node (lf 3326231) (lf 131948912345184) (lf 3326231) (lf 3326231))) (node (node (lf 87421711769747) (lf 128649974775819) (lf 1044942876695887908) (lf 87421711769747)) (node (lf 12027736550504854511682) (lf 139649520484392) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16644964585) (lf 1053958873923010644) (lf 16644964585) (lf 16644964585)) (node (lf 3391821) (lf 134702523777060) (lf 3391821) (lf 3391821))) (node (node (lf 6644097059) (lf 5771804696) (lf 7674737344151785357360) (lf 6644097059)) (node (lf 53331750412365) (lf 126450683084840) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762365821102) (lf 119853210615880) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3424627) (lf 8781316788803793485836) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1269899) (lf 126453166161960) (lf 7969885233938512265236) (lf 1269899)) (node (lf 11879702695) (lf 10469605416) (lf 11879702695) (lf 11879702695)) (node (lf 53332287234073) (lf 139649520484438) (lf 53332287234073) (lf 53332287234073)) (node (lf 140204310388959) (lf 8855491114249139077204) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12013723795) (lf 136348770959432) (lf 936849887898239002) (lf 12013723795)) (node (lf 17114325167) (lf 136349911810124) (lf 17114325167) (lf 17114325167)) (node (lf 7181475939) (lf 1080983764853276726) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 1117021358502264932) (lf 3260711) (lf 3260711))) (node (node (lf 121506840682637) (lf 1117021358502264843) (lf 7305703377987562766374) (lf 121506840682637)) (node (lf 5973352521) (lf 12885606440) (lf 5973352521) (lf 5973352521)) (node (lf 131407411765419) (lf 1144034165005467738) (lf 131407411765419) (lf 131407411765419)) (node (lf 3359063) (lf 134702523826218) (lf 3359063) (lf 3359063))) (node (node (lf 11074289796) (lf 136352327729176) (lf 972885284000301124) (lf 11074289796)) (node (lf 16107839632) (lf 1144042956669141032) (lf 16107839632) (lf 16107839632)) (node (lf 132507057856689) (lf 139646433263688) (lf 132507057856689) (lf 132507057856689)) (node (lf 3383707) (lf 828753600296828940) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 9060024331) (lf 7674611223571009454092) (lf 155653)) (node (lf 56627600613411) (lf 6443040792) (lf 936857586492899398) (lf 56627600613411)) (node (lf 5704933395) (lf 11543347254) (lf 5704933395) (lf 5704933395)) (node (lf 1085498367919390896) (lf 1080992560946430024) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9887797105876965343236) (lf 11543830582) (lf 7969930269934786052116) (lf 9887797105876965343236)) (node (lf 16040452267) (lf 10469802024) (lf 16040452267) (lf 16040452267)) (node (lf 16644776148) (lf 1080983768879988826) (lf 16644776148) (lf 16644776148)) (node (lf 140204243271870) (lf 119853479051350) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1220629) (lf 126450682920971) (lf 6493992592248802672672) (lf 1220629)) (node (lf 106115691323553) (lf 1080980469271363668) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913024035) (lf 131948912312374) (lf 6913024035) (lf 6913024035)) (node (lf 3195179) (lf 9150639029324633423974) (lf 3195179) (lf 3195179))) (node (node (lf 990878240020267148) (lf 1144050653854679160) (lf 891813892429758502) (lf 990878240020267148)) (node (lf 99740291179273090748661770) (lf 139650862661672) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1062978719843958954) (lf 136352327729248) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3359067) (lf 1103490772168654896) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335431) (lf 9328836632) (lf 7969930265536739541004) (lf 1335431)) (node (lf 2751782949) (lf 116554004594712) (lf 7969930293024530235454) (lf 2751782949)) (node (lf 1531272257522401300) (lf 12886311008) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1859795) (lf 139646433149004) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 12885344267) (lf 1044925283570057238) (lf 1187979)) (node (lf 132503030833297) (lf 136350985846904) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245066955) (lf 1144042959756312682) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 1117019159478976598) (lf 3547567) (lf 3547567))) (node (node (lf 30238650343447) (lf 1144030862645379156) (lf 1044943975939096608) (lf 30238650343447)) (node (lf 15235326147) (lf 126454307012708) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219142) (lf 1144046255204073526) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424567) (lf 1103492968776024076) (lf 3424567) (lf 3424567))) (node (node (lf 14966595743) (lf 139648446742552) (lf 1044943976341749798) (lf 14966595743)) (node (lf 12248998395249496195084) (lf 128649974612008) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 69826438324327) (lf 116553870311496) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391845) (lf 134705745264708) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630618117) (lf 10469425163) (lf 6125057704176870785044) (lf 4630618117)) (node (lf 97318390292645) (lf 1080983764853276696) (lf 7674755370644922777670) (lf 97318390292645)) (node (lf 52232775720983) (lf 136350985551944) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 1080990361923141708) (lf 7986667575) (lf 7986667575))) (node (node (lf 139277) (lf 12886007880) (lf 7969849206241004863510) (lf 139277)) (node (lf 11437512780695877238806) (lf 12886179926) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701911) (lf 126450682888246) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244303) (lf 1144034160576069722) (lf 3244303) (lf 3244303))) (node (node (lf 48930482233367) (lf 1035947770123173978) (lf 882806693040783396) (lf 48930482233367)) (node (lf 116561454579844) (lf 11543314472) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870068535266394278) (lf 12885688396) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260743) (lf 1103490770423824406) (lf 3260743) (lf 3260743))) (node (node (lf 864779649745649808) (lf 11543429144) (lf 909828291610361904) (lf 864779649745649808)) (node (lf 14027448519) (lf 128649974693928) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735727) (lf 1080980466318344264) (lf 140203907735727) (lf 140203907735727)) (node (lf 3285391) (lf 6272559594774731063308) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4899282969) (lf 139648446816382) (lf 882806691967041556) (lf 4899282969)) (node (lf 3288719403) (lf 1144040757645852696) (lf 8781650092559614853200) (lf 3288719403)) (node (lf 53332287348761) (lf 1053958872580833364) (lf 53332287348761) (lf 53332287348761)) (node (lf 1121531563521802424) (lf 9150566961834990714964) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 936845490254913676) (lf 9328836680) (lf 1044953870872805398) (lf 936845490254913676)) (node (lf 1564735) (lf 128653330301000) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 1117009263874179126) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277083) (lf 1117019159478976608) (lf 3277083) (lf 3277083))) (node (node (lf 14698127515) (lf 126450683117579) (lf 8191264186018032074788) (lf 14698127515)) (node (lf 126457663250566) (lf 5771804712) (lf 126457663250566) (lf 126457663250566)) (node (lf 1630363545429098570) (lf 12885688406) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3211601) (lf 1103512761596231716) (lf 3211601) (lf 3211601))) (node (node (lf 11476983971) (lf 136347495350296) (lf 8191291214212866113584) (lf 11476983971)) (node (lf 62127843418129) (lf 126450683117608) (lf 62127843418129) (lf 62127843418129)) (node (lf 202317723713616) (lf 1117012562409111624) (lf 202317723713616) (lf 202317723713616)) (node (lf 3375481) (lf 6272586616372495335436) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286731) (lf 10469179403) (lf 882806691430170636) (lf 286731)) (node (lf 56628540203047) (lf 131948912115736) (lf 936859785516154954) (lf 56628540203047)) (node (lf 14698586323) (lf 11543511094) (lf 14698586323) (lf 14698586323)) (node (lf 974899) (lf 1144046255204073544) (lf 974899) (lf 974899))) (node (node (lf 702640716170477700) (lf 11543347211) (lf 8191048005539336503318) (lf 702640716170477700)) (node (lf 1450033) (lf 139648446742568) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 126455380754528) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 1144034160575987798) (lf 3162371) (lf 3162371))) (node (node (lf 5704458261) (lf 136348770959436) (lf 828753601639006240) (lf 5704458261)) (node (lf 106115624272032) (lf 10469802070) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007331) (lf 128649974808630) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 9150666053121420951658) (lf 3178801) (lf 3178801))) (node (node (lf 2214846487) (lf 11544002584) (lf 999900283486847014) (lf 2214846487)) (node (lf 129206509461699) (lf 6443040808) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175177901) (lf 136352327729252) (lf 16175177901) (lf 16175177901)) (node (lf 3490139) (lf 134702926594110) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597579) (lf 6442647563) (lf 6124994653782087483412) (lf 1597579)) (node (lf 1400875) (lf 1053958868151468056) (lf 7969885260326791331908) (lf 1400875)) (node (lf 121510330785989) (lf 131954281644144) (lf 121510330785989) (lf 121510330785989)) (node (lf 2040053) (lf 1080983764853276748) (lf 2040053) (lf 2040053))) (node (node (lf 1695889) (lf 9060401206) (lf 7969741119849947774998) (lf 1695889)) (node (lf 8855301943827497320592) (lf 10469605430) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 999920078253867162) (lf 116561118134326) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227913) (lf 1117024657037197398) (lf 3227913) (lf 3227913))) (node (node (lf 10256632915856673923090) (lf 6443155467) (lf 1044949473497317408) (lf 10256632915856673923090)) (node (lf 14161633475) (lf 139648446742628) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 12885606472) (lf 128108608643271) (lf 128108608643271)) (node (lf 3244351) (lf 1103512759985618956) (lf 3244351) (lf 3244351))) (node (node (lf 12819095703) (lf 5100601368) (lf 1044949473899970598) (lf 12819095703)) (node (lf 1695823) (lf 116554004594728) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 6711509064) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539301) (lf 134705745281094) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074117765) (lf 10470088780) (lf 7305649324896429572116) (lf 11074117765)) (node (lf 130303739125925) (lf 126450683084824) (lf 1044949476047454278) (lf 130303739125925)) (node (lf 47834326425623) (lf 119858310889548) (lf 47834326425623) (lf 47834326425623)) (node (lf 139654621749478) (lf 1144042956669141068) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 270353) (lf 12885606411) (lf 7969876227838769135638) (lf 270353)) (node (lf 2031801) (lf 126456723374182) (lf 2031801) (lf 2031801)) (node (lf 69825364451415) (lf 139646433034294) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195157) (lf 8855491117547673960538) (lf 3195157) (lf 3195157))) (node (node (lf 5972893717) (lf 1144034161180262490) (lf 999900283352629284) (lf 5972893717)) (node (lf 14228693124) (lf 119858310889512) (lf 14228693124) (lf 14228693124)) (node (lf 9076870067985174806694) (lf 136352327729228) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457353) (lf 134702523695130) (lf 3457353) (lf 3457353))) (node (node (lf 105563922088080) (lf 128654404042776) (lf 1071957878195994672) (lf 105563922088080)) (node (lf 14966972619) (lf 119853210615848) (lf 14966972619) (lf 14966972619)) (node (lf 140203773485263) (lf 6443155528) (lf 140203773485263) (lf 140203773485263)) (node (lf 3408241) (lf 7231790286609372577804) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1188989886728962064) (lf 9060286504) (lf 999900282278887444) (lf 1188989886728962064)) (node (lf 3154468903) (lf 1117024657037197336) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332425) (lf 119858310889558) (lf 53332287332425) (lf 53332287332425)) (node (lf 1941725) (lf 1035944469373681748) (lf 1941725) (lf 1941725))) (node (node (lf 1812127763) (lf 9328951368) (lf 828753601236353050) (lf 1812127763)) (node (lf 11732696719070564040734) (lf 116558702215244) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1585320401457315920) (lf 6711590966) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211553) (lf 1144042956669141088) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397525) (lf 139646433263627) (lf 1044949473765752868) (lf 88521223397525)) (node (lf 4899528773) (lf 126450682740776) (lf 4899528773) (lf 4899528773)) (node (lf 13355938164155175485482) (lf 136352327729238) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3342673) (lf 1103489671985922086) (lf 3342673) (lf 3342673))) (node (node (lf 8338730055520019054755) (lf 12885606424) (lf 891817192172601406) (lf 8338730055520019054755)) (node (lf 101553901283135817486237712) (lf 139646433263656) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192107241) (lf 128649974775880) (lf 132507192107241) (lf 132507192107241)) (node (lf 3473785) (lf 7674539165976971395084) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548899) (lf 9060139032) (lf 7453340366678639755276) (lf 548899)) (node (lf 10847144912193109418018) (lf 5771984920) (lf 999917876880851032) (lf 10847144912193109418018)) (node (lf 14698569875) (lf 131952938975286) (lf 14698569875) (lf 14698569875)) (node (lf 1666396739890462770) (lf 116554944118860) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 253969) (lf 11543511051) (lf 7674566193072293806102) (lf 253969)) (node (lf 11216124826914795094032) (lf 11544002636) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1558297154224275530) (lf 126455380754532) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260675) (lf 131948912312406) (lf 3260675) (lf 3260675))) (node (node (lf 85771907383428) (lf 981901276059746388) (lf 882806692772347936) (lf 85771907383428)) (node (lf 4765294659) (lf 119857237196890) (lf 4765294659) (lf 4765294659)) (node (lf 195719848542276) (lf 1053968763756265526) (lf 195719848542276) (lf 195719848542276)) (node (lf 3375413) (lf 1103463281961631756) (lf 3375413) (lf 3375413))) (node (node (lf 4228112411) (lf 10469605400) (lf 7305793449980110340134) (lf 4228112411)) (node (lf 1053962173398212746) (lf 136347495497768) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 69826572574827) (lf 1117019164310962278) (lf 69826572574827) (lf 69826572574827)) (node (lf 3342687) (lf 134704671424600) (lf 3342687) (lf 3342687)))) (node (node (node (lf 7158066364012550996100) (lf 131950455947288) (lf 7969669061156398088212) (lf 7158066364012550996100)) (node (lf 10994736874783047434250) (lf 6711590936) (lf 1044946177378304068) (lf 10994736874783047434250)) (node (lf 119311307415701) (lf 116559775957064) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147495) (lf 128649974775884) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 6442893323) (lf 7969786155846221561878) (lf 1302663)) (node (lf 1466531) (lf 126454307012662) (lf 1466531) (lf 1466531)) (node (lf 14832853205) (lf 136352327729206) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 1035947767908532314) (lf 3178765) (lf 3178765))) (node (node (lf 86871553228934) (lf 128651921014870) (lf 7969741127546529169444) (lf 86871553228934)) (node (lf 46734412161093) (lf 1080992563899269226) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 126456722931784) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 1103490770289606676) (lf 3547567) (lf 3547567))) (node (node (lf 53328528793625) (lf 6711214104) (lf 1071984265803972646) (lf 53328528793625)) (node (lf 7449747535) (lf 1053958868151468072) (lf 7449747535) (lf 7449747535)) (node (lf 110621361574202983892762670) (lf 136347495530568) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3457383) (lf 1103512764549021776) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221798021) (lf 10470088790) (lf 828753600833699860) (lf 13221798021)) (node (lf 130304007577741) (lf 126450683117592) (lf 8781650087062056714310) (lf 130304007577741)) (node (lf 103367511405016791359471638) (lf 128654404042828) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 206716307161176) (lf 116554675699796) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5436088337) (lf 126456722931723) (lf 1044943975268007958) (lf 5436088337)) (node (lf 12819259547) (lf 139650862907518) (lf 12819259547) (lf 12819259547)) (node (lf 140202699612367) (lf 126450682921014) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227927) (lf 9372063002007264231514) (lf 3227927) (lf 3227927))) (node (node (lf 1270031589404983306) (lf 126452897726560) (lf 7674728330355460833316) (lf 1270031589404983306)) (node (lf 12027664488512367419458) (lf 128654404042792) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16108036326) (lf 116561118232660) (lf 16108036326) (lf 16108036326)) (node (lf 3293515) (lf 1103489671583268896) (lf 3293515) (lf 3293515))) (node (node (lf 2885984291) (lf 4832280600) (lf 7969876242132420296752) (lf 2885984291)) (node (lf 16040845519) (lf 1117012562409111592) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017742) (lf 131948912230472) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3506545) (lf 7969660049559096819724) (lf 3506545) (lf 3506545)))) (node (node (node (lf 352267) (lf 119855827861544) (lf 7674728321559367811092) (lf 352267)) (node (lf 7449468967) (lf 10469425192) (lf 7449468967) (lf 7449468967)) (node (lf 48933972287513) (lf 128654404042838) (lf 48933972287513) (lf 48933972287513)) (node (lf 1720444884563640414) (lf 1144030862041186388) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12013707411) (lf 131948912115723) (lf 7969786158045244817434) (lf 12013707411)) (node (lf 17114341567) (lf 126454307012684) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401054597152) (lf 119853210615862) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162407) (lf 1117019159478976612) (lf 3162407) (lf 3162407))) (node (node (lf 121506572230797) (lf 1117019160754192486) (lf 1071984265669754916) (lf 121506572230797)) (node (lf 48933703852101) (lf 12885491752) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307900137643) (lf 1053962172457893978) (lf 130307900137643) (lf 130307900137643)) (node (lf 3473749) (lf 1103500667102363686) (lf 3473749) (lf 3473749))) (node (node (lf 6778298373) (lf 126456722931736) (lf 891820490707484740) (lf 6778298373)) (node (lf 131955422773392) (lf 1144040757645852712) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507192074417) (lf 128649974808648) (lf 132507192074417) (lf 132507192074417)) (node (lf 3219847) (lf 7969732107153134878732) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 9060319256) (lf 8191246158425383026700) (lf 1204357)) (node (lf 126455045701766) (lf 126450682920984) (lf 130857454469230) (lf 126455045701766)) (node (lf 48933972254741) (lf 12886310988) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007219) (lf 1144030862041055308) (lf 2007219) (lf 2007219))) (node (node (lf 385055) (lf 131952938975243) (lf 6493992586751244533782) (lf 385055)) (node (lf 132503030849709) (lf 11544002660) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610379350227) (lf 1053968768185483366) (lf 122610379350227) (lf 122610379350227)) (node (lf 3350935) (lf 131948912345174) (lf 3350935) (lf 3350935))) (node (node (lf 954848892909928580) (lf 1035944471588290644) (lf 7674701306558673305632) (lf 954848892909928580)) (node (lf 6644392003) (lf 126454307012704) (lf 6644392003) (lf 6644392003)) (node (lf 195719848296484) (lf 1080992560946430006) (lf 195719848296484) (lf 195719848296484)) (node (lf 3506485) (lf 1103478675124649996) (lf 3506485) (lf 3506485))) (node (node (lf 6375858207) (lf 10469802008) (lf 1044942876830105638) (lf 6375858207)) (node (lf 44535388921869) (lf 119852807847976) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856897103) (lf 1144042961098489962) (lf 62129856897103) (lf 62129856897103)) (node (lf 3473761) (lf 1103490773510832196) (lf 3473761) (lf 3473761)))) (node (node (node (lf 303109) (lf 139647037456408) (lf 828750302298767380) (lf 303109)) (node (lf 129204227498147) (lf 136347495612440) (lf 8781587035567761784900) (lf 129204227498147)) (node (lf 9002984002601856041108) (lf 11543543880) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800663) (lf 128649974808652) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695903) (lf 131950455947318) (lf 972878684648833046) (lf 1695903)) (node (lf 169328146415636) (lf 139648446742582) (lf 169328146415636) (lf 169328146415636)) (node (lf 1826911) (lf 5771952182) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 1035947767908565082) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768341) (lf 139646433148939) (lf 7305703376888051138596) (lf 18143619768341)) (node (lf 55530505150469) (lf 1144046257217454192) (lf 55530505150469) (lf 55530505150469)) (node (lf 127008828350631) (lf 139650862661704) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342661) (lf 1103473178237517846) (lf 3342661) (lf 3342661))) (node (node (lf 1297089471455674384) (lf 139646432772120) (lf 7674737340853250474026) (lf 1297089471455674384)) (node (lf 6375989319) (lf 119852807929896) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090799) (lf 116554675683400) (lf 132507192090799) (lf 132507192090799)) (node (lf 3457387) (lf 5682263784414951669772) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1630343) (lf 10469801995) (lf 1044926382947483668) (lf 1630343)) (node (lf 1062946280693907596) (lf 139646433263640) (lf 8191327257303536304202) (lf 1062946280693907596)) (node (lf 66526426882133) (lf 981901278542774356) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775325369) (lf 981901273442500692) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14026940557) (lf 139650862661643) (lf 8191291199919214952470) (lf 14026940557)) (node (lf 12752142490) (lf 119857237147720) (lf 12752142490) (lf 12752142490)) (node (lf 139652943790238) (lf 116554004594742) (lf 139652943790238) (lf 139652943790238)) (node (lf 3522841) (lf 136347495727200) (lf 3522841) (lf 3522841))) (node (node (lf 10671595675) (lf 136347495694347) (lf 7674737337554715590692) (lf 10671595675)) (node (lf 127007486173379) (lf 12885344296) (lf 127007486173379) (lf 127007486173379)) (node (lf 1925227) (lf 1080980471687282772) (lf 1925227) (lf 1925227)) (node (lf 3440973) (lf 1103489671851704356) (lf 3440973) (lf 3440973))) (node (node (lf 11208532131) (lf 6442893336) (lf 7969885249331675054128) (lf 11208532131)) (node (lf 62127843434573) (lf 128649974775848) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762097385646) (lf 119853479051336) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3473779) (lf 7231799293808627335180) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1400971) (lf 128652189450280) (lf 8191246162823429537812) (lf 1400971)) (node (lf 12819243183) (lf 116558702215208) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769369) (lf 119858310938714) (lf 66526963769369) (lf 66526963769369)) (node (lf 140204310388927) (lf 9150639019429028773972) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14161207443) (lf 139647037456456) (lf 8191210137324945391642) (lf 14161207443)) (node (lf 17114325151) (lf 139648446742604) (lf 17114325151) (lf 17114325151)) (node (lf 6778806339) (lf 1117012562409111606) (lf 6778806339) (lf 6778806339)) (node (lf 3309863) (lf 1144042956669141092) (lf 3309863) (lf 3309863))) (node (node (lf 121506572181645) (lf 1117021359777448042) (lf 7969786164642314584102) (lf 121506572181645)) (node (lf 12101460473106039095364) (lf 119859653066792) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 129207851638955) (lf 12885721184) (lf 129207851638955) (lf 129207851638955)) (node (lf 3408215) (lf 1103489672254357546) (lf 3408215) (lf 3408215))) (node (node (lf 94569074278532) (lf 5100863512) (lf 999906881764573252) (lf 94569074278532)) (node (lf 1728595) (lf 1117024657037197352) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 1053968763756265544) (lf 132507057660081) (lf 132507057660081)) (node (lf 3408255) (lf 8191102043237306908684) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 286725) (lf 9060401163) (lf 8191120057635816423436) (lf 286725)) (node (lf 30239724216359) (lf 6711476248) (lf 972886383511928902) (lf 30239724216359)) (node (lf 6107619411) (lf 116559775957046) (lf 6107619411) (lf 6107619411)) (node (lf 1085497268139327664) (lf 1117021358502264904) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 9887797105876965343236) (lf 11543166987) (lf 1044949472692011028) (lf 9887797105876965343236)) (node (lf 12819226791) (lf 128653330300968) (lf 12819226791) (lf 12819226791)) (node (lf 16644776148) (lf 1117012565899018330) (lf 16644776148) (lf 16644776148)) (node (lf 140204243140798) (lf 1035947767908483158) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1677893651) (lf 128649974611979) (lf 7969732118148251156512) (lf 1677893651)) (node (lf 106115288670369) (lf 1117009266290393172) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181459523) (lf 136347495694390) (lf 7181459523) (lf 7181459523)) (node (lf 3244331) (lf 9371999958209550696550) (lf 3244331) (lf 3244331))) (node (node (lf 990879889489035404) (lf 1144050653250650123) (lf 909828290939273254) (lf 990879889489035404)) (node (lf 99740291233317385855918090) (lf 5100863528) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1071985919098699946) (lf 139650862661728) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3391835) (lf 1103496269726875696) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597575) (lf 119855827861528) (lf 1044949472155140108) (lf 1597575)) (node (lf 3288670247) (lf 116554675683352) (lf 1044949475510583358) (lf 3288670247)) (node (lf 121510599237843) (lf 12886311012) (lf 121510599237843) (lf 121510599237843)) (node (lf 1859763) (lf 119853210615884) (lf 1859763) (lf 1859763))) (node (node (lf 1187975) (lf 9060286518) (lf 6494001593950499291158) (lf 1187975)) (node (lf 132504104607889) (lf 139649520730238) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610245066907) (lf 1117024660526923888) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 1144040757645852758) (lf 3383707) (lf 3383707))) (node (node (lf 47830836387863) (lf 119855827861590) (lf 7969903254934091546656) (lf 47830836387863)) (node (lf 13624729795) (lf 128653330301028) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 1144050653250650166) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3522871) (lf 1103496267310956556) (lf 3522871) (lf 3522871))) (node (node (lf 10671579287) (lf 11543052312) (lf 8191264187117543702566) (lf 10671579287)) (node (lf 1495239061920104460) (lf 131948912148520) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 61030076833839) (lf 5771984968) (lf 61030076833839) (lf 61030076833839)) (node (lf 3424613) (lf 1103512763743715396) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630683653) (lf 12886179975) (lf 6493992585651732906004) (lf 4630683653)) (node (lf 97318390292621) (lf 1117012562409111576) (lf 8191264204709729747014) (lf 97318390292621)) (node (lf 48934106488855) (lf 139649520484424) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114800375) (lf 1117019159478976588) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214731789) (lf 12885491723) (lf 8191210135125922136086) (lf 2214731789)) (node (lf 1573049) (lf 119859653607514) (lf 1573049) (lf 1573049)) (node (lf 53332690001951) (lf 128649974579254) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260687) (lf 8634112174264247173210) (lf 3260687) (lf 3260687))) (node (node (lf 5972893719) (lf 1035947767908483083) (lf 891813892295540772) (lf 5972893719)) (node (lf 13222035588) (lf 11543347240) (lf 13222035588) (lf 13222035588)) (node (lf 8781695141208057757862) (lf 12885721164) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293511) (lf 1103496267982045206) (lf 3293511) (lf 3293511))) (node (node (lf 88521290514576) (lf 119858310889496) (lf 936849889374634032) (lf 88521290514576)) (node (lf 14966989007) (lf 131948912230440) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485287) (lf 1117009263874179144) (lf 140203773485287) (lf 140203773485287)) (node (lf 3309935) (lf 6493920523659648335884) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1188972293469110276) (lf 9060139048) (lf 891813891221798932) (lf 1188972293469110276)) (node (lf 3288719399) (lf 1080992560946429976) (lf 1071984268622544976) (lf 3288719399)) (node (lf 66526426882121) (lf 1080980470345105492) (lf 66526426882121) (lf 66526426882121)) (node (lf 1121530463204868280) (lf 116554944217172) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1204243) (lf 119855827861576) (lf 1044957169407737878) (lf 1204243)) (node (lf 69823216672815) (lf 131951865233480) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018337) (lf 1144030862041055286) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293467) (lf 1144040757645852768) (lf 3293467) (lf 3293467))) (node (node (lf 14698143899) (lf 128649974808587) (lf 1044946175230820388) (lf 14698143899)) (node (lf 1035941177349128326) (lf 119852807667752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098538) (lf 12885721174) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3244369) (lf 1103475378334548006) (lf 3244369) (lf 3244369))) (node (node (lf 12013854883) (lf 139646432886808) (lf 1044949474571059248) (lf 12013854883)) (node (lf 62128917192777) (lf 128649974808616) (lf 62128917192777) (lf 62128917192777)) (node (lf 202317723713584) (lf 1144034160575987784) (lf 202317723713584) (lf 202317723713584)) (node (lf 3408249) (lf 7231817308207136849932) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548875) (lf 9060024344) (lf 909828289194442764) (lf 548875)) (node (lf 10846928735012546469922) (lf 136347495497752) (lf 972891881070067792) (lf 10846928735012546469922)) (node (lf 14295916739) (lf 11543543862) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 1144050653250650184) (lf 811091) (lf 811091))) (node (node (lf 774698310208405636) (lf 116559775957003) (lf 6051252714582900473878) (lf 774698310208405636)) (node (lf 62125695688745) (lf 11544002614) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232909905995) (lf 128654404042848) (lf 52232909905995) (lf 52232909905995)) (node (lf 3187075) (lf 6711672918) (lf 3187075) (lf 3187075))) (node (node (lf 10182981044251920580612) (lf 139646433067019) (lf 7674593220167616217120) (lf 10182981044251920580612)) (node (lf 106115624206496) (lf 126454307012694) (lf 106115624206496) (lf 106115624206496)) (node (lf 15772442819) (lf 131948912345142) (lf 15772442819) (lf 15772442819)) (node (lf 3211569) (lf 9372026982006338224234) (lf 3211569) (lf 3211569))) (node (node (lf 4228128799) (lf 10469425176) (lf 127555698212902) (lf 4228128799)) (node (lf 129207314768067) (lf 6711476264) (lf 129207314768067) (lf 129207314768067)) (node (lf 131957302050988) (lf 139650862661732) (lf 131957302050988) (lf 131957302050988)) (node (lf 3244383) (lf 134703329247300) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1335443) (lf 9060515864) (lf 828744804740546580) (lf 1335443)) (node (lf 1342097980609806346) (lf 1117009263874179096) (lf 8191246189211708604484) (lf 1342097980609806346)) (node (lf 117112149942421) (lf 136352328155256) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007253) (lf 1117012562409111628) (lf 2007253) (lf 2007253))) (node (node (lf 1302667) (lf 119855827861558) (lf 8191102048734865047574) (lf 1302667)) (node (lf 1080969475564880016) (lf 10469687350) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 999920078253801626) (lf 12885606454) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260681) (lf 1144046255204073558) (lf 3260681) (lf 3260681))) (node (node (lf 10256777031044749778962) (lf 9060515926) (lf 8191327234213792120864) (lf 10256777031044749778962)) (node (lf 15235375299) (lf 1053968767111741542) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 119859653066824) (lf 128108608643239) (lf 128108608643239)) (node (lf 3277119) (lf 1103473178103300116) (lf 3277119) (lf 3277119))) (node (node (lf 14966579351) (lf 116553870016536) (lf 8781587019075087368230) (lf 14966579351)) (node (lf 5436465227) (lf 981901273039798312) (lf 5436465227) (lf 5436465227)) (node (lf 110621361578709332567834670) (lf 126450682921032) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3359079) (lf 1103496271471706186) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221601413) (lf 10469605387) (lf 7674584206371291693076) (lf 13221601413)) (node (lf 130303739125901) (lf 131948912312344) (lf 8781587036667273412678) (lf 130303739125901)) (node (lf 52232641372183) (lf 11543511116) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 1117024657037197388) (lf 2039929) (lf 2039929))) (node (node (lf 401425) (lf 119859653066763) (lf 1044942875756363798) (lf 401425)) (node (lf 16644571321) (lf 128655746629738) (lf 16644571321) (lf 16644571321)) (node (lf 105784551419033653416149022) (lf 116553870311478) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227925) (lf 9150639022727563657306) (lf 3227925) (lf 3227925))) (node (node (lf 5972959257) (lf 1144034160575987723) (lf 127555698196516) (lf 5972959257)) (node (lf 1630279) (lf 11543511080) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 139650862661708) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490121) (lf 1103492969715548186) (lf 3490121) (lf 3490121))) (node (node (lf 105563922071696) (lf 131952938975256) (lf 7969849220534656024624) (lf 105563922071696)) (node (lf 16040714443) (lf 119853479051304) (lf 16040714443) (lf 16040714443)) (node (lf 140203773485231) (lf 6711590984) (lf 140203773485231) (lf 140203773485231)) (node (lf 3441009) (lf 7305577262904345001996) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1138699) (lf 5100601355) (lf 127555698065428) (lf 1138699)) (node (lf 4228243499) (lf 1144046255204073496) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 11543511126) (lf 66526963769429) (lf 66526963769429)) (node (lf 16376496348) (lf 1053958868151599188) (lf 16376496348) (lf 16376496348))) (node (node (lf 5570224147) (lf 126450682888203) (lf 7453250302382673575962) (lf 5570224147)) (node (lf 11732696719070564040734) (lf 10469687372) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1585320401457315872) (lf 126450683002934) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244321) (lf 1117024657037197408) (lf 3244321) (lf 3244321))) (node (node (lf 88521223397517) (lf 1053968763756265483) (lf 8191327236412815376420) (lf 88521223397517)) (node (lf 48933703852103) (lf 128649974431784) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407546245347) (lf 139650862661718) (lf 131407546245347) (lf 131407546245347)) (node (lf 3375445) (lf 1103490771497566246) (lf 3375445) (lf 3375445))) (node (node (lf 1351717) (lf 119859653066776) (lf 936853188446388286) (lf 1351717)) (node (lf 101553901350691461298454544) (lf 1053968763756265512) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192107217) (lf 131948912312392) (lf 132507192107217) (lf 132507192107217)) (node (lf 3506553) (lf 6272613637970259607564) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 9518817198302440800260) (lf 12886007832) (lf 7969849200743446724620) (lf 9518817198302440800260)) (node (lf 127005338427555) (lf 119852807847960) (lf 127557845844056) (lf 127005338427555)) (node (lf 981901281160872082) (lf 136350985551926) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023669) (lf 1035944469373550668) (lf 2023669) (lf 2023669))) (node (node (lf 385041) (lf 11543543819) (lf 7969714098252183502870) (lf 385041)) (node (lf 1369155862660497424) (lf 116559776546900) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1558297154224275482) (lf 128654404042852) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293443) (lf 136347495694422) (lf 3293443) (lf 3293443))) (node (node (lf 954848892909928580) (lf 981901273039798283) (lf 936849888300892192) (lf 954848892909928580)) (node (lf 5033730115) (lf 1053962170041974874) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542244) (lf 1080990361923141686) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391797) (lf 1103466580496564236) (lf 3391797) (lf 3391797))) (node (node (lf 6375596059) (lf 116558702215192) (lf 7674728331454972461094) (lf 6375596059)) (node (lf 1053962173196812426) (lf 139646433034280) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856929871) (lf 1144040762075234406) (lf 62129856929871) (lf 62129856929871)) (node (lf 3375457) (lf 134705074077790) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1089541) (lf 136348502523928) (lf 8191029990041315360788) (lf 1089541)) (node (lf 96218878664867) (lf 126450683002904) (lf 7969930296323065118788) (lf 96218878664867)) (node (lf 121510330671253) (lf 11543429192) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147479) (lf 136347495694412) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433735) (lf 126452897726518) (lf 882806692101259286) (lf 1433735)) (node (lf 1466515) (lf 128653330300982) (lf 1466515) (lf 1466515)) (node (lf 14832853149) (lf 139650862661686) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 1053962166686449754) (lf 3195149) (lf 3195149))) (node (node (lf 86871553228934) (lf 128649974693899) (lf 1044926384021225508) (lf 86871553228934)) (node (lf 55530505183301) (lf 1117021360918298730) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288199) (lf 128655746220104) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178821) (lf 1103496267847827476) (lf 3178821) (lf 3178821))) (node (node (lf 53328528744465) (lf 128649974317080) (lf 828759099868315690) (lf 53328528744465)) (node (lf 5302214727) (lf 1080980466318344232) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090855) (lf 139646433067080) (lf 132507192090855) (lf 132507192090855)) (node (lf 3359083) (lf 134705745428568) (lf 3359083) (lf 3359083)))) (node (node (node (lf 882795696851353733) (lf 10469687307) (lf 7305658332095684329492) (lf 882795696851353733)) (node (lf 130303739076749) (lf 128649974808600) (lf 1071984267951456326) (lf 130303739076749)) (node (lf 1777753) (lf 136350985551948) (lf 1777753) (lf 1777753)) (node (lf 25233924184) (lf 116554944135252) (lf 25233924184) (lf 25233924184))) (node (node (lf 5436219409) (lf 128655746220043) (lf 7674755344256643710998) (lf 5436219409)) (node (lf 12819194011) (lf 10469605448) (lf 12819194011) (lf 12819194011)) (node (lf 140202699612319) (lf 128649974612022) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277079) (lf 126450683117664) (lf 3277079) (lf 3277079))) (node (node (lf 1270064574955216906) (lf 126450683084811) (lf 7969876235535350530084) (lf 1270064574955216906)) (node (lf 12027736546106405347394) (lf 131952938975272) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16644907238) (lf 116561118265428) (lf 16644907238) (lf 16644907238)) (node (lf 3342667) (lf 1103473179177041956) (lf 3342667) (lf 3342667))) (node (node (lf 2886000675) (lf 5100716056) (lf 8191237171017337569328) (lf 2886000675)) (node (lf 8781650092566125297862) (lf 1144034160575987752) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762366017710) (lf 136347495612488) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3359091) (lf 8191020978444014092300) (lf 3359091) (lf 3359091)))) (node (node (node (lf 614411) (lf 9060483112) (lf 7969876226739257507860) (lf 614411)) (node (lf 7449600047) (lf 12886179880) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865689) (lf 131952938975318) (lf 66526426865689) (lf 66526426865689)) (node (lf 1720444884563640382) (lf 9150621005030519259220) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14161191059) (lf 131950724382792) (lf 882806692369694746) (lf 14161191059)) (node (lf 140200686117039) (lf 128653330301004) (lf 140200686117039) (lf 140200686117039)) (node (lf 1859683) (lf 119853479051318) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 1144040757645852772) (lf 3211559) (lf 3211559))) (node (node (lf 88521223348365) (lf 1144040757645852683) (lf 828755801064947750) (lf 88521223348365)) (node (lf 5436416069) (lf 12885524520) (lf 5436416069) (lf 5436416069)) (node (lf 131407411962059) (lf 1080983770222166106) (lf 131407411962059) (lf 131407411962059)) (node (lf 3490133) (lf 1103503965637296166) (lf 3490133) (lf 3490133))) (node (node (lf 94569074278532) (lf 128655746220056) (lf 909834889216999492) (lf 94569074278532)) (node (lf 131955422773392) (lf 1080992560946429992) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507191877809) (lf 131948912345160) (lf 132507191877809) (lf 132507191877809)) (node (lf 3416479) (lf 8191093036038052151308) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 5100470283) (lf 7674755338759085572108) (lf 1335429)) (node (lf 126455515504774) (lf 128649974611992) (lf 7969876249829001691198) (lf 126455515504774)) (node (lf 1531272257522516036) (lf 116561118855252) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023651) (lf 128649974693964) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 136350985551883) (lf 828752501456273430) (lf 647199)) (node (lf 132504104607919) (lf 126455381196902) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610379350219) (lf 1117019162968784998) (lf 122610379350219) (lf 122610379350219)) (node (lf 3449251) (lf 136347495727190) (lf 3449251) (lf 3449251))) (node (node (lf 116558702747780) (lf 1035944469373550603) (lf 7969876233336327274528) (lf 116558702747780)) (node (lf 13356277955) (lf 128653330301024) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1117021358502264886) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 134702523580428) (lf 3522869) (lf 3522869))) (node (node (lf 10805829787) (lf 126454307012632) (lf 7674737338654227218470) (lf 10805829787)) (node (lf 42336231399437) (lf 6443073576) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856897071) (lf 1117024661869101168) (lf 62129856897071) (lf 62129856897071)) (node (lf 3490145) (lf 1103492972534120516) (lf 3490145) (lf 3490145)))) (node (node (node (lf 565253) (lf 10469310475) (lf 7674566191972782178324) (lf 565253)) (node (lf 15772000427) (lf 139646433148952) (lf 1044953873959813188) (lf 15772000427)) (node (lf 9003002017000365523092) (lf 126455380754504) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 131948912345164) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695919) (lf 131950724382774) (lf 999900282413105174) (lf 1695919)) (node (lf 34638307581975) (lf 12886179912) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 119852807815222) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326221) (lf 1053962166686482522) (lf 3326221) (lf 3326221))) (node (node (lf 1677910037) (lf 119853210615819) (lf 7969786163542802956324) (lf 1677910037)) (node (lf 97926090784102505085681668) (lf 1144050655263965304) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 116561118134348) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162439) (lf 1103478675795738646) (lf 3162439) (lf 3162439))) (node (node (lf 10625756950164884619280) (lf 12886310936) (lf 1044943976610185258) (lf 10625756950164884619280)) (node (lf 7449731143) (lf 6443155496) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735783) (lf 116554944118856) (lf 140203907735783) (lf 140203907735783)) (node (lf 3506539) (lf 5903624713299868942348) (lf 3506539) (lf 3506539)))) (node (node (node (lf 2751668229) (lf 126454307012619) (lf 7969759133148945661972) (lf 2751668229)) (node (lf 1062944631225090188) (lf 1053968763756265496) (lf 8191327260602071187536) (lf 1062944631225090188)) (node (lf 48934106603545) (lf 116559776055380) (lf 48934106603545) (lf 48934106603545)) (node (lf 136904835801273) (lf 981901273710936148) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11879587985) (lf 9060319304) (lf 1044949472826228758) (lf 11879587985)) (node (lf 12752076954) (lf 10469769288) (lf 12752076954) (lf 12752076954)) (node (lf 1144036915530023070) (lf 116554944118838) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3162395) (lf 139646433263712) (lf 3162395) (lf 3162395))) (node (node (lf 120407194837147) (lf 136348770959456) (lf 7969885242734605287460) (lf 120407194837147)) (node (lf 113263053914246) (lf 4832280616) (lf 113263053914246) (lf 113263053914246)) (node (lf 61030076801099) (lf 1117009268706312276) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457357) (lf 1103490771363348516) (lf 3457357) (lf 3457357))) (node (node (lf 11476967587) (lf 6711328792) (lf 1044943977012838448) (lf 11476967587)) (node (lf 53331750395977) (lf 131948912312360) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372022478413690945710) (lf 1035947767908483144) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3506547) (lf 7453160222693544607756) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1663115) (lf 131950724382760) (lf 1044943975133790228) (lf 1663115)) (node (lf 16040468655) (lf 10469687336) (lf 16040468655) (lf 16040468655)) (node (lf 66526426767385) (lf 119858310971482) (lf 66526426767385) (lf 66526426767385)) (node (lf 140204310257855) (lf 9371999948313946046548) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12013756563) (lf 9060401228) (lf 1044942876024799258) (lf 12013756563)) (node (lf 1144019871287591070) (lf 116558702346324) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6778806307) (lf 6711672886) (lf 6778806307) (lf 6778806307)) (node (lf 3326247) (lf 1117024657037197412) (lf 3326247) (lf 3326247))) (node (node (lf 720662262378037388) (lf 1144042956669141003) (lf 1044931881713664038) (lf 720662262378037388)) (node (lf 1663051) (lf 128655746220072) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690250) (lf 126456722931808) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3424599) (lf 1103496269324222506) (lf 3424599) (lf 3424599))) (node (node (lf 11544076420) (lf 116553870278680) (lf 127556503666756) (lf 11544076420)) (node (lf 5839167571) (lf 1144046255204073512) (lf 5839167571) (lf 5839167571)) (node (lf 132506789224625) (lf 1080990361923141704) (lf 132506789224625) (lf 132506789224625)) (node (lf 3441023) (lf 1044926382410612748) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 548869) (lf 9060483083) (lf 8781415867995595816972) (lf 548869)) (node (lf 56628003282983) (lf 126450682888216) (lf 999907981276201030) (lf 56628003282983)) (node (lf 5839151171) (lf 11543429174) (lf 5839151171) (lf 5839151171)) (node (lf 974947) (lf 1144042956669141064) (lf 974947) (lf 974947))) (node (node (lf 95118293082253) (lf 12886310923) (lf 8191327227616722354196) (lf 95118293082253)) (node (lf 16040452263) (lf 131951865233448) (lf 16040452263) (lf 16040452263)) (node (lf 2031833) (lf 1144034163663290458) (lf 2031833) (lf 2031833)) (node (lf 140203706269886) (lf 1080983764853276758) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 5704425491) (lf 131948912148491) (lf 1044925284241145888) (lf 5704425491)) (node (lf 869299194036617376) (lf 1144030864054665300) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772475619) (lf 139646433230902) (lf 15772475619) (lf 15772475619)) (node (lf 3309867) (lf 9150666050922397696102) (lf 3309867) (lf 3309867))) (node (node (lf 1302559) (lf 1144050654123114616) (lf 936849888703545382) (lf 1302559)) (node (lf 99740291233317385788735498) (lf 116553870278696) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177963) (lf 126456722931812) (lf 16175177963) (lf 16175177963)) (node (lf 3440987) (lf 1103500667773452336) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204363) (lf 119852807421963) (lf 8781650055176219508748) (lf 1204363)) (node (lf 3288670245) (lf 116554944118808) (lf 8781587032269226901566) (lf 3288670245)) (node (lf 119311307530437) (lf 126456723505254) (lf 119311307530437) (lf 119311307530437)) (node (lf 1728691) (lf 119853479051340) (lf 1728691) (lf 1728691))) (node (node (lf 1302673) (lf 9060319286) (lf 828753600967917590) (lf 1302673)) (node (lf 864788446912544912) (lf 12886179894) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245001371) (lf 1144050656337707128) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 1080992560946430038) (lf 3178761) (lf 3178761))) (node (node (lf 47832447000599) (lf 119852807929867) (lf 8191264183819008819232) (lf 47832447000599)) (node (lf 14161600707) (lf 131951865233508) (lf 14161600707) (lf 14161600707)) (node (lf 13208400238163494748198) (lf 12885524552) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3162431) (lf 1103503963892465676) (lf 3162431) (lf 3162431))) (node (node (lf 12819095707) (lf 12885229592) (lf 7969930279830390702118) (lf 12819095707)) (node (lf 1495237412451287052) (lf 136347495530536) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438324303) (lf 119852807848008) (lf 69826438324303) (lf 69826438324303)) (node (lf 3457381) (lf 1103496271203270726) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630814725) (lf 12886179851) (lf 828752501322055700) (lf 4630814725)) (node (lf 130304007577771) (lf 1144034160575987736) (lf 7969930297422576746566) (lf 130304007577771)) (node (lf 52232641470535) (lf 116559775957068) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130791) (lf 1080992560946430028) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 12885524491) (lf 7453367393773962166294) (lf 3288473613)) (node (lf 16644571321) (lf 12886179936) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701903) (lf 131948912115766) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293455) (lf 9150621008329054142554) (lf 3293455) (lf 3293455))) (node (node (lf 2214797333) (lf 1053962166686400523) (lf 936849888569327652) (lf 2214797333)) (node (lf 116561454579844) (lf 116559775957032) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076843046387410583718) (lf 126456722931788) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342663) (lf 1103512760656707606) (lf 3342663) (lf 3342663))) (node (node (lf 105563922088092) (lf 11543511064) (lf 972878686393663536) (lf 105563922088092)) (node (lf 16040730831) (lf 136347495612456) (lf 16040730831) (lf 16040730831)) (node (lf 131407411994831) (lf 1144030862041055304) (lf 131407411994831) (lf 131407411994831)) (node (lf 3342703) (lf 828743704692031500) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1188989885655154692) (lf 3624206347) (lf 936849887495585812) (lf 1188989885655154692)) (node (lf 4228259887) (lf 1117021358502264856) (lf 1044957173836922968) (lf 4228259887)) (node (lf 48934106505241) (lf 1117009267364134996) (lf 48934106505241) (lf 48934106505241)) (node (lf 2007277) (lf 1053958868151566420) (lf 2007277) (lf 2007277))) (node (node (lf 1543675923) (lf 9060483144) (lf 6272613645666841002010) (lf 1543675923)) (node (lf 1432179319744348190) (lf 136349911810120) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 53332689952801) (lf 119852807929910) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326235) (lf 1080992560946430048) (lf 3326235) (lf 3326235))) (node (node (lf 14698111123) (lf 131948912345099) (lf 7969930278730879074340) (lf 14698111123)) (node (lf 44535120453701) (lf 6442893352) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545428901930) (lf 128655746220118) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3260753) (lf 1103478676869480486) (lf 3260753) (lf 3260753))) (node (node (lf 15235080355) (lf 12885491736) (lf 8191327243009885143088) (lf 15235080355)) (node (lf 62128917192721) (lf 131948912345128) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792661942320) (lf 6711672904) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 3424633) (lf 7305604284502109274124) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286739) (lf 9328459800) (lf 936849886958714892) (lf 286739)) (node (lf 10847144907794660253730) (lf 139646433034264) (lf 999913478834339920) (lf 10847144907794660253730)) (node (lf 14295916691) (lf 126455380754486) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 981901273039798348) (lf 811059) (lf 811059))) (node (node (lf 774704907479523466) (lf 11543863382) (lf 828750302432985110) (lf 774704907479523466)) (node (lf 62125695639569) (lf 12886311068) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232909840411) (lf 136350985551968) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 126450683084886) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670547) (lf 116557292945492) (lf 7969741125347505913888) (lf 117108525670547)) (node (lf 106115221553312) (lf 128653330301014) (lf 106115221553312) (lf 106115221553312)) (node (lf 15772442787) (lf 136347495727158) (lf 15772442787) (lf 15772442787)) (node (lf 3244337) (lf 9372063010803357253738) (lf 3244337) (lf 3244337))) (node (node (lf 6375612447) (lf 12886179864) (lf 1071957877524906022) (lf 6375612447)) (node (lf 981897982089117834) (lf 128649974579240) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 1053968769527660646) (lf 1957999) (lf 1957999)) (node (lf 3277151) (lf 134703731900490) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597587) (lf 126452897726488) (lf 7305586274501646270484) (lf 1597587)) (node (lf 10994736874783047434250) (lf 119852807929880) (lf 1044943978355015748) (lf 10994736874783047434250)) (node (lf 121510599237829) (lf 139650863038590) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023543) (lf 6711672908) (lf 2023543) (lf 2023543))) (node (node (lf 1433739) (lf 119852807667723) (lf 7969759134248457289750) (lf 1433739)) (node (lf 1466419) (lf 10469769270) (lf 1466419) (lf 1466419)) (node (lf 990912328639266970) (lf 12885721142) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293449) (lf 1144050653250650198) (lf 3293449) (lf 3293449))) (node (node (lf 10256777044239291973655) (lf 126452897726550) (lf 828753601907441700) (lf 10256777044239291973655)) (node (lf 8338874188302428700867) (lf 1117019161895043174) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726957799) (lf 12885688392) (lf 135805726957799) (lf 135805726957799)) (node (lf 3309887) (lf 1103478675661520916) (lf 3309887) (lf 3309887))) (node (node (lf 14966841503) (lf 119852807553048) (lf 8191327237512327004198) (lf 14966841503)) (node (lf 5436465223) (lf 116554675683368) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 128649974612040) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3408231) (lf 1103500669920936016) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074183301) (lf 116558702633044) (lf 7969732111551181389844) (lf 11074183301)) (node (lf 97318390243469) (lf 136347495694360) (lf 8191327255104513048646) (lf 97318390243469)) (node (lf 103367511432038939215151174) (lf 11543543884) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 206716307161176) (lf 1144050653250650188) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 663569) (lf 12885688331) (lf 7674737329858134196246) (lf 663569)) (node (lf 16644571321) (lf 131954281513072) (lf 16644571321) (lf 16644571321)) (node (lf 105785658228184424664121374) (lf 6443073590) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162391) (lf 9150666044325327929434) (lf 3162391) (lf 3162391))) (node (node (lf 10330573015638421454868) (lf 9060515936) (lf 7969849213937586257956) (lf 10330573015638421454868)) (node (lf 56630687899719) (lf 11543543848) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355549880550) (lf 116561118150740) (lf 136355549880550) (lf 136355549880550)) (node (lf 3162443) (lf 1103472079396962336) (lf 3162443) (lf 3162443))) (node (node (lf 1335331) (lf 136350985551896) (lf 7305793455477668479024) (lf 1335331)) (node (lf 14966972615) (lf 1035947767908483112) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452495) (lf 126450683002952) (lf 140203773452495) (lf 140203773452495)) (node (lf 3457393) (lf 7453151215494289850380) (lf 3457393) (lf 3457393)))) (node (node (node (lf 106507) (lf 116557292929064) (lf 7969849205141493235732) (lf 106507)) (node (lf 7449468971) (lf 1144050653250650136) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332377) (lf 11543543894) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089087) (lf 1080980466318475348) (lf 2089087) (lf 2089087))) (node (node (lf 10134659219) (lf 128652189450312) (lf 7674611231267590848538) (lf 10134659219)) (node (lf 12953575599) (lf 10469769292) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457250336) (lf 131948912230454) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277089) (lf 1144046255204073568) (lf 3277089) (lf 3277089))) (node (node (lf 121506840682651) (lf 1080990361923141643) (lf 8781623046772594769956) (lf 121506840682651)) (node (lf 5436416071) (lf 131948911968296) (lf 5436416071) (lf 5436416071)) (node (lf 131407546245323) (lf 119859653115994) (lf 131407546245323) (lf 131407546245323)) (node (lf 3391829) (lf 1103492970520854566) (lf 3391829) (lf 3391829))) (node (node (lf 6778298403) (lf 12885688344) (lf 972881985465417790) (lf 6778298403)) (node (lf 16107839694) (lf 1080990361923141672) (lf 16107839694) (lf 16107839694)) (node (lf 132507192107185) (lf 136347495694408) (lf 132507192107185) (lf 132507192107185)) (node (lf 3539321) (lf 7453205258689818394636) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1106053) (lf 9060286488) (lf 7674728317161321299980) (lf 1106053)) (node (lf 95668720124038) (lf 6443073560) (lf 1071975470918910040) (lf 95668720124038)) (node (lf 1744981) (lf 139649520484406) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 1053958868151468108) (lf 2007267) (lf 2007267))) (node (node (lf 647185) (lf 126455380754443) (lf 1044923084546768918) (lf 647185)) (node (lf 11216124826914795094032) (lf 11544002646) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1558297154224209946) (lf 136350985551972) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3318163) (lf 139646433230934) (lf 3318163) (lf 3318163))) (node (node (lf 116558702747794) (lf 116557293027412) (lf 972878685319921696) (lf 116558702747794)) (node (lf 5033746499) (lf 1144034162589548634) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 1117019159478976566) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424565) (lf 1103469879031496716) (lf 3424565) (lf 3424565))) (node (node (lf 4228112407) (lf 10469687320) (lf 7969876236634862157862) (lf 4228112407)) (node (lf 8634058124478159274122) (lf 116553870311464) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929839) (lf 1080992566315188330) (lf 62129856929839) (lf 62129856929839)) (node (lf 3408225) (lf 16443572408) (lf 3408225) (lf 3408225)))) (node (node (node (lf 106501) (lf 136347495104523) (lf 1044917586854330388) (lf 106501)) (node (lf 11745468587) (lf 128649974693912) (lf 8191291225207982391364) (lf 11745468587)) (node (lf 9003002018649834406084) (lf 119858310889544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 139646433230924) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 126450682740747) (lf 891813891356016662) (lf 1695879)) (node (lf 417829) (lf 131951865233462) (lf 417829) (lf 417829)) (node (lf 14832803997) (lf 5100863542) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 1080983764853325914) (lf 3244301) (lf 3244301))) (node (node (lf 10134634630) (lf 136348502523990) (lf 7969759141945038684196) (lf 10134634630)) (node (lf 55531042054213) (lf 1144042958682570858) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288167) (lf 131954281152584) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195205) (lf 134705744871444) (lf 3195205) (lf 3195205))) (node (node (lf 1297054836638023696) (lf 131948911853592) (lf 7969786166841337839658) (lf 1297054836638023696)) (node (lf 6375989323) (lf 1117009263874179112) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735787) (lf 116554004594760) (lf 140203907735787) (lf 140203907735787)) (node (lf 3391851) (lf 134706148212846) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1237127) (lf 119857237147659) (lf 7674593213570546450452) (lf 1237127)) (node (lf 792728653582860428) (lf 131948912345112) (lf 8191291228506517274698) (lf 792728653582860428)) (node (lf 53332287348821) (lf 139649520484428) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775456473) (lf 1035944469373567060) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805715085) (lf 131954281152523) (lf 7969903249436533407766) (lf 10805715085)) (node (lf 12013887643) (lf 116558702215240) (lf 12013887643) (lf 12013887643)) (node (lf 139652943790286) (lf 131948912148534) (lf 139652943790286) (lf 139652943790286)) (node (lf 3293463) (lf 128649974808672) (lf 3293463) (lf 3293463))) (node (node (lf 10404368998033136959498) (lf 126453166162016) (lf 8191237164420267802660) (lf 10404368998033136959498)) (node (lf 12027736550504854519879) (lf 136350985551912) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 136355549880550) (lf 1035944475413495892) (lf 136355549880550) (lf 136355549880550)) (node (lf 3375437) (lf 1103478676735262756) (lf 3375437) (lf 3375437))) (node (node (lf 3422871587) (lf 116553870131224) (lf 1044942877501194288) (lf 3422871587)) (node (lf 1712209) (lf 6711672872) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 139646433149000) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391859) (lf 1044916486805815308) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1155211) (lf 6442778635) (lf 7674737328758622568468) (lf 1155211)) (node (lf 11879702699) (lf 10469572648) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769417) (lf 136350985551958) (lf 66526963769417) (lf 66526963769417)) (node (lf 1720444884563509310) (lf 9371981933915436531796) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10403111059) (lf 136348502523976) (lf 891813891624452122) (lf 10403111059)) (node (lf 140200686117023) (lf 131951865233484) (lf 140200686117023) (lf 140200686117023)) (node (lf 6913040483) (lf 1053962166686400566) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 1080992560946430052) (lf 3227943) (lf 3227943))) (node (node (lf 121506840682645) (lf 1080992560946429963) (lf 828759099599880230) (lf 121506840682645)) (node (lf 5973286981) (lf 116561118134312) (lf 5973286981) (lf 5973286981)) (node (lf 131407411962027) (lf 1117012567241195610) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539285) (lf 134705745018918) (lf 3539285) (lf 3539285))) (node (node (lf 11544076450) (lf 131954281152536) (lf 936856486981271620) (lf 11544076450)) (node (lf 131955422773392) (lf 1117021358502264872) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507057856721) (lf 136347495727176) (lf 132507057856721) (lf 132507057856721)) (node (lf 3359103) (lf 1044925282898968588) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597573) (lf 116553869885451) (lf 8191264172823892541452) (lf 1597573)) (node (lf 1035923583015338118) (lf 131948912148504) (lf 7969885257028256448574) (lf 1035923583015338118)) (node (lf 1531272257522515988) (lf 12886310998) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023635) (lf 131948912230476) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 139649520484363) (lf 7969732112650693017622) (lf 647215)) (node (lf 106114751766673) (lf 128654404452458) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610379350171) (lf 1144040760733057126) (lf 122610379350171) (lf 122610379350171)) (node (lf 3482023) (lf 139646433263702) (lf 3482023) (lf 3482023))) (node (node (lf 1237015) (lf 1053958868151468043) (lf 1044942876427452448) (lf 1237015)) (node (lf 13624713411) (lf 136349911810144) (lf 13624713411) (lf 13624713411)) (node (lf 56631493189671) (lf 1144042956669141046) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359031) (lf 1103489670241091596) (lf 3359031) (lf 3359031))) (node (node (lf 10805829783) (lf 128653330300952) (lf 7969885243834116915238) (lf 10805829783)) (node (lf 44535388872717) (lf 6711509032) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574799) (lf 1144046259633373296) (lf 69826572574799) (lf 69826572574799)) (node (lf 3514795) (lf 1103496271069052996) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 11544002571) (lf 7969714097152671875092) (lf 1409392645)) (node (lf 15771984035) (lf 119853210615832) (lf 8781623064364780814404) (lf 15771984035)) (node (lf 9003002018649834291348) (lf 128654404042824) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986798679) (lf 136347495727180) (lf 7986798679) (lf 7986798679))) (node (node (lf 7600842271574581133446) (lf 136348502523958) (lf 127555698081814) (lf 7600842271574581133446)) (node (lf 11437512784544503578662) (lf 12886179916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701915) (lf 6443040822) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 1080983764853358682) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346069) (lf 119853479051275) (lf 1044931881579446308) (lf 48929945346069)) (node (lf 97926681079912863791333380) (lf 11543167016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 12885606476) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211591) (lf 134702523662358) (lf 3211591) (lf 3211591))) (node (node (lf 106113677910173) (lf 11543314456) (lf 1044949474168406058) (lf 106113677910173)) (node (lf 7449862223) (lf 6711590952) (lf 7449862223) (lf 7449862223)) (node (lf 132507192058063) (lf 1035944469373550664) (lf 132507192058063) (lf 132507192058063)) (node (lf 3162479) (lf 6051198665889813790732) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4899151877) (lf 128653330300939) (lf 828759098391920660) (lf 4899151877)) (node (lf 1062946280693858444) (lf 1080990361923141656) (lf 1044953874765119568) (lf 1062946280693858444)) (node (lf 53332287348809) (lf 116559776088148) (lf 53332287348809) (lf 53332287348809)) (node (lf 1121531563521933528) (lf 8634058127770183745620) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14027071633) (lf 116557292929096) (lf 8781587010278994346006) (lf 14027071633)) (node (lf 11946770586) (lf 10469802056) (lf 11946770586) (lf 11946770586)) (node (lf 139652943691934) (lf 1035944469373550646) (lf 139652943691934) (lf 139652943691934)) (node (lf 3195163) (lf 1053968763756265568) (lf 3195163) (lf 3195163))) (node (node (lf 10537361555) (lf 139647037456480) (lf 8191246171619522560036) (lf 10537361555)) (node (lf 1035941177349128326) (lf 5100716072) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 1144030866470584404) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490125) (lf 1103496268921569316) (lf 3490125) (lf 3490125))) (node (node (lf 12013838499) (lf 126450682740760) (lf 8191264192615101841456) (lf 12013838499)) (node (lf 62127843418185) (lf 136347495694376) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 1053962166686400584) (lf 1974385) (lf 1974385)) (node (lf 3539315) (lf 7674521151578461880332) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1155085) (lf 136348502523944) (lf 7674755343157132083220) (lf 1155085)) (node (lf 11745452199) (lf 119857237147688) (lf 11745452199) (lf 11745452199)) (node (lf 16644776148) (lf 1035947772606201946) (lf 16644776148) (lf 16644776148)) (node (lf 140203773386943) (lf 9150666041026793046100) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14161240211) (lf 119852807847947) (lf 1044949473094664218) (lf 14161240211)) (node (lf 106115691389105) (lf 1035944472997576788) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 126450683084854) (lf 7181492323) (lf 7181492323)) (node (lf 3522857) (lf 1144046255204073572) (lf 3522857) (lf 3522857))) (node (node (lf 990879889489084564) (lf 1117024657037197323) (lf 855785095410728998) (lf 990879889489084564)) (node (lf 58829979623499) (lf 131954281152552) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458690218) (lf 128655746220128) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3490135) (lf 1103512761998884906) (lf 3490135) (lf 3490135))) (node (node (lf 1368103) (lf 5771952152) (lf 1071964475802632260) (lf 1368103)) (node (lf 6107603027) (lf 12886310966) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367919587536) (lf 1117019159478976584) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3473791) (lf 7010528436916257636364) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p37360 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f7e39e86a68d2f01d434b93bea7bb1b7c39f53db80b214e41b153af862e4eba99bd33701414f66135930ea7af03849e953d58e7e1d463f98750a7a701ec13b80be872701f41c953d180c6291a35fc0a10d7e1fc43538069000a4ea29e7c2a3017d4f3606e81c4a67b028499e812c872f01f41cb4bef97de2fd42d18bfca797016413c80bea7930dd41f453c7832601c49e346fb857a1bea9e3c0eb278b0af49ad53c381560ab2042c03701094f063558704a77f0eb418b93bd86de0d52361c6c301414eee3b083ea8de71bcc04053b98be2151a361c6c3276f1aac03446c98d9202829dac43309014ece2198488a763050409653af8abe0e1a948c4e725214eb63558764a6ff05049bf53ab8d7e02829d4c1fd041d0b2632e82c88faf1fd43eb8612a74f17f415653a5844600ec03253a38d561c3a9a4c1410196089413286faa637139c1f646fba6921e4437d820d001e001498d53498d5e1b5c9a45337a66e08429d0c67105d51cb63e1872ca73f17f41545325802a0284992868e8e0f1e44383539d817a0fda9cdc057035a04d29cac19300e24e5239cc7e10e714e660ee825aa72f17cc94a47478e621d1a9cac2e702a61cbc3c886e48de71bcc050539380964e46124938f83ba07d2360c6c101414a4605083ed25221afa9c6c27d0bfd4e2e061808100ce4e2635586b6a70f03ac0955385880a12f424a5383897a3b72982c05926094e061ff841c845b01cc116537f8196062c0db812b0da61bb29bec2a103e94dee3b587310d794de638387910d754dde06c824f054d085e13c8216a6030ffc23a93008d431a843ba530584f24c129bac3f909d94dce3188650a6e31fec3c2c7f50f094dbe27683f90ca51f9e3f487e68d8f1b1c05052b58efe1e7c400476f8fea1dba380c701256a0a429b6c63b098619da3fbc7f90fee4bfa365c6cb0fe61aa29b5c3c7017d4da61e984dc8df3015c0d581328b571b1437c80a10b56084a9b3c22f01424c9438153658fe21c029b1c1d50a42084a9b0c7e10ded4d7e37686ab8fc21aaa9aec141036d4d6e050933d02614d6606f81ca8d6b1fcc35a530ba6160a4a9abd2770f414d5628a93158c264c543d0535380e607549a6822f0dea4cee3f98702a66f4cec37b4b318142020c379c6bf0fe21aca34dc59316611a5e3a380a10d361b22346c6f30df61a3434b86a70e8a4cda9a8c6c301414cde99b8068a69f0c4c05083550d861d063f08740a69b07541074a6d862e11341ac4a6594be29b42d18a64a69703ac99c534980ca000c095534781020a4435a93458fe61c329a1c07d078202fa9a0d33d01414ce699c80a08da71f84369533f936e164c4dd533d8da64cee3f086c2a6731b14956812a852b0a54388c6970e214cde00383548d9f1fc436753358076032c0a0933380ca4c2605093090d4d4cc6142932f80b2085a371c7c30dc54cb60f88e8ca6571cf43745317a62e1bca994c19102554c9e3f886f28dbf1fcc36f473d8fe21cf2992c7f30d814c8e37481b8a64303440db80a126121ba298fc0a7054d4c7607781328dab1b543e186f8a63704ac03293198d9e4c5e3f886a6a62b1fe43ea53138d2e1bea988c7fb0f6f1fd43db41fd8df6028434b86c683ef07dc00e81fca61f0754106530d85224c2e050870b26131fc435f530780b20a14982c1db042d1f3e3ff85e50d3f1a7c3e7527b8c6249ea392c5bd0d051a8e3518724a60707940f38628a603107c3ba86530d431a843f646a58d4a1fda97fc6310ced4bf63f287158fea1c52352c6a50fc6194a97dc63f069e113a97cc0bd09bd1c8e3158722a5ef18c432952f5a54e00ca979c771083d4bc631e86768e3f1fe438f52ef89d64bb63b787f50f2d4bae1ff841ea5d3049c16052e78562082415f47d98fb2184a3b8c7e90ee14b963228682a5c71db43c1c7f90f054b863c187f90fc51c8e2a6865e8d3b1a7439182c0a5bf184c3c387e90fb14b763b687798ff21de296dc2db05ba0acc12047178fd21c5a96cc2a5053a02fa96bc02d005e144296ac1e905060902969c64308c64b460938450a59f09fc12052cd8ce6178c3fb87f90f914b2e32792c989d60fe63f387e90f310fbe1f780ab07f14b1e22c92c587fa1072961c01b005e0d0a960c1df03ba0b7a95fc2db05be01ec0ee828104814af617982daa577071c0e281a106114a36192928ca57301f41e48325072d4ade089802d03f14ad63f8870aa567099c14a82e90e161c9e3f88726a56302ac05d81c486bb016c1ae52af8e864ab63e186d4a55714ac29a8628a55302c405b8032a54f077c0f08628a54b016c1e4835ca547191426b52a18bfe181413e929f87a602fa94ec3c5039941ee8439035088a41ea0e6c1a309b1071e0e680a7038d19963158664a53718ac3228662a5330f141fb52978ab2154c3238662a52b037418282aca5270fa439e92918fe21d822a7c6450c92153a947c27d0bb54a3603e83c9071d4a2e0d181c4a51301f418f928889b7016c18e835e89af136c05d84d6a5130f041c7528787860d72942c63708f6194a941c37f0acd4a06328851524ff1f943d1c7f50f4549f61bf8498a4f7194433a92798fc649de3fc87f6a4eb18d42348652a4e703fc0b4527188ee1952937c40d081e00ca10fc1e304fe087a936c4bd080a124a934c45f07ba49a2935c3df07ca38d2934c34f06f5) (ReplayFast.packedGroup 6 0x535e150860292c7258c4b794cf8b16225a4b1d4cf12c5535603a806f2999258ea6a896291a70bcc46954d5a9a625b42c48896a9a701d403994bea99f01d403787bd0ebe533aa68c7e70f71533e48194cd87c20e92a65c1b10619532633e82daa987234c498864512e21184317862100e2530c4a294c7a70a5316a608786a9874af40b1885ca9831f9c32954bf89f215a2a5ec3ff093152ee3a2874126264d44005820ea97301d41dc879ea96f01dc06b80bea89b0c741ae50fb836e513404050c5809a022a845c04f03f142268448191218942268459089033243ea845c1970326066c84550c5832a064c86254b58d6a1cfa9efc35527be01a29f1c1a301be4f8a957c44d0fea4abc09854b38d9e1acaa58c5070af952be13394ad8d8e1cbc17354ab818e0e740218082a953031c1ce80431661529e01e836b06aa52969ef8066a39f528c8ed8377239d528e1b5837123a5528613d82ff274d527e13e85f5078e175aa4ec4a524e5526e28385d8a933065c15e812aa92f0c74a2054958192010ca1d5403a73a0aa292bc50f2805491692283b10776490a922d257075e4912a49c66f09c114462888628a92303740ba80490115523e03b8182a91b12dc336432986520c9c314536780e609b49b35387857a4e1c36a820ca9170af407393d90daa04aaa44c3c306c9521e3df94858f0e124aa41c5c10d0152061ff8492a8ff4b040fc547381b251ca98bc1d1274a4c5c10653a781c24e9aa3ec3b10f3d51ee18e9286a8f3015c0d580bea8ef00dc1ba839f28eb019c9c48082a8e7093c025808ca8e3161ca37c5b70b0151b613e85f305514fbe02b93eea8d717ec336546984a219b2a33c26f26a1519605e83f0a8c7064c0a954618b160972a2fc2f1017d517613d81af27c94a7e0d7929ea8b7176c2ec94598a0e160aa2bc31306a551562dc80bea8a7162412e545180a60d0aa03c1ab00ae501aa27c02f06b9513635a86eaa87f0f4ca1f529f85124a7aa25c3cf06c551262838546a88f161c2c15445a75a0fa2a21d35f037151061e7835ca87f19fca1253f5806e030c9fa543d8bbe154aa1dc39f010550e601881f8a86f13a40dc54358daa084aa19c12d255a1a4aa18c3c307e150be2fb866ca85b00c41a2542b8f3e1b24353874700d2001c1a954298c5619b2a13c44d02614c8e3cf9322a7771e7c9dd54258512176a0fac02303e908be066826300e608baa11c51d06c9508612a866ca83f4a9c0fd541d87a2136aa0dc31306a9506618082c4a82f1d841f454158cfe0a2417e54138efe1f6aa08c7830925503e18e8344a81b036c046540b863a0d1a9fac08126f208ca9f3c0df03894f260bc866c86430c8c1908628a78f06543cf53bd8f3a13aa9d8c265044201029d7c119275712dc0c04041818e01049a3538b81be0fc29a9c1412651155e32e8556a68b01240ba9344a6934cec394534780de4d1a598c06f166116ae13985aa8d2f0ed434b533583164cd298dc0cf27914aee1d8931aa56f099c14b4a6d80ea4eba3fcc271278d1fd61db8a6c8fe701bc9c547f1896e4aea3f4c04f256d1f860c593f48fbf016c9f347dd83164ec23ecc18b26911f461d793bc810b01bc04247c784d64d4a3e2c04f03e9054e038815282af01c40ab408180de02021c1c075070505560388154870301d41c0438580ea0e12041c06f01051f0e1f083a0846701cc119438780ea0e1a118c07304611efe3f487d88f631fa43d8477d8fd21df23d2c7e90f491d663fa87588d231f8434846cd8fc21b323cfc7f127551a2e3f8868a8e9f1fc43df47338fe21d3a38ec7330e391bfe39986fe8db71ccc36d479d8f3e1e723c5c79f0f151dfe3cf877e8eeb1e7c3ba475f8f3e1d7a3a6c79f0e991eee3e887ba8f671f443d9475d8fa21d723a5c7d10e951e9e3e887a68d331fe434c47b58ff21ed23d6c7f90f591cc639887c68f271cc43c9476b8e621daa39dc7310e751e463c887c48f1f1f0c3c746ef8f861bba347c7f30d1d1cde3f987368c271f7c30947db8fba184a3eac7db0c251a663ea8612802b1a6400a46958d2a0052349c69300291a4634880148d1f1a3c00a468b8d160052994c0eb265150160c49404a7b70f0c9ed421780b2085a96ac07b25a94b3e03d92cea50f016c943540981be4a621c7c07d071d024603b8090811b01dc046439180fa0e421cac07d0729086e02c821a8433016410c421d80b20872120c07b0481197e315865e887318b421c413980ae04e2047c077011d04de02b8136826b015c09a443f8c5a10fa21dc62d087510de3168436887b18b421e46618c561982331c62b0cc549ce03c927282d301e40b4436180b60d821b1c05b06c51c8e3238722a54b0c94952421f80b2087aa03c28926d54c7602b931ca80b01c40748152a8071434019534581ae022e03b808a8267015c0cf81328e03099c0688290845f1c041174703a68a1c0a9c3c193057a4e1a1afc021005e0d7aa00c5f107ed0d9602d8364a7ff162412d53fd8b6e1a1a9fdc0df07e51cbe3c8872ea61f09c40c982e7261e1bde37b87e10e554fe62618c6a8eab1cc43aa53f78d661b763f886dca7eb039c09d812aa7e701e40d493e4a7e307c494053ef833e02fa9f6c03106914fae0ed81f8a7d30a0c2ee46c5879e152a050c6c501414f9e07083c3017d4f9607093e3878a02fa9f0c07326b5)) (q (ReplayFast.packedGroup 6 0xaa2b11c0ab015219fc2ee5621863e0e3ab0fc0e902ad587613480c726a1586e981932eaa730e0c2d787910ea5054eb0d81530006003ca9c561b8dca1b8c38386b9045a00140405619891e055a9d0c19b04ea4e82a9cc2632a71585e0c880eb026158560cc86c6ac270c0416c5611865a18a2b07c26b04251c2603a855f03aa1f1c119870926761cc4360828f0b5d15d61e68575065a0e42b06d2832c171eec3c456099336042c57e560780b2086401480beac0b1f943d18512ac0716f4b00c6490d0157fe2a9865eabfb0cdc21187730eee1e9c38e85192bf7183c15d55f9866e57de27c8512abeb0cd428952fdabea1e9c28a86070c1e194497e82baabeb1c643f582bb0c161942af9c1a12a6557be25f95ef0c1a1824af8c563262219caaf7c4bf2a3e578aaf6c1f105761c6438d87a70eea1454306841eabd711acaf4c3372a09106630684190a31579e27b8513074257963af87a8aa2313e4a888562abc712fc24955e189f21e843da8562abbf164427f8562a8b301f403d9458abbb0a2c2f255dba3020dac8c155d9a2ea46142af918eabaf1e943e655d58ef21142392c6490e49574e25a8180aba30f7c2f14fdf80fa01e425a84ac9fb757447ef83991fb557461cd839d2191573e3238660ab9b049c85e55cb80524cbaae4c3dd066648daae3d2770ce951be2c3946eab8b0ce43ed95c38eea1072ae0c119030556fe3ba87daab7b163c33a55bb8b1e1a0aadcc077003201ec014959aab6f18dc94055b580ee01ec1509598ab6719ac12d55b18b621e4436355af89f21452ad6c37f0ac556ae1bf8492ab5311bc97555a780fa01e425995a0a5d3190c97455a587fa117420f55a386fe15a29d7c077004e006403c93af02f9568620584aeab3f19ac0c0559d806e0192294c5290c51566e0fc825cab33162c12d5597803200a40fc47ef8fde1942a37c07d00f651baacac6372b291a7634e87fcab2b0b0432987ef8d461fbaac9c4bf092951d601b9474ab231efc3fe558f8516179aac6c0af01460aa2ac5c2792b015626026808cab0f2ec45cb8335170d07a631481e905bd56169368461097a1e143cb84ecab0701cc13186c6ab03076c10c557f89be029c1fa53d5876a0c5c1ac93d5070d55f607083f4aaf70ee418b852106b155e62908356aaef03ac99e557580ea0edc3cf557384e2066c9a8525b809255c2893d12724b6139c892512789c613a4893557181b20914046556f8c7219d2ab6c0dd2ad7068405f556981ba559e0d180beaacb47e41ba920caac70f441b1556184ee090415485870af9557e2fe83c307e51fde3fb87e2aabb0ffc24a555ba4fe1942aacc4f90a31555ea9980bf00f20b7aaaac39b07323f2a918c33506fe48c2a68d4d10ac9554e2f295518d3e1faaa52d4a506a5553e7e981451f7155369b88494aa970e3c2c25549a6f208c2aa3c2c50cc555161e88680aa87037c06b8fd0aa8300dc1cd8082aa7f0de41ba90caaa7b1cc4384553b809e0462a9cc08126f208b2a9bc19101d6054aa9ad389010154ce03d8281017d1b2e1bb841b0d96019aa98c0e701d63eea365c6cb021954be046858b07e954b60bc81c8a7834f04116552b80a607e2a94c0ab015219fc2ec470384c60a44381822caa4f098c0e98232aa4b178414b5523834a544e07b8134a6830f24a89412f83164d04097552185c608ac16c551f8f1620043c487bb0b26158ca8ec6070ce5546e12980d90119536e18581770cd9533e4b784c30eda4d5693b867292eb047422b84c312de0b8c3b7830b0f2e06c4276497189ee14524b7c3fd08ae107a4b6c52512ab1eb43d0411d87fa04724a2c7a30a2924c627b935491db115c261936d11a713b442ec79d1001047622b936d083e1dc43fe4117823a006c08b48319062217245bc5930ce9225e171936c9063225c4a288d312ea01c403a8955097e53cc3c3877d126220c420292d3116d225e4768971096a18ac44b866c92070a0417e4897a99e25bc469897500ea01cc44b858912da240ca7087bd0ebe536aa8cc40b086d533e25a88ed12e218aca6755178b0e19b2a8ac3d30bb5544e1928364aa23144c3d287b8aa1f1624336434b80a20d121a0c341003e0d2aa86c04d063e0d0aa85c75d074d542625f84ecaa0f12cc2058438aa0b1dbc3d185130c1a1072a81c40b087954060b18182a9ff163c33954fd8eb21e5aa7cd4f929c153ee11e82de91db23b44aa54e18b26159a48ec61b0cd923b6476807500de24743f28759074a240a48ec8d312ea538448e846d25ed53e63da8756a9eb1dbc26194f6a9c323b4469897529ea102ca70894512621e1425f846129ef1e5c27554f590ba23b446989750c6212dc418847b0ca61fb43ce84eb097612fca74894491db23b41ee8902a9e712fc24b54e180e201d41fd840b29c153c60388075297a0ffc979d2f30f0d53be39b8762a9db1f9432954eb896a53a60b184aaa9cf102c25454e580ea01cc2b353cf85364f3aa71c6150cd9538624c8944a9bb170c05f54cfa99e19b2469c8d312a9536e03a806f074a0f7c47654c385420c324b1c23d0afd234e46987bd0ebe01d403794db1205234e4b1896d298601d403985670b1e234c3414963a9ba258c469866d0c36225ca6fc23d05b15376038807500de217425b84b5123a251448194bd0f121d74a6dc3a507ba23b2a6cc75d0f11) (q (ReplayFast.packedGroup 6 0x1d0c3a092ad26a2002409652c98bf215622a4d6552cda59341b892c90a915a163a886f4a0af09c437d4549ac9a0dc482b966d101a02dc0528059004615241fb91a72116459c111887ead0701648d382650446015c86c80b3014a050489481c502ea01048114549ac9a0dc42a490572cda203402c8023211621fcb31d6630446089c8d385fd22f5598e8999167044a17f489e564d901a598c2a4966d101a02dc052805b00b2491c8cf83f70bfa59348ed4549acda152402d9681aca6492a2a4d66d016e02941b5854927670fc491c454986e2203482b93b3016e0294b3683f124bd15162a4861d0a89415eb3680b7014a016c82b83f120ed59361129680a0af59b41b8965320ae5934826505780b2415c111880d2d0321fc964d2c90ca959fe85a8141222559f68fe836b241159ee901967986d647dab3bc025002e0d1ab3ac6550d424b1ab36c37506f20dbc406805b090e4f7c915566b8c6219ca097c2bd04e204bab31c47708f220d2b2cc30103955956406848691d302dc01288e8ac9f0c5c1c05577832255daa53c4b30cd94f7e01280170689487e09d84ec91e31e7427648e98b0e0e42416c013000a4f7a40dc6450cc120364068817101a20a440d882c91bb13dc289482f85420c3a40dc3dd10352036406882f0cba20b447488dd06de0dd402d8057216e47cc09e843320c9237640688e9105e1974416862b016e02cc02b80170046239c45288e1024e42f426c84b30cda23741f088f10bf207e4b2748e989022032437d65510dd21ae1b7837523e520be416882f06de016c02b80632cb2434a417c8a5243e015c00b802310d623a40fc81f121452036406882f102d487e09388e0905f487c417966f00b2005c011966b03f2529cb369133060a089c8bd54a784460894b3a83052279487e406886a90cb042c211482f901a59bc4358817016602940e58017004659b411181f92ce92036b37882d2cf2598c406805b00b2015c1b7883321a2467c180882f243e018c15e8864901b02cc052805b00b2005c01181cb06de59dc8cf880d0446529a419c05b00b20dbcb3b919f105f20cc391882eacf3016c1b7924eacef016c02b836f21a20504890483390520f9441954a783f245729bec5f90cd9499e1589676a2f3111484c51318626529a856d131044e45e2496c92d12a7115c23588e0925b239c22c8928916307c44984869a7460a4a416d0ad11624df4434966f24ce203400b8023105a088c112865f12a602d400b8023274e07e489e4869a15a02cc05281cb26fa005c01181f9125a59bcb3a822310d159d602b9045a13e0504882494f844a052c822492d802e008c0fc966d2cea24b4231887503e2253ab36c05900ae443e8558141221d42b6b36937d00b2015c00b8023215a59bc85581f9105a44cc0a0910f060a45ec1139658905b203402c8017004607e441681f1226559d602c80572ce959de27b89710c824c52496c017004607e402c8057104221c449681f12ceb051484c50ada15a59beb379675125211e4470567588c6119c473566f9052205c22f8820acab246c10488a8a4cf02dc0599654a15b4df4b29805721b2005c01196590446254e0fc916691634df402c80571162497487091af2cb2089493391e70bfa59ba458c05900ae59d4856937d2ce622c4391966e916320bc23188b112a6082443a482f901a20bc4095675ace60514414845f102d59ce410887100c62382a4dc54729361522b38c145104159b69be96632cd959be02b805b016e02941fb925d21b649241b8844511c159b602b805b00b2484c90390bd231611143318647125f24bc455820910e1598e05b80b32cc559ae05b80b300ae59ac0a29663217959ae05b80b32426598e33196558c8a137a9bed37d2cc6595281dd03b0282051c816503ba07604f4847566984261b5409856678042005c08c5663816e02cc26f565580ae598c32e965321b65954b2c5665886219b2b31d653241d41ae85e813d20d54d569aa8794acc319dc9ded3bd1001597e25a816302fd591eb2392d2a06305040a39030a6fb4df432e80572cbe594cb2c90dcacbf4df432e965eacab005c0119654acbf005c01196532cab07e4b2a482f841220bab2ec243054d596e179830cacaf12d4336565580b246ac111916aa6fb595c32286610c5602dc052965b0a9a0fc49be564f90d644e4b2a537d8166029402d920326fa072cb27882f102e0d3c410537d80b2461c02b90b9002e008cb2c8225044647149be9146acb702dc05a80b3014a016402b83f7241e42e48c384d9096659641128223238a451ca3482a8acb32034438812710c9595e02d8059004a005c011834703f2594c901918723ee451c1b5822310d5595602c9177044e44bab29c0b72ca302941f85139844a088c89c564f80ae42e40a09114a38308948e0564d802e008c0fc564babd653dab24c63f28264beab23c7790f29591605b80a528014b761fe964325ba4b4ab21c10b12dd5906250838eac7f0074997563d8d5a1d0c1b78353000e019ab1dc2652751587e346820ea877188c31381eaa7ef03240ca848f28764fdcb0f5639896a0612b1bc31306d20d4ab1ac1d12c6709cc10756318232044cb17c4b7086d58b61f493b7a76e1d92b15c01f004a00ac018926f087558a69548364ac4f0f441b25625817602ac0e552cf84fe078c12392cf0b0e) (ReplayFast.packedGroup 6 0x534ca70896a90ef222c3dc87bd0f4a1d7ca6a895109f221dab5dc62f0c8a194444e56b78fce19422b3c88b00ea01cc2b385690f721ef43d2875f29aa5adab5cc1632ce15ade4a88877ad6221da2b3c07500e613fc27c883111a2192417986830b1e159c3de875f29aa2542b5ac1db265d222e480888b0b122414a6984f90f721e94b58886cad67042cad256b183e21452b56d4c524d95aae30f865ead4709e410e5697805a006c0fc5693803600bc1a2569183b6086ab47c5e92aa21952b45c0cd2c3d13c60d884f0ad134c640335687879a0a0c2bc85d6ac3f20b4b0f560f83aa583a08dc04f02355a0e19c9558a0ef0dbc83b56819bf638042c88e069bf716642c98dfaa57f0b7c12192beacf70ce419b8b84a15b00dc856567783a209c4106538f84864e3ab38c40b095559b606483b31661599631483212ca7142c01953b38c624ecab28c31507320e02b1bc5312c4d54d62bc8390a15b030ca9a80649edb42b41128f6cac6714cc10e56058796129c26e54ef94e207c454d54a3854e162c15645d581ba072a2e9c5d3017a17529efc23d04b125b627b89710b3225b28ddc61d0c2e188c981919384f208621b9c373073e010c06483af0626464cb1b873f0e821cdc3b2833d08de0fa28c9c373073e010c064845d08c60cf4a7783e8a1c7117423184691cd124a631984f72c0a194248bc929122e1184487492988da116c49450c98a4258ca097c12f21c6594c9ef805706d60dbc864412fa376438c097813d23254fde316862b0911464e243919310194ece3528672a59319742ac524d89161362923c4a702d1490e0c580d1267948ae11687072b0543ee06290faa45302d405282a8a3b717f42ac51d98dda06e28dec80d106921fe112887ea37702dc05283f121c60dbc1b8836b246a04bc08180b7016646ec226925d09b2541cb3b51bb825e04f4410519d857a22aa8c9c44d104144ee0cc844d0259438e05b80a500b6438c9ef886b07e2480a871d3df00b6438cb299076a1c7016cb29892d20a941de91783752495415682a837906ee48a282ad22b06ea491a817c66d0bf20aa280cc6b701013db6111913a83eb005c0fa4549818a020a117c04527ed07eeaa885e2825f04bc02d80590a9240641ba81fb230641548ce8f6d23461974817968683f702dcb2881fb20320dd42a493df025e016c83b8833045d433e15e87d8a05f10c4244422f8042005cb32811883f740641ba854900b6008c86790e3045e07540e881fb2d2246ec817915a83f7016c00b8023237a458412581faa1c7016c83b969120f9433e80c837527be02dc052805b2cf65a3cb3e422fa0320dd42a4805b2d0204bc80c83750a92016c32e92c92d2247641128559016a016c01185f70b0e162c2f588e90482490c926822f237540662a493df025e016c80c91f2a05f092c3e2422f8abe08ba80cc05b245e24b632e848690eb1fac32a454986de0dac9ef812f0a9202dc052805710ea24b4b4990190cba1214218902f10421134867502f825e4f7c1b5836f10ea24b480c865d090a10c4b4980b7014a015c81790cfacda4322817c0632d56152280cc36f27be02dc052805b07e259ea496d65320e521d61b7836b27be02dc05293b290e305b4045480786e20ddc8f948058c6a194a097d653025e152402d80232d5a2014403968b10e2491c89084e72d1121c602d8057125a0ddc1bc9229219e10d4221890e900f0dc402c805700460dbc8d390d9211611348b3822310e1201605980a502ee0712097c549025e40bcb56805b00ae2014b45880706f2433c8ec84432ce1201e02d968b00ae008c92391db21a20ec41128265211621d480c912109ce201c99a480580b2015c011837106de469c86c91e121162014b419166a05f02dc0528057205e0dac1b89697232659b487151938a9240bc097836b06e2464c22693df2ce2528a8c9c05927be465a817c05b00b240bc8cf837727be464a817c0b7014a016c02b902f1e8659b4869502f825e016c81793df239d40be1128549205e016c7d4866d27be5a8c2fb9250900b0eec0cc844d100a5abe066822504ca1e7c99e86a700060192b38c22510e140be2218870825f04bc817836b06e24f7c83a502f8a92016c02b902f2ce241e2b56c05b2d5a41e41bc9076ad5b0dc41b79082ad571134438412f8a9204bc02d80572d56481485b9671888659c2b55c36b06e24f7c8fc56a9ad520dc41b7920cad5348141bc9202825f04bc2a45251a45e0ddc928412fad2604bab37c36b06e248f2419cfa706ea3e6a097c05b0cda5aa4b29812f2d2a17e4414c82906e25aaa097d65305fe20cc1dd805900ae0dbc1b89129234e436491180cb02821134402812e9067594c02d8829259259bc4199246ad570dbc92f56a98166029418281caad4f17f41f956a583aa4ea2b4bd6971f414d36135934ca62f088c98b56a3816e02941f95279a4f24bc2b50c7f726e55a7e2c5866cad3b191432f569b831606f2b4cc5c50d055a5e01280170c5a0d1ab4ac0b5014a0ab2b49c021002e18b408c5691816e0294b47c5f707e55a361119146a03302cc052805b038a05d49d89018ad13422cb448874ad17016c02c919f06f2467243ad15d06f2456a414d24b06f249422a4c5491052018c43a5689844621d2b43c0b7014a59b6a1783f283af07640eb8698acab193c34c87e2ac9b)))) (q (q (ReplayFast.packedGroup 6 0x2c2e32987e50ede108c15c8b0a961f116c5874b0b8ca61f943d1876f0832107257cd4bf0f721ef43d2875f2eba1f9c57c8afb0c62194c23a899295fb5b4c59296d315fa5d64b6482a1047208dc11596d306fa5b149dc8b2b15622c8c15896d907fa2c2a9dcd75127715b16bac96c904565b4c1be8af116522cac31897610ca61f94b62833315bd5d862388adead930bccb64868509425c0631092bca773153432393b92e015d7e1e08390aebb0ce4b4183a703da01fc12f53b98c0a0f342ba932f2771363e4948d8eaeb70ce44945759ada62b0411596d306fa2b345648abf297e1ee43d2968303e229d2babc54d2df95d5676d84571d395d4e19c92c4aea30c941e48390ae9f189c16d56d3896a058cb6954e1a9c21a12ba6c19d03420b72ba5c3ff07fa3a0aba4c2d9034e05a2473c12f11cd5d1e323854aae8b01f4937843708720c7c0878032a4a7168c92957438996124aba0d73f1bce11f4524573f88ee11ec502573d81760bf2b9dcd7324da359ab9cc4c31d055cde00f831f2e6d530631894c0ae6f10f4b9ac0f102255cce09788fa91ef04bc47b48c3825e230a96fcd771b26360c6b58cb307fe4b7aa7bc78529ed5cc615882baae470094b91572787fe5c9a980c10b26015cbe1678f58ae5b18dc328572b805e5ca600f8118ae4f194c3f2876f0f0a107ca5e810302a2060ab92c6070c9d5c8e05b8396ae43037c0c0571fadee12fcb8ec78b100219cab6cc4ff0c725b62b8dc7750f515c66324854aa98b5314b7b56cfad9e1ff2b8bc1a501ee05a296fd26d056213fc96f57158c22107a971d26d25c625bab60c2f32d815c4e1e685d8ae231f94328570fad6e1ee2b86c7e50ca95c2e171815105b55c263db97078f96178a929c4cb24a55c1631c85990ce55c0e27c96b0844325c42f282210a495c069978544adff038415656fd8c8e1502929c34f24a537f62c985a31bf95bee25f84c31ca15be608589a2ad7311bcb5c56f787fe578a970c3ff2bc618c497056f5883a113c1b384eaade71914a4156f187fe52f4971841caddf538ca4156ed8b4649ea747c4cb1d1d5bae16d82e32d415ba6a8287e4adcf3ba425f8eccab0b35c46c595851ac95b9606a93baadc713e49f856e18f061e52b6fc01f03f14b869708650adbb0f3430156db853e097a1fcc3f90ca95b66b66856a8fef1fdc329456b89fe168c2b556d78f7e1ee42b453b9a7724fa2b6ac337258d37ee6fd8e02ada712ac30c866c8d4b1a949b656d18f761ffc33a56cf8fce4dcab66c7bf0f715b2e2cc956ead93538c34256c78c624a02b62c76f0f6e10743068568ad8711ac22b8d2aad831a1c34286492d0d5afe165830aad7b191434256bb88d611b422b8dd4ad7311ac22b89fe839306740e4566f85061762b28c2c71f2558b6067962caa730ee4a9c415384ce054ab1ec05306894d9e0c99366a68f031c9a35535879a54d2b0ec6672b355866067963cac0b01bcb0e55e7866a579aa92c0d52a49533e31d94ceaaff0f14abf52af83324abaa45c19729154e1e13893868d2f033c34b507787ae41da9efc58927bd4946b379250abdf164caf7558f832a5862abcc3bd2af1557e070955eaa5b068ca96556d84f655b2a97c1a309bd4e7e070939ea9d300fc0405477819251daa6ac26d04594aee06992baa56f034495b4a6d876a29b29b1c26f26c51fce01b87f2911312d4444549d89665ae2a0ac1e504354e3e029938ea72f0eb4b2852d584f258ca923c1a92c0946ee0d492468a9300fc2a4497784fa4e5a4a3c1af282902160618084926b14b48dd48f38352527244fc57725a915ce2b9824d0eb5226e2c585870eb6226c055808f011a21dc00f83949137162c2c3875b07260e4443b801f01211d6e40888930119159e2b3875b0b0e162444d489987260e44205831f087922561c98391065653a2449c01d003e223612080bd0721222e290961e9113058c25648778cd620fe0b184ab0c4e0b7a408c0a90156090401883908eb7159c3ad479b87a60a0c05f475b8eb6222c03a806f0f362254a6987bd0ebe0e9c19a88888f37222c03a806f0b16259ca6987bd0ebe0e9c19a88f28eb725dc2c588988acf222c335807100ea01cc2b3875b097620444468497128e53543ae879b107e22640b1887707c213bc0d88181049a021c04490ed21de0f2ca97489187c213aa446c56711161e243ae8934902320443ad488585aa0c32408c589112612ec2b3866b00e201d441f94d50eae1d7493b87830f36125c44881631022223420584af0ae60b7444282e305e64bc444f48118ace222c43b83e109d611bc40854d59116159c49ad4d510ed1d6e3ad88939126162444348938ace235242fc075126a49b44a3475b8ace222c43b94d50eb61d5c3f3877124ee1e0cac7885f11265afcb5e82f32d761a12b5fc66b02c612ac2568627257a0b6c16f82e30ae624d49b6897c912719ac03880750b12224c48f8339297a251c0b184ab126a0fec22b841c90bf159c44594d50eba563c3af87d30f361d5c3c183e10cd601c403a885f2d725af42c4897d29e6251ab5ec07100ea227ca79889090bf19ac179885f0d0a06c430f862109e64af422a816b0871563e2b3883ea9c3188416c485f85e61a1c186858f2b1d20fe42f8589107d2566b5986a124e9224e2c4896490ef25642c488928acf159c43b807500e6) (ReplayFast.packedGroup 6 0x193c62a8c8506725bc291dc785297a30826b7cd6f2b365d526b7cc972e4e31f2553c0250ad60e4c1e6868705e60e54018801f06fa2bf46b78aa69b1b05cc12e4d6fa90618bc30a86212de602ac05e9603054e19b425c81f91ade097411594bf0f725adc96f4aa7a9060bcc30a86212de602ac05e82a70cda12e40fc8aa71adf05cc6a0c24505bd2a9e55381b104ba0b540be81031af635949718d70954f56146bd456b954e162c0128393072a0cb41e692b906fa3504bab856b192a314c6468d4d99362bb461f456b804a2a9c1ca832d07260f3495c8d412eae162c05e803104820c7c1e0837d1ade353427c856a9adf162c1ca832d07260f3495c975706fa361464c4d41804a2a9c2c5837d1ade0df40128aa70b16226c3358d411b1a5dc431895e69e0b0bf416c8eb58c423a46997854a9b1b5bb464b4d4186fa321c6488ca7154a11b460b86372e4d2a9e0128aa71a824ae41be8393072a0f041e68031003e0cb418f81f92eae363475a8f0524764ee426584bf1d214ee68ab9237245a07c41b78b8ea4770ce419b8dae9e0b3b5c71d8df3097e5722762c3dd246d3ad675e8eb51c523b145768dde9b1b3bec7758e4b1e0a2bb47034d878216107a6a0caa7004a35041be8d6f9946320464692e1194135060128aa707260f041e694d706fa35cc6bf8d9b25c23662553cd6f004a2a9c95c837d07260e5405e83c1079a00c4196831f2eae090410c8d4109f236142b5c56b0672144c3d087a90f6a1d7c44983a1187a0f74645456b989615ac6284d859922311464f8aed18ad35066a08d4d9a9a3614649856b87fe13fc2d18639112615ac3dc87fb0f7e4ee433a4d419dba37e47208beb1dea344419983dd04124652553cd6f004a4ae41be8393072a0f041e6832d063e535cbab8aa71b0e13e46a083390a261e843d487b50ebe224c1d08d7d07ba34ca6a0cd411b1a5bdc6a14d8d8f0e1e94afc8d269b0f35346c28d7b2dee1e243dd88931b0d36167588ddb24763aea6a6ce271c5e38e425f86390ad61fecbb64aa79a9a36146c68d3b15da36522b5c4ff07fe1e143db87d7297a2a9c2b5576d8b4618e4339523b8b460ccc1ee923aa98b11c422d8dca9adf00941be8d6f298a5db464b9771990a0ffcbad84f90f163054158863d0fb55db61be86312dda579ebb695e72ee159561589654aee313e4bb7d3f116995db663d846d0c62194c3f287a32bf230dabb5c3392a095bb663e92e11911579e1ff84f90c625bdc25f87870f121e2c3df87bb10020abca5f952125fd53166438ca707fe32646488c5708da35e619c96ed0ee610726b7c0251ade0a8457e83929adf00946b78d78a7730b8c15782d89adf0df46b78d831b1635dcb7b87870f4a352c9dc96829adf18c4a628d6f260227baa62c63108da53146b884f92bce35026bcc02506fa36846c28d8d08da35e46a683ff067210743b987a70eba1eecb4183a7297e07b403f822b04b95da60188240954f08ac553575b990a5bdc6474aa782a221de15782de804b00942c58877154e162c54a4aa7804a2a9c335975d10220bcc33397670b1630b4b01858b2ed2306cbad8c26aed3162c612481191d2162c03e868729c20f342e18811017d5d9e32296bd2de61a041c88575065612ac1698628aecb0bcca704aa7804a162c43b8aa7153d5d8e23995fc954f00942c588772ec65d945538aa4961f2c3c3d44aa7804a162c546863d056213e455387a10d320ff454b4aa7804a162c5535765804a162c43b8a92aec700942c5887715355d860f88b58911b130c33948778cd6223443b575d82ca0bec255861f0d095d663d687e2adeb13dc3199280ad930ac43208698a71b4e34302477f8f3a1dfc3ba863b07fa130cb7a54398216264244ac6450d01009601294392d922a3c25a96ef11295bb63d395f6ac2318cc3285439a87220fc012961115295b761eb858f0c055846a1c883f004a584454f56d9954a5bb454e5611804a50e441f96d92ea22a4c54d8aa3154a50a4250961105be0b7454687fb0c4a0b8c31e86750b1e168cbab8a9cadb320fc5498a9b154a18c4b0887e50ca6116c54b56118f462a9a41fc4b5107d57061959610ab37116c2368e8c912713fc2d18562911b2234449875b2b3550e601294392da62a52acdc1632b8150e6012822b06fa5b4c54f96d3153652fc3dc87a515262a9ea779682911b00b4017888c8f7b012c045402580fa5b4c3de8aa72852128416e82df0566566ca1c96f30722009400f93cf03f20962a1cd6d928720bf2acdc0a701760e4400f808b2b352a9e55396d30f7a50e456053b983e22e02553d6d327725b2456696d327725b24b018ad1158e2b2c553846d09fe18cc15886530fca1f5c1fe8ac2a7734ee4b6987bd28722b329dcd6d30f7a50e45698ad1157e2b2427c83392772116c56156d9815202f414d839104b6007c045543985422bf412c825b0722012ca1c56c581b6022aaf3c3392773144c93f92f6961f1dd42114afd87825b7257cc41302ce12aa575c1f112e11ef6b6987bd15fa2c0411596d306fa13e4a5f87b915d61e94afa8ad68f7b2bf4bac96c9054208e411b822b2da60df457c93b90f7a2bd458e8b2d15c62bb61ee95e68f7b52fc3dc87bd0f4a1d7cbae8afb15562bcc15896d907fa2bb257ccafd2eb25b24150822b2da60df457c8af506722cd459b8631161e)) (q (ReplayFast.packedGroup 6 0x33a2b9cc4d92e6f0f4c3415723817a136244fc2d9113e18a2b79c2f30d095bbe18f8390addb164cb3556d986fe57bab60c4bd29ee49b2b56c3e107ba3782ae4c3e107ba380a0fdc1fb25ed53f61ee8c40a4f30e84a7e84eaa4a711ec23b8a089d8b07041864e8daaa64dca6cdc5470a86363e1e8835c9b0b02e40d792da9aff0f940fd93729a9b1014265951f0925347e202974298a312d43ad8182954f06c40bf4a9f80660accb324a978f0e1df49694893863e0e522d4c77d0f0d148eb60976481db18c431b8d1e804b148c1c983cd078203b401285a90b16353c4498a9f152e50a254fc393079a0f046a78d989127148c1c983cd078216a46a7858b01da00946bf88932dde2a5e25b8acc912703b42918393079a0f046a78d9b0a460e4c1e683c11a9e0e5400f80312e4603b4012837d0c622b3425b974508aa194c3f287852e7516a62918395065a0e4c1e692b901da0df42d48c8d19425d5c64a8d4d18a516a60768523004a16a45538c8d153e0e541c980bd0c9a0c7c195807d096e10f4ae482e3194632044e58c11097e49e494245a981da30a2291c02501da18b4259866d0b16527454f40ed81da00942d492b907260e541e6832d2eae2a5c25b83c1079a5bcc1be8c511b0a0f041e6837d1126363c6a78abd1596148c5614d8f86fa592454e4d859b0a353c5694c5198a23a34556889b1645314674f8df91dba117c6c74a978b5200940768393072a0cac18f843707820f34316866d0b16115419692b92eae5bcc1be92531b0a2a5cb248c7f097e314461e83351d89592644d93f9897e4fe254bca971915494e6c78e8d155a226c6494e8d9bce3a3476a92531d61363e7618e9f1dea37e46888edd097a101427f82b12c912ab625f97388b5303b4012862d09665d9c01284b3293a03b420584ab2e6e5d441c880bd079a16a42a697570a8a142c99745a9804a102c25984ab293a5cdc1c883c10c5a19b42c5837d0b512a5e61c852318d916a6a4e8a9b081612cc255816515f204d4a4e8d85112616a454b8af3161a2b844ce84c307ba049c86d4a979136130c54b489396122c6c2918adc902307c45a645a995662ab4261889a81db20441ca801f00625c8c012889310220e4c1e683c101da353c6c740ed902200940768395096e00c4b91801f0b51572696d816b2d7d03b60768aa29e0b142c3144d8f81da2b426a3c1f116ad2b1626584bf1d29224e25b85a9890e5d120f7c2df05b60a0412040ed90220094562839307820f346a78aa7072a00c41c980bd07820f3418f832d06560c4400f9723257218b41be8d47096e5d1421e866d08aa040c2b38d4f112613e46a78d8f0c62572432993f10fca1f8c3f387150f6e1c7ca5f85630b523c1415887d7057607bc0f9822d0e0a4d849a682c301da1a42782cc0f1812302c74886210c25363e6a796ec9127326431886530fca1f9c63e8c890f6e184c44986211d22324a6a3c39307820f346a78395006202f4120832d005e02ec95c807d02d24b6c16f82e30c423a441e083cd1a9e5b62562c8112e4600941c983950062007c6a394830c5e0df456284b72e8a5bbc22a858b0ca61f943c28c23184249b460f4ac586fa2b1c5628d8f1585351e4088395065a007c0188393079a02ec05e9723257200941be977109f25ab425b974508aa5dcc31895c929da13e401887b7297e08ac78287a31a8e57d46995773aee618dc65a5773a7e22e0abb8c0250c5a2b2425b969f18495da61ee84eaae4f08948c356ad89f25ab4569571185c60b72a6bc4cb1d192a9631282d89023204401284b30c5a19b42c5949d1545148e31d84f90b46224c1a787b90f62148a408d4d7004a18b4259866d0b1652744088631153613e49f88a709023102c25984ab02ca18b433688110b165274552570fa4fe193ab85d3f1167d5bb660b863727e22d62b5bc4b3081610dca83831f069520461798810a9af535c012949d151d5ab631893f114e9579e93b92f0a9af009496fc62d0b16529a6afc4b308162bb6029804f0879184e25f87870ffa53cc2b5d70b25fd00962b5861318c600942b5861307260f341e0858b29ae3562309c6130ad6009457692b907260e541e6832d2eae0f046a796f306fa31a463088930f721e946af523b8b46224c988956e95db00941c98613072a0cb495c856b079a5d5c1be8d3d1aae35546948aed1aa5357e62f9703168d184e309923b0ad6009495c8393072a02f41e083cd00620cb46a782411abe353c6334d5f87820f346a78c050c6e0f041e68d4f017a0df46af8e910c420b7c0a897110f0a316c24c840518b1357e6a78c692b9231826a7c58b29ad184e2b58d5f1aba15ac65582b12c06355c27f80250c6e35441be8393079a1a1c1718d4f080a1f6c30986990f161a8c3f184930582110c3274d5f8ad64b7c6af8d5d0c6213e49f88b76ab9318c4b878892ab87556cafb52df8ad635526c7c4612d59226e44993112ed915ae2b5802525be226a6a4c2b12b89226e44d856b2c0648ec6cc8d891a920ce46c75585ab861ea29dcc3fd1d114b7eb798392a47700941798687079a0e4a6b7c1f116812a9e179868729c20f342e19769072d226e2b59603004a0df41c98395017a02ec1e694832de600c401786870c4218bc1798aa70cd6162c44d824105be05440b48d6f25be48ec971c46d08b631b291dd23b0fca) (q (ReplayFast.packedGroup 6 0x58c0a88635298e32041fe863509f2595460455c7980a3524ba2816302a207bc63b83fd18c7318c27c8ca098c75deca428c14980b3524ba2816302a2316463184f918b630142029385290b22243c3541183de319a6a4cc23183a4fe42368c1f18522ffc60d863507fa13e46a453f983de30b293fc64f24f349fcad74c758c8631d28b1c6470a9a1982872d8012ab131d60938c7499ef170c96c8c839d8a02fa63dc22b0ad1319619c8c6498eb5ca424a4c65866e36a24e6d4110f4107be0f789cd19111f26ae387c8939b07bc4e68c8c98a302843c784cc93a3042cbb149cd93a207bc4e69765192231ec63684f9099610146268c0b06fe2224a424c11ad7a601426c49d182c62734ba297c4939b07bc61149cb858a206a4e0c1f11695222615886430f7d1d36235964a856f1d343d441efa4f20adc64c81ef09ae2ab46328c6f181a2724231812721c242f432e90e483df5e2cc0a9279301e187c313840b0826058c0f7801d05b60b8c16f84b52ff24fe408c81b10cc6314422a88890976234a15bd279303a135c64189d1056e12fc6328c731822272c09381f716a607c485042b793a213e463289cd004a27040f882b7169212fc31d84050fae269459f877b25a5270625f89c118920dfc0fb9162938312fc0fb90a122c60dfc601812713812736315858d291a2732469c8d30ced3196a918137005a0ad40f749d1994613e467b8c79182e274420282b10c86504c96949cd897e27340f889a516922cfc96e8b46939b12fcc108c751826273496e8c64b0436084603863d303d608631d981f8b2619ccb24d3572b5d4fe616d81ef060200b4bfc4cf7897a31e2641d279303a135c64393f9190213e467b8c83189631acc0f8c7f2c925db43fd88010f461e744e2846309d60e64289581f8a9a07dc5a581f122e1606e22b975299ef321c9fc84f919ee1fec3d1981a99ef5f0467b581da4f25f160b184b5301e189c20597c503dd5b36b669810aa3b54742b2578ba4f26074bc58c2f097e306c60f8c2b18520dfc44d926d184e1e14391879708aa13ac1ee8c18af175e2c610581da4f25e2c6178c2118365b64614581bad622d2ac0cc13d216533de673863b0ce6164c67b53558c76164c9aa84ecb02f12fc2618e86b02b18ec31e8ceab02712fc2618a2eada35b44c08c4f90ac95e2e93c978a83d307a40f7578baf16603e25a816329d612bc6c2978eaf17102cbc5580dabae17a2b25c3e52c95602eaf59706b01313fc3208591300f08242925805a5ca0f4cb5e57298b521142b60c3cb09b110560188414a4f349e4ba281632ec949e66128c292e525b0493c8c18ab4312dc0b195a0a4f3307425b8c211836058c205949d07ba0cd460f84af09760df422f9278ad835b0460c580386fe0e82b60cc1b137a0f741bf84792d82307ab94c4172e5230846148c1b2f623062b94c163096a5e2cbe294eb095e07bc26984d5056a0e44b949770952f101425e8a97270960063c187a0afff0ce49c097fdae36146abe2c01d005a5f12bfdc3df0741542ea858788aff305fc0c0804902315fde143961aafb75f6c6db846313f95f76bee8dcb08ba280a08ecca7023a31dabfac635298d5fce05d83f0874b139c1d257f18b1e12ec44a57ef8f0e1e243f387bb0ca2181c2b257ed82b65fae1e984d8afd3136434357e781f604dab23d64709d55f9606f81cb2fc702ec1fa55a58b5249b290fd5a5243e1142bf0c3cb07255f7e2c98e8cafbb11642398a30afb7117c23c8a22a9eb11aca7a92c6afb3120433254fd87c253f2bebc33307ba11acbead2ef27015f4e3c3877127015f462619704af9f1204b4e578b82c612d4bc557cd87c20f7469b57cb87c20f746e157c9af5601340c157c7880a12f496957c582325eaa481c2df12060b6abc5c627082607bc00e978aaf8702ac26f57c18b2618f4339574585e65d12bdfc3cb07215ef619992c6af771fac3d98524af7312ec27557b78b1e1a02ad4c10b2b515ed60e986910e0a08b2345c68b0e6a0cfa43bc22b10ed5ece3108682af630ffc1bf846b06660f74bd8578586fe5e1493e57b1883a0e84bd7c75d0ee55eb6a6c83a0af5705fc0c180d701195ea61ff927caf4f0f842c985e2a5c30dfc970559387fe564aa62c46d29895346a688650af4b11bc2398dee8def1bdc17357a385660b62bd0c2b10c6e0afabcfd79f1aa55e2e08c978aaf3f11dc694579da6da4bc46784d85815a3612bccc12f102d5aeebbc82d89cd339a4b5d978121c728b48718e589cd339a4a629798af37130c96e4e699ca639a42328dbaaf3337bc22c8e94af2f18c431b86331a315e561e596eeaecb191417996f325ca0f4c26c80ad2ec953de9c284bd29ed5e4e1c9979187960f3444a578589260544bc256e189d65b8424b578f8796137abc6c5930c7a4b326a6c37f1a995e2ebb882db034205fabc4c27701b20aa2bc3c2db05ba01ecbbc578589765c02bc1c07900f60b72bc0c47b08c211dc4ff577faefe11a423e8dcaaeff280c2328a30aefb02ac26c577b990a4e1463b577985660ad4019548f80f2523a96dd2db05ba02a43ad81cb03015d1616e82db00f61884ba25777817a02ac1545701ae025bcabbac2f306155dce51b837f14255dc60bf818301ae072abb3c27704815d960d48d84aeaf1914b79574585e64b6c16e974385061a0ab9dc6350c6e) (ReplayFast.packedGroup 6 0x5e04bbf581d81f618a2a06c04d2819605605480ab0bb9316662c90e2af3b089cbce5813878a0fc2c07d80f13fa11ec6dd580f88ea11b450156fb87e20f1c300470984e61c22744c4c31d11396eb7d8e5ab0030fc4301495f92be252c25e8938afeb4724bf6c22523195d0eba18d82a5c7566c97157db8c72345aba1d77b2e85396e72984cb1cb55f5ec098a3f099628c2be2d6b92fb5291e52397a5897a28f2bcfc4c3097e2eeabced13922ed5e2e0288118aef735dc25f8d8281e703cc07a8628aedf1624a144c798c6231e2bb1c4b509515d0e6a58d771aba5f5c69c573f8cba47dab9dc4bf2fad5c2e5ef82091dc55c1e0438180ad9f104c255565384fa0ab2b25c3e52d5a369aafed6cf2cd5517e177945eabab056c16e55c5810e0a7c12d52e3a5c63572acdd79f08b65e7c23a89eaaaa7164c966554da7e22ed2871d0e32f4a5532971cd6b08ba27e262cd2e318b21194619554d941a116451d45a98c8610141bf84cb1b0a16a4249551d9a5632a409389e6a99732c44fa81271acd530627c95f4a90b058c25750e5a1ca49f2a08c32f2ef14fe618e8360a5b713e42b14d8589963612651cca30cd94b4609390ba9cb309ec17e4d6187fe0ff46b04e558b26554c97b4d85880a4b423dfc3390f7d35260b197f899470bcc18685ef0d05325600c8119291d323608595fc990f1e8cb834c8182b63612309c63b0c2619ca63cc63b0c7a33c263ac7510ec530a62028c74980b18ec26584052a9a19ca601c0ab09c12d2e17d815b05b51efe19b8db28d4b13e4a4245c3a16a1974866456185f2170c341455d87fa57120f7c3ff080a39620f4c2f92e860b6208ec4b7087103b60768c8901da32540f781e90c420abc313811d01da3524b29973f18fa32646378631155a194c20287e50fc61e143db87d724ee49b42b0855d2a390fe6a6584ec83d30fe40f781e9023a03b43df8c7d18de18d472884bd080a504464c43f981da1a9408e8c0507f232645568c7d0c62194c62f8c6f07fa15aa4e3d21f24e91a96076811d07f230140b182db05c6326431886a518dd1efe23d89c887f3566c2308e5483df03b4612411dac9603b60768c8d01da04740f789c708fa30e20f7c11d09f203b460586370ca61f943d18c4d2bea30e208ec1ef191e03b60f787bf01da494c53384791c0903b608e87bf1696300c0f783f901da30a464094c119450fe608e87bf169618840f78c2905e65bcc25d96bf03620fe42764c038c4e058cc07974518512d2e3df81ef194123b696c830e8f7f4fe408e8621055e189c96d8d492ca62d2c47684f918f218c49f88c87180e101460187bf06fe1e1c9364c87acaa10145a44b4b9696321a96dd2db27f213e461088ed2ba94b6e08e97630c4e058cc0794eb096a12bc26a95a727f20abc60f8bff137a118409392db05c65652b05c5632c16125a9fcc4f9023a0abc31381ef27f2352460a8c77190a190c25e84050fae1dec96989ceaca70bccba296f32fda1a0a6a4c1632e8a603a08ec11d191a352408e84f92e765dba6a4c11d1a914ad62849652a50b058c16d4c73899615aa309d2b508a1047608e88ed0c252d4eb6796ec91db11ec23089c28c2723b408e861318e612fc31886530ad618349f88b5298e7184c476811d1852328c7288c728c2723b408e84f9250a18c49f886310ca61f9c309837f1689530632984bf298150462b58652a50b13e4476811d2e164a1463ccc79080a5042942c2f31ca20b644e18c0704564a143f287b70ad20dfc624570b89f2575660f84052caa2ffaa63c3ff0ad71f943f1878524ee15ac24a521f8fca1f8c3f6876f0ef21e7490f4e518c6a394495e54c18fc61fb493b879d25fe13b417181b12d7d39460a894c68fef18c43fb4ce785c60b6c0a8976490eb21d428a4c5b84ce03549864b4b990218c45a548ed823a23b40f48ce72ef523b608e88ed1902394427c8c5b181231ac1fe965491db0474476816305b65754602980f05c60fecb858c7326da53043fe570b8c6213e4b2a970aaef732045a5c4f916953946230846d1ca15756230846d18b12d2e9f88b4a98c757543f1411d823a07bcbbd8c63097e0b6c171979d0ffa328460a8c7709f21014553577ba7f204740f7977b18c7054463b848b080a318abbdd2bd194d047608e81ef190a07a60b182db0c5a102ca4e980f0cfa07a2bb2c4612fe9339e31a863719cd5d6e029941e91db047460288ed194611b4bb08c6ca823595460b48ed980a31a208ed64b03de323c0f79411180a329c65084f9023a189c60a980f190a0ffc55387872eb60dfc62a411d83de329c08e8c8507fe12fc47681512b261e1c3b895a9139d2a9e158863d0f7d23b616d8c1505c60ac431e959125e104760f78163096a0b6c1718ca7023a31dc0818aa711d95d8e6028627301d4dc625f959326e24bc2af3c4bf2bce1db2988c5932f824c442b2572987f653aa602cc0519125ca460297632e8a05440b1976508da31f46068637298e31babb2cc0518bd5d8e6028c24ae533014b25c1ef192d571e9bd83e8ab6f0dfc3e152798b7a580c300945d0bfd21d63d38874a45713e4adb4c6da4f2195262ec263245530166028c6d180a31746a4845b07fa302cb2a84f9191935260f78c8e98bb3174602cd492e8a058c60295c708da592c63984f918d60ffc60396558c6e5952b25c46d2e8a))))) (q (q (q (ReplayFast.packedGroup 6 0x257a3bfc939016e02cc26f88e700ae20143f6949d0f3a257cc4090e08cfb19f447344e58886110427290908cfb118c41d464b82c65d3a1fcc021002e046405b80b309be239c325895f101a0fe449b867d11562104250467d90821fda1fcc64b12be02dc05984df07f202dc05984df101a239c052805900ae19f441a8463235e43840a0912d03960c1443f91e68cfb016c02b90bd2426111490343f98c76239c2308059235e015c870805b249e112c631867d0282032c0c5882508c218ec3fb827107f119f647384610c764dba325c0b70166137c2058021002e53ac089444f88c620d2223c6210c3e058ca6494ea816b02d446143f98ca61fb43ce87e30ef21f943c284052eca49b4275845100e20eb49a540b591ce23dc22380b507f2113c49c894b1076101493a87e30ef24b4c460444f8c960fe405b80b3016a137c22388e711ee193422784870cf9113e326862f0efe49d43fb93b30fc609d43bc844f1b0a214a227c057089e22b2429d2750fc61de4202976508a204849ca477f8c421dfc412484f86fa15f23bfcce70fed19f645584a10fed192e3f788f687f3239c47b886307f1128602c8057235e0af4870444f859657321fcc0b7016602d426f861f07f212cc47b864d0042005ca758113090e10e21fcc0b7016602d426f844711ce23dc1fc861f089e53ac427444f8c3e1304326864b0a3a18bc32983fd0fca1f8c3f6921f0ede49dc3bc879d0efe4b1497f966b089e13ac2768313031a0ef425043f98c5e24e41fc89228943034c0db932b06a90fe61fe89c7107502d630a8621016e02cc25084d9016a4af424f866c816b128433e88e70c5e23dc3f786530fda1e7422384ed03620c3405a85890b0e48a205ac8e70c4202d401182d90482091c1fc484b9106162c453889111751fbe43188e68943192422388f70c5e185431088e701660084b8082f329c2054434384a102d21fbc42584b7122e244c728890e909702dc05a866d0ae2175c404d69f01d91fbe23686530fca1f8c3c287792aba24944a183fd25f62392250d701088e239c47b862f0c3e21cca7584b30942245c32987e50fda1dbc3ce84eb109e214c00b80a501164b14425839f0732407a223c8e711ee111c40487ee90e7185430f88e890132024431c461108311ec410480990c6214c42081271011218e25d886310e622ac25e88ac90e712ec31786530fca218c3db861510e620844929301121e0bcca7084b70cda1a1c11585710b1e24cc94188fc90e712f4093882490c7187ca7547ef8fde239c261895f0976187c43144478976239c30f844712be21cc2618863a9d6218a439c4470fdf257c25d861f098353ac429444791ee18bc324844711560ac449787ef0585111e324866f0976239c47b862f08c2131425e84c1088e22d44a182b1100a56543f1871f058621cc1fe9883123521ce1388779025e114c34c831906aa1d0c437c72d05d1111e47388f708c218bc22386530fc61c7c3bc845310de0ac4161851f2ca921be31784610ca61f8c3bc8453069e2292223c8e7097a192425d805b00b2015c1fe8447215221ccc41886e90e7016c02b8059215222b41048872b107185430f84b311d312a433688e90a4562060a084ecb0ff14849d94c638fee0af46318804b0fb049c0859032a6bf032c0db935f00cd61ee1b5923892bf239c4af84c3097e2492470c12f11c123ee41d84c3104123de473812f11ee203432288e191c2130c47d58798bca5546aa88650b0ef460c226918ab0eb1e8c3db8971302207b41158258b0e7162c1508600844313dc3fd87fd0ffe1e8c3d8869f044161c64b1823d1549258e2c4896292db18e44b6552584d25492c36c13b30d9610e2c39842a90b12d4a42552d81ae54b2a74c0c529d15b3e25a96ceaa3312cca8c586f81de04caa57c18d295d253e111894eb0db062cc1a561986ea00f403354a580ca001410747dd828258641b792ad0fba004400194a4b0d70a7c14c80beb0d30bcc186829f2e89619e284835c9f2712147c95865a5865e2ac31c7a30a35618632485d10d0549e693c8724b0bf01441a1585d873244a2c2dc0df26d553762e094dcb0b3614c34186850616615e184985584fa55a2c29c2f705ea02fac28d069027a42eac27c4bf25e15b6e04396dab09b01e403e84ae82a7187c3108100818f031c0a9584b9a66168c69a58498dbe1aa24ffc47508e227fac23c3ff084160f61e083f0a2df453cc1e916e9d132b147448eb8b08b06840be57878066057cbc3456b897e15aa481c1a112055f4ebe996f6b08716d42bf51418ce24502c20c07900f60b7ac18c07d306160fe0d782dab07b19c48b6583b878a137ab67c1612d9d60e626f84acb06f02f4c1b57f3814e5fca98fc0b9263d60de05582a6b00302a405e9800b0630c7c019582f9d0260bc778503fb06240fc0a09032b06b039c09658338542097ac18c13d028e4252c17cf0f1c1a393cbd88ed2b05b157c11954118c4e1894a0857db8cee4bc4bed582ba38e08948c44c03814e300a6b0cd6116ed60a6bc784aeb04f0a242ee415982b205fc0cf8100aaef1134abb579d896a5e72c12d6270c05608e8f792130ce2485abcec41302c25e74c10d7bf095d5e7625a976309560e440b092a8a77307bc9dc8e6282bb057425556fbadf61812bc0c03900cd54e62af9538a2735e7489c912eaeff) (ReplayFast.packedGroup 6 0x1e4c1c54598b1251622a0c6210c4a1502c45c07700f65662a2dd45b0b014d1e01b9346a7bb1fd49ee958eb113162ca144889880a0dfc44487b90ac53c163248f04ae1f18d4b8795f6910b221412d5887847a4f7cc42c25d011703640455883867257dac2bd8571f61601e1b78375300d62061b78f5cb0ff18ac2ac5807b00e3eaac2bc36f1f553d0e1b78fa89e7b3cf47a18f41019e44c2c2ad8270c053d1606780cd1f093cf67a285fd1e79614e73881f1176d579659581f1151520464088c88a65b4cb45de43a98752579428d50e38c5a39940f88bae93ff27fc871847508fa11ec3168dbaa1c718ac31690e293ff18ac4ff8a3ab087353c07653eda7da07e24ffc62d13fe288a641d86b190560fe19a8a10b01b036c1e083f2b0174c5428958079f46014cb9f57e383a25f5e132820eaf331a9c032574f819e5862b9fc62d28155cce0858b04ae1313dc31993f0948f5f5c5238a508def09c415e86f70421582e1bf960aac93592445b568b8b1259ce283857eace31904c03566fa31a42fc15e91f0a9a313fc2c894d0acd706749e6566783460674b80564585e66014b5e964525c9227e16b88f3113d5916c2b9774abf3021c12f548d8c5a5232195c32b09460e5aae6c2f30611572e91c9595ae7e48d2ac8d4b30a95557611c82dea2b70dc48ad5551a2d619748a3542d803a50b2a64c0db2b6552ce142961aa94f0dd48e9544987a66152a1ad80d0a35509e1e983cb296145f60d4983ea27f45f41128223227d45f689a822722f9504627381baa767033413180a0a747076c84549399272089c4a553958c5a529a9b7c89528ba4b929afc4bf2cd5220e25b8882939b0ffc27c83390a260dfc4e65357abf211c4b87534b80a210da9a4c4052b554cae2c98564a5f7162411e82dd05b2189407e91bb0b054b3e2839842a59b17ccb4340f581e203d42555283896e10f2927c5990c724b32914c5b52961487e334817e91170ef444551bd818601a28cec5d30bae0f4c342512d87860d8a870d8530d0942f62ec94490bb542a6aa885e8a12307c460648ef8abe23ba83dd5cb017d24e601d89389ca300ec0334d85829a050485d40b3829a02ca673c02d0225318e015834498b700dc04040f381e6044a57ed2a7211503ae0758156938f06b498e4983879658824afc18b02824d7a4a9c48b02d10c8e191834492974e8c1484943a59e19b249cc22700c924de18b83b506a924ce01b8066925f029cbf1492581f604d2491c1ad0271246e03980711fc51c0e0e987028e771cec35e4917a8220b62489caaf1502082458d490f83c609fc99748fd833e05fa47dc00d00264ea247bc3bf076613aa474c3bf0b65167e2c58258898f167c263867291cf03bc09b48e5850e0872470c1ab0271237e3b796b291870334434806891831a8440248bf8b7a150245dc3ad07d522d631184ab095e0cb4bdf48adab2219da455c4b5285122a61e5838e914f164c64395ae914b0f7c19a88a18bc6575c2894883a4de10da2dccafd0b7215f243fc3b10336316a3d9c7b30ffd21ceb65935712e1218e9a4822c90a703541d8930c90975c242b1484580a660c2420c4570f865ebc962483b8a42482241ac2652d1520963d1876f0a360ae42104693862a011c3494821a606086a40bc53909b5205601c80e90196055cc248066902706642219834901b01ec13f80be8fef0ed418b83528fc303a40c481568d9700e4365477f8332509a3a4c54929661f8234ec5792cdd13962db8600898316dc2bf444f896659c20ebc3e5301502d63b78748802f005cb3940b38282427a00bc017016a239c02d805709821a74227880d2d3a4a6c25d86850d0202cc27280b3101a04bc47381d709ce1dfc09388168eff015cb2290d8816702cc0529658889f239c227877f0fee130409388148fef239c260844f0efe1a7400b805905e60b2c3f7d189057a47ba227c461089d1dfe34e8057059642ea34ec4c1002e121cbcc8127016a203425d868505c6239c25e8643025e0ac416087210ede590c46f88e52de65274422467d819a01a2260c4c10976203405980b709b2239c40988bf08c649d43f287ed0ede1e74b2188a90c5a12cc425866c8983005c05a96f31141075e02d8057212a11348904017802e075c326848687f3141c4b141d7ace6239c47081d7016e02cc26f880d05960fe2250c63b0d3a4db21fcc0572b9a22fa0ebc67d11cd005e05b80b309be02d44738057002e075c1fc84a1098219f641a88fb1019130623198508943198c49b43f980ae0fe4410847b30a10fe602b846130a223ec90941d7802e02dc05984df11ce016c02c80572e660fe4318867d25ee1f8c93b84c109864db492791af21c241ec2508271089661fc0738197027a04ac0eb943489830fe4b99867d25ee1f943b78017016e02cc26f877f12be541c48788210216107c1fd84c08eff04bc02d805900ae493c8d790e1210e4ecc3fb987f077a0d5c0738197027a1d0c956812c8cfb1fbc1fcc8e72e660fe433e84c308c646f233ec3f911ce005c49b880d12be541c4a9890e87f35ccc00b80b70166137c02b83f9126e20344af9507121e20840859033207e02cc05280591042072c085830120de467482c43f991ce016c02b84c3101a438483d813d1069005e05b80b309be008400b83f91272599c33e883b02261dfc4c1880d293a)) (q (ReplayFast.packedGroup 6 0xa402c818502d2122c7c78fd101c24f94baf907b1faa3f3c1e381351fb23ee42af844d27a93e3e0f1802d1f7a3f0c0e783af01a63e4c7ec826f1f1d3e4e0f181db04ae4b547eb4f9185fe3f1a7c7c073045a4cec360818b1e813e360d085d49f170c147e34f7f819e01a23a7cf751f82076c06a874f0ec21f043a083bd06de0fb418c851d04350c661b783bd0fa24efc1ab83191f9e13144c18fd49efb09bc119953d0b5d16b61e5832a85570b4433780ab0502090c95f82ab0ab6172c2ef85ad1fb13dee03996a49e7b3cf47dc4f798a420ef43a0936106aa004c8644f7581aa09cc1128f6f86de222a7add4011fad3d6603980711f863d4e16a8fba9ea309949854f4fa54a3f327a5c5311fad3d1e9528fce8df73ee4aa786fa9e873c4c3364983875e3d0c3e0874106aa0c4c4c18fca9e87061c13485e1075e16bc2d8855b0cde5efc923802f1f7606447a0c1351f71260e4c184a71f7606442b4cf3b1f710c661898fcb001a0c4413485e101aa0ebc36486c727761cc438383190b5e14742908fc12c7a3efca93821f1f850c6618b83130632004c06a83af074e1d5c3da8c5d0ad13cfe1de85751fb13cf6a918fba9e77061c09c4f318a420c4c1de83588a5314bc2944f27817e5374a4183c50c053c961b5836f24693c8ec0794c508fa11dc512447588ea11ec7324f1fa22e05148474f1d828a052c0a690289e333d7c7ad839f1e313c5e065935c82bb12d40ae4d41aaaa41ca4ffc9ff20fe0e747e849ff873e0e647e74349819e4edc45d41018c560a84167810082b33d0c7d74101820218ac31689ff1f25046e1df879e820318ac2c583491a8205641eb810131420dd42f98f1f0aa904061a482a11e3a05641a48d4104865874acb811b02020a8c14d82a10bbe3c8c78b839f0c563d0278bc0cf0c5618b4a3a80850d7a0b3ca9d8f310ed604f41f58f3f07564fba0acc3491a82090c2c598a31e2e350412183490c56162c2ef98a10aaa17f42f9851d259e3c7c7928f7d1f660dac13781591f4d3c5e1a48f171e4a17f47944f178542040408d8d411e4e030c78b94749e4f18ac31682cf2a763cc47c8813d1e7a3cfa78bc34905423c5c78ec62b059e3c7278bc3491a82090cb0e862b05423c5c7938f3b073a3d061678f8c9e7718ac1678f8e9e4f18acbaf82cf1f213c5e12186170b1615fc2f985f51f610d1e1cc88bb0abe1d8c3a8838282370a6c150811b0196030c7a793771e2d046e315858b1e82046c1a398a10be61554793824f1eb63d7cb9f98809e4f18b478f83411eb53c7e30b8243313615fc7cf8f7b1f4a0dbc1378f9b313214e4ba886b31ed63e749b2869383aa60b21a3c11b02020a841a483471e4e3d4c3498f1e9e4f090cb0e8f238c5a51426a0c2a1068d046e08d83498542093c1a3c62b2e5d046e1508f41068e00f408086690c5a162c2ef8d411e4a3c641ba82430692587403386b10ed64aec7938f3b07a622ec791838f0916129c78a81810312205408d8f1291770e6445d4f3b8c2e3cac2bf83b32f7e0fac1cc8f229a83040431582a10bbe3504c50837506d615542f98f5f1f663e9c28e82431efa4b3c1378159aea205647d64d418c565cbc349c7f3069318b40a3953b1e610d1e31582cf1ea1056618a839d2a71040631582a1059e056408080f10cd2186c31682a30542072c08b8d4103010566b4b8f59007604040778f3f0042009c016862d053602ec0ac8141022e3d44ab681751f163c7499780c301023da435b8223057a4d84b3b4159817604040778f3f01e23d2c0c896971eb20394017801b0042009c01686690c5a186414d8159035e55b47ca84ab022e3d2c03886690c5a06041228f7906920e3c0e98f8d1f1e1a4c24786e302ad056679f8f8b265e3da411181d1270d04060108027005a19a430d862b0c320a8c14d82a1059e3d1c7b781011e7e0d1c05f8159034e3e2c997898d057a3da21a3c61b0c323dbc0808f47054218ac16796971eb23d047c880cf01ca00bc00d802d0c5a0a6c1a38f3b1f2d3dbe7a3862b05420b3cb4b8f591e6203dc7ba819f1edd3dd6316921f2c1207c44c44f6f85420a8c0e54f47854218ac1678f31004e0a8c14d813d028e3cfc7a8962527dd3d06150862b30a53cf60cf93589e770eac315828b0be6155479d8f3d0d4e39449d2961906de3dac29c8f9a9e7b18ac2aa851d0c2a1ccc79e8f4107920f3c29c8f6f29063dd47b58399272e0dd46d284cb1b693d0630b86151d213cf699386cf04465264b1a934d1f320b547bf4f3b8a3a3d1c7a08f3d2c3214e43538f3b264e088cb1a56518c565942798c62b059e3cc2c29c5fd313d438e067837907da4eb403349ff93fe18acc2990e308b63b6c0f88bdeb0a718ac316845708c2614ac51c62d04ba5874a28558b843e562c12e58a18c560a84c4fc2cf1f2d5876018801f2c396276b9f84851f415cfe026973eb13718b41a058999e3e3e6cba8808507363e72c4bd33d2c9a00460088352b12b4534111918cb1270b7c0d382d8a26b428c89a82bd22a14bce0f693de89270ffc9798492a91704f4a45583989ba60e405f5891a2fa1382c47d17d09bd127624e8982ab73162cadc588d80fa01eca2348bf8c46187c45f44f387c213ca20fc3fd08b6107a9d5c07700f24eaaa30c07700f65182ad3c0d50e05325601395a7192960e605880ad00fa) (q (ReplayFast.packedGroup 6 0x1c400080091f7606940d38fb91f920504b449498806b3f5c1708fbd02363f4406781ab1f9a04b47e080bb006a3f6429884db1f96082c138826b04ca3f247e18fc5035e4c2c9668fd52c3227fc2739444841702ec0d58fcd006a3f6429884db1f96046c7e880cf041604b47e0818726a21afc35582252c323f147e398530be6155a01ac11b1fa2033c0d58fcd025a3f040c3988104e64d44355961900ce3f2c01a940e85c3046c7e880cf025a3f040c3819f033a06847dc8fbb2a623f240388271057a620499c420b8a3a06ac7e6811b1fa2061c05d820b06ca4d0418e8fcf1f9601d4aaa86fb2776177c95b420b825a3f04138820b040e3f24985931905c11beec29811b1fa204b47e08187007a586437d86a704121b3c3cf807100123eec09581a51f7106ae0968fc10e023ee40d58fc904e2061c0d28fbb00e2046c7e8819f1f7a034c0d68fd506de4a442ef87f9256f3f1c9648fd6a52b0d9ca2b47f982363f443808fb9033e3ef40d68fd509ce3f4c3fc836d14051fe67e98701303a3ee2380c11b1fa20ebc0968fc1030e1c047de80d30ff211347ea81af03523f247dd953104e20af4038814126711fe608d8fd10e023ef41d780d30fb91c0608d8fd1075e04b47e0819d034606847dd8fd51f92033c22687f8823704b47e081871fae046c7e481a1034e06bc9858fbd1f763f5406580710e023f3494a8fc7294251ec7e28fcb04ca089401e9332a52b0efc1db8fd90b563f3a380c11b1f92069c7dd807103423ef406581af1faa06ac7dc953126163f5c0968fc1030e02e41dd844d22765abcabb92ad1f8a09ac3568fc3274a4ca47df411b9fae02ec053811b252916ae1929636823716ac7dc819f1f7a032c0d28fbb00e206b47ea8fd7025a3f0405d80a7044a0fdc0968fc104e2061c2ef85f1256e3f6408d870a8b5762040968fc1057a3f5c05d80a70b561c047de90cf252b5a9c7e245ab825a3f0415e82711fae061c05d80b90dae4ab43979313266a088c1128fbf1f8a3f1c9cf85fd252a090c7de8fc305d6032c03981d52c1e19bc2d5851d251e3f6299ac12d1f820af47eb81870172415cb3b93d9019a3efc7e18fc52653090c9cf5319a63201aa985c1a103563ef40a08fb89f2b51347e546fbb0a604b47e08187266601c47dd81a5034e1bec7e44701833e06747dc93291f750b860d081ab034e3ef49a98fb8825b04b405c961c83cf14e410c412d9f7204b405c932f1f7a06840ce81e503c60b82096c1e70196050499a8fd92616076c7df803b00ca1a9c35786cf0e2204b47e4870128a504b60c381a71f2a54c40965335a66a079ec4080b9043a3f5c05380b9265e076c7df82271f8a3f1c0f382ad0a9a0b1a0f3cfc7044e3f1418282ff03ce3ef2985c0b926160862a29cfd728a63f12c40c92d30a73f4caa7981d829a067c7de492d9fae24b47e3580f9f9a14741b14f47877a0ee47a38fccae5f11341ab5335921e3f0c137807301724cbc0ed8fbf043a4cd47eb83bd0a723f320f3cfd701963f240c380b91e265ad4997890f043a3efc00e803103ce07947e1851d0a7214dc29986291f9a3f641de902922621aac7e58e5106e23f4c2138342a8a702ec05380b90be614cca3685d7043e514a9a9d3531f75128e48780731f850cae12182a88253033c361402383c63f0c03981db1f7e3ee4b978285089a3f540d781cf0a3a3c4c7ca8fd9077a008c1958fcf02523f44aa180e11f7a3f141139334865702ac0f181e50a1600c41958f051806129c16f432b8946552c19540239f7e3ee42268fd5039e00a401180bf078a0f2c7e88fcf02530c5c01d93bf0d2e1cfc094868e9f2b4c2c0f18fc303b63efc01880290046589c7e6844d1faa0f4c94f867f035e3e54bafd52f1f32038ab97c1e31f86076c7df80310052008c1378fd92dca4a7c7ea844d1f9a14f4b1356e584de3f641318fc526163e52b52c90f1f8559a61e58fd4a7d700d401d93eb1f7d5876997802d026d4fbe06e93eeac2f0eb418a8382aa7b002409543f38a3a54f47e8827f1f8609e47e282871fb2098405e80a92b061e44b0b85b10bbe0fcab0bc0bd017219bc33884df1fa954f613f8fc300e609e47e282871fb2098405e80b901aa0ecc2f086c90d821cc436f85af0b62157c33786711f9e3f54270848b094e3eeca988156aa73065c15e952526a24d6c9b0800f04255496004800b2cd153161428f751f81528e10986d52c2d51d62f096e48e130ee4384540181f260727cac0e11fa251d406080e11fa203747de94011f8202a47ca8fcd294608627cac0dd1f7a05040c5807301c23f4406080ab014e0dbc3ee844d1ca23f5435386ab0f3e40a41378fc91f2a3f62a51c03101560d92a3ac3ad075e3f3c9a08fcca80301cc0a0818b04d6088c99a905707620ecc7e38fc91faa3f649ebc2ff128d4ede0a08f40a70f098c1165377889a3d029aec21f261714cc7eb529187624a4296ac1af1f29487e9838fbea11f14742ed85f31fad41ce0c682670f3d40a6039826d26a13ece1d783ad07663f347e78fd91f5b3d2c9a04f9d84ca09ac7e293d71f853e661e38f958cfe137a79ec199032a3cf27c9cfc5044e549218cc31907d93e3eaa1836f044e00ec7bf4215842a07940f181db04ae097416c8f8f01ba0c0ca514f8f83c6076c12e85890cd6079416f82571f86085428e8031005a) (ReplayFast.packedGroup 6 0xa0c7e48fc30dca110c0ab83bb076a122c7ea8fcf072e173427045b385563f04a518fb9032203f47e680990a420ef42d98f531f8a03343ef82bd0e123f227a9c5b3017a03f47e682ab1f82528c7dc819101ca00d413b827b1f863f240ea82bd26d64d8c7ea86f50dbe49340ab45b381fa3f341558fc10a42528c7dc80e50042009c01a85b30182033c05f8fd1078a0f047ea93dd1f9d16ce07e8fcd077a0aac7e0852129463ee40c8807101321b1c36493130e8e1f7c2d98fc5044a4324009800506b2049c99945b3a9463ee41558fc10fbe3f1c15e8fc901fa3f341de8191013201c436487470d8e1e4436086df0a420394017803505fe0bf433785b10b66055c2ef855b09160ab4b7f80ab1fa20e5c496d3bf1f9d1f7e07e8fcd077a528c7dc8191013201c436487470d8e4c4c1558fc10a42039499c872fa66e084c009806306a91cae07e8fcd29463ee40728021004e00d406080cf017e3f441e283c11faa4abc7e742ab805a0aac39580cd23263f12395c2ab0e561cbc14284431f911cbe15593a48e5b0f1426c472b81fa3f3401683bd1fb20a1c10c42ab8a3a3f5c299852d0555169ea518fb900e2064404c94ac8887528c7dc80710322039404c86c10dbe518a155c0fd1f9a3f641de94a31f720644038809901ca00bc016803504663f14066932f121e1b0436380bd1f861b7c3c881570916552c1cb8fcf0abe563c2d994931fa903f6a518fb9005e03f40cc94411fa903f6a518fb9088603f47e08fc7057a3f24b3b85a70a3a0264017801b0042009c01a8f130e121cac7e287df05fe3f4417e80cf0cde1924bbc82ab04463f5c7df852b0a6218a47ec80ff1f7601c436387910b66156c95f42ab805e009ca518fb908860af47e480990b4e1474b3b8709006a3f1c3958fc505fe1f7c7e880cf05fa3dec7e182d51f7601c49d486c703a21e447df82ab06b91cae39583d1289d1cae04c80cd2cee169c28e82251ef63f0ca518fb908860af47e4872b1ea201c47a9472b9fb200bc2f092871fa11c2613d82811f8a3f0c06682251ef503f60168217121e4cbc7e28fc3050a033407e8fc88e0b3f24a998fc28dab528c7dc8021004e00d4a2e80e11f924f2c15e8fc08bbb0b547e145a7805e0d82221d44f079e3f54a518fb9075606641e18fd1019e039404c83c91f9e01d49ad8443125a3f4a29dc8171fad0bb6176806886bf089433e82ed800a0832096c6d52c1d03f607e8fc5025a3f04119c2790dcd04b6a518fb9032e01cc04c82bd025a0eac1e783d101423f547ec872d274104b6a518fb9057a075407e8fc5032e01cc04c802f0e121c14395935104660bb42ad866f0b4e3f6413e8f4b0bb903f6a518fb9032e026401780fd1f820af409687090e560b9a096c3ab079e0f44ac18fd50e5e3f6207ec12d1f7603fc07e802d1e2614ec1af92b9817a0862397c72f27410d7e789812d1f7603f407f853b06bd1c269b094232c1d04b6a518fb9032e0394017968902ae122cc2998491f8207543848fcf2572156c9b3812d30391c2607294a31f72065cb44815730a661247e0802f06ca14743848f4b1fb1614e1e783c91faa123c7e7584986be14e47eb581d9fb20ee49468fcead13528c7dc819700e6026437180a12cef0eaca2746e58dca1c1c0ea94d4ac9b072c7de561d8dea4cec11954a3a94623847e4553d844a3f12a98c3cb1f9d54a60108027006a030406780bf078e3f42a51c0f705c614fe07c82da8a7714ec29f8628a94300d409c53a5805a086204cc09904c21b9e016932e81f7563c7e74099812a0984072802f00360084013802d006a3f04139827104ca09ac7ec8fc91f8a3f0c04c956d017e3ef4bbc82d51f761b9c12092bf279e3efca9485d71faa528407d84131f720e5c0a08fcf274a6124ac754a19e2614a47eb46e79f8209c47e4809904e63f6437392d51fa91b9e7e0826b1f8609cc7ec85791f9e156c1388fc905aa3eec04f80e5005e123cac786e70eaa0e1c18b8d8f1f9902667e082731fb20f347e783d11f9a0c5c1e98fd5004209ac7e182651f8a09c47e4809f01320394017801b004e5de416a8fbb091e563c37086e70eaa0e1c2ad92bf1f7e074401d86909f3b09cc7ec8035078e3e72a4cc6810c3a15f2a29c895059951160188360a777063c948539f8abe3f0a9b5c273089a1484a51535387660ef41dc8fd11f9a3f3c03e87dea69f033c78996191f960c84033836f1f9a3f5c29c8360a66b0ecc13a9350a6533f0c03986a70f3e4c667e4930b832e15a2966c277265119f6112867ca56f0ebc06791310282248c7dc497784fa4daa3fcc0cb029a019a2abc5570336063c7e48fbd1f2200d42ea4557877a09bc03989770ff214842ab47f980e609bc1de80cf0d921d1c1b780350ff125de06786c90e8e0dbc01a851d0ff35cbc09c8fb88e030d9c9a742e187960b847e793bf0e7e4cec4878fc304de157c11846fb9f86073c35fc26f30590b8628e82e10aaf5a8c7e042e18a3a0ebc06780350a423f641e9827d0bae4a3ca1f855b0cde3f2410593d3017e3f0c03c81d526ce3eea105c27100ae3ee40cb82bd1f8e25dc7de814105d61cac39686d32a7a02820d5d64d06a5046e989960e806b00d408d8fd103563f3405d83751f2904b6b1b8fd6806b046c7e88035075a3f3c0d58f4e806b0b847de811b1fa2033c0968fc1006a)))) (q (q (ReplayFast.packedGroup 6 0x3ec7dd811b1f8a4fcc7e880fd1f9a169c7e0815701323dba08dc0fd1f9a169c7e08521025a3f5402e81570026528c7dc80990042009c112815303163ef49f18f751fa1017600985a71f8203f47e694a31f72026402e811b02c23f6429095391f9209ec1408fc51f860894a62934d1fa21bf43a3957b1e623f3c9448fca823702f400985a71f8204b47ea80fd1f9a528c7dc80e50126033c0668fd11f8a1b5413e827702623f647e186d70a42046a0b0c0130b4e3f04a518fb90132039414482831f923f0c0cb82bd27c1017600985a71f8204b47ea80fb1f76528c7dc809901ca129c7e7807500ba05847ec82891f92065c9e2416180ba03ec7dd812d1faa129c7e7848b0026169c7e080fd1f9a528c7dc80990a4254e49ea8fc90abe0a047e1405d817a004c0968fd529463ee40728093019e03347e88fc50daa09f413b81311fb23f0c368875107e5004e2d38fc1025a3f5407e8fcd006a004c06780cd02ae3f447e280bd0daa09f413b84d91fb23f0c290960f2d0a0fca009c0fd1f9a528c7dc85a71f8204b47ea80fb1f76008401380130316065c7de8fc904663f6402e93e31fa23dd47e295690606589202ec0a9017a54bc0e682f502c20722009c5a71f8203f47e6805d1f92004c13d828105123f147e18fd900e6075429082252c75004e00982ab04223f62009d4a31f72169c7e08013024e01747e480fd1f9a03ec7dd809926a21b04355933b03fa0bb410082d5045a3f0a176c5a71f8203ec7dd80991ef617720fec209069e01aa009c05d1f9204b47ea8021004e00d40fe80131fb20aac1e98f99046619fc94f8397211e038a02ec0fd1f9a528c7dc85a71f82026407282bd00263f6415593510d824ce43559361072e0d3c1a882ed0b4e3f04072820300ba1a3a1cbd4a31f720264072933926a24d843a085a71f8203f43978fcc802707f42d38fc1025a3f5407d8fbb01fa3f3404c80210a4208449a893370e824d8411282131f8a004c9f9835506de3f42108c0fd1f9a169c7e085210b1e04b47ea80fb1f7600bc0108027006a01cc03a88311f863f3c1e584a7072e02fc601857b2e3107f62d38fc1025a3f5407d8fbb01fa3f340178035017a07f403980751f863f3c14184a7072e3f64270857b0a425c6441841fd83fa3f142d38fc101324d449b082111fb20a0c7e1822527b1084607e8fcd01321484112821083fb169c7e080fd1f9a026413e82771fb23f0c290807303fa583a2d3c12d1faa1b9c13f8fc3050e3f64039809904f23f1406694a31f720a147e481970d921d541f980bd006a13621f9c0fb1f7603f47e6848b094e29b47e7423387a619fca9741c3894e0e3a0abc021004e00d406080cf017e0f147e8412d805a04b47e093311f9204b47e082331f8a0334a518fb9033200b410d83f3265d04b6a518fb9025a0af42d38fc8825b055c7e280fd1f9a070c7ec8521025a528c7dc8199089a0264072872b2a4a4d6a2d3c1571f8a03f47e681c31fb2148409684bb006a3f1c17f945305f904b607e8fcd29463ee4072827704f63f0c7e482bd025a1dfa0e1c1571f8a528c7dc819901fa3f3422680fb1f760264072803504fa54a4155935b0b4e0af47de8fc9060603740af81c2855703ec7dd802f0555169e0ab8fc504fa54a4a518fb9033203f47e6844d013203940a0933c88871484112815282af0334a518fb9033203f47e6844d01f63eec04c802f044a054c2908fd91fae055c155c07300ea3f0c7e783cd0af2059c1cb4157a9463ee404c81991f8e03f47e6844d01ca4cf49ad81412a9e0af47de8fc906020b220a9d4bb11f60d6207dc0fd1f9a528c7dc809900e206441558fc10fb23f1407d80cd0a3a054c7ea844d07761b243a38359002608949d441538b4e3f2401387d91f8a008406686e501f616cc7ec82ab294605440a980fd1f9a00bc00d867f02ae0ed41d78fcf1fa23cfc2a385f10d3a1c220abc5b31fb2169c7e4867f004e1f647e28443004200d406686e5017e528c7dc819100e2026407286c10dbe055c2458c028b4f1f647e282ab1f82528c7dc82bd0b4d1f662d98fd905563f04a518fb9032201c407e8fcd013203940108027006a09f4a9486e5017e03740708fbd1fa205041d78fc72aee4ce47ea82bd27ae3f22372c5b31fb2528c7dc819100e203f47e6809907560f341e983c70d923f3c7ea8fd10e8e1b9207dc5b31fb2528c7dc819100e203f47e680991f8a03343ec86c90e8e03ec1e683d3078e3f3c7ea8fd10dcb0c5c226836f06a503ee0a8802f00360084013870901fa3f34a518fb9006a16cc7ec8fc508861b941558fc1057a3f2496a8fd5089a009c01080bf019a064404c80710fb21b243c986c10dbe039401780fb0cde1344245848f1f9e15e41cb40fbb02a15e407d47d9a9463ee41558fc10dca0af47e48fc5088616cc7ec815101fa3f34017801b0042009c01a83ab07760ed405f8fd51f9e588c2bc8709aef20b7a372cfc508860aac7e080fd1f9a528c7dc8021004e00d437283ab075e02fcaa187d91f791b967e285a71f9203342d98fd929463ee40c8807101fa3f3404c80e50042009c01a935b089a3f541e9929f0cfe5d7a2d3c443019a0aac7e085a701fa3f34a518fb90042009c01a83ab075e02fcaa190cf1f79110e06685b31fb20aac7e094a31f72064407e8fcd01ca00bc01a80bd0512) (q (ReplayFast.packedGroup 6 0xd47e880cf06de0ebc0f38fcf277e1d043b280fd1f8601ec9e993cb1f82048c11685df0be60fac7ec955504e60bb49c782231f7d048e02b8fb902461a5c13883468247062c0cb812281fb3f340508fd103ce3f3c07e820b1f8209ac11985690d2d082e05b803500b209e483d40fd8456079c7e78fcd1fa20dbc05b8fd7006a082c7e0893501fa4f2c2c288ef1fb1082e05093bf0e7e4cec7eb81d503fa1afc7ec41e79f9a3f441d780cf016e3f5c009803500fa4f2c7e081e7041608b47e182ad03fa09ec7ec8fc9263240a49b09363054f0af47a0422d806a5a549e9420b816e00d403e93cb1f823f341d780cf01423f5c1168fd904fa02fc02b8fb904663f0c34e866f05e6082c7e44233875e033c7e382ff1f924c6415e902926c2583a116c3af06de033c0508013006a09cc17682231f7e3f1c18282ff1f7a3f240c681f51f864ca4814874106aa001c9db806683eb09dc19541e7816e00d403e93cb1f823f447e68fd70be63f6413982ed04463efc0f382a103ea4b620f3cfd70be63f647e885f91e2619b413982ed04463efc0b08fc30aae3f540508035093a3f2c95b964c82c309dcb2e40b79f9a02847eb80bd03ce19ac11980b703fa4e9c1568fd91fa2177c0b082ab1f8105861d5827305da088c7df82431f86155c0ea822c816f08cc1d580a1054e3f047c58fbd019602dc7e881611fb20f4c1e682e11faa3f3c3a080752ae60d1e7c88fc882c309cc17682231f7e3f1c12182ff1f864c642ab869702c102de7c58fbd01960eac05e80b70162004c01a93e507823e747ea8fcf031e01d49a887410fea3d02176c0cf1edd0b8604b83cd125a3f42153c233054219ac7eb958b0a663f6415383ef1fa10aae487930504b90a9e7eb82e11faa155cb524233814202f47eb946d05523f642fe8fd106de033c2ef98370756004c01a82331f8207dc7df8fc7060a0bfc7de8fc9031a243c9db8fc31ca21aac814423386de0eac1398fc7060a0bfc7de8fc9031a1a5c7e783cb1faa4aec3388769042b1e442d841e79f9a02f47eb8f1303ce40bc01a8f4304a23efc1118fc12d46085410b422d9efa3f542af953083cf02847e68fd71e26079c7e8822d28da0f347e793bf0e8e1ac40e4803b28d23efa116c3ab1f9a02840f38fd1019e0dbc346882d1e263f648648fc1045a3f3c1e58fd50aae250c7e1422d87563f3405081e71fa20dbc067882d0d1a3f648648fc11fae3c4c1be83d526fa0b820f3c0a1075602f405b80b11fae00d404b85fd27ca0f047ec82a91faa3f3c2fe822d1f82079c7df92cd1f86157c3e3422d862e08b41ac873f2676085c48786fa845b004c01a937683cf58d40e886f52676156435f9429048e3f0a0e4c36f1efd048e0e48fc88143079c7e08fd7014207f47ec85211f9a08b47eb80a103fa3f640f38fc10a423f3428e93411f9e0ee403a805b04e6004c01a80cf024609dc9e982a7079e090c7ea8fbf044600ec11993330baa0a769db8fbc8467063cb128fbc8247033c7eb80a103fa3f640f38fc10a423f3428e93411f9e3f0c091821187720dd418a943d068d07f62f996528143079c7e0851d1fae08442f985fd053a3f647e882730a423f34067803526a607f49a083cf1f9e3f5403a8f911f9219c40cd886f014108b6aaf8fd0842314742a98fd683fb016c05f802b06c9079e28e96a283c74c0c10c41c986063ef20e1c26926a10586b348fce82870ebc0c5814306da11140b0800d312d05860a1836d02c106f69cd8fd482c3062c22281aa82af0ebc1b3941a82a73f347e08265019e0eac00980351eea3f641e683d31f9e3f5403a831706de3cf49a8874126ee0d4a098cfd907a63f540e780cf0756078c7e18f3d18b904b604f8fd682474fe47e5409fa88a079a04bcfd70be23f1c04b92c91fa5025e7eb8123012e3f141e380fb025a3f0411282651f7a03340a6809f129601aa096c0a92c65048e1e38f5a823706340de40fd850e14ccb0340fb81be17c41e383f6813f0ddc1b88fcb1f9a14c426d4099863a58da04bcfd70be20f1cabe405d831e55d2013c0e112ed00867de8021004e3f142fa80a507560fd2010c05d006a008413e93e480bb004c0148019005601f47e78fd7076a3f342989628804f00d402c80271f8100867de8fc500ba3f040108141012e027cb5a89391f7d017601a8027a19e3f2433f83ab09bd008614382891f82433c7e44013805e03f47e680fb1f76004c1d583bb076a05847ea401381f63eeca518fb9013203940108027006a04b47ea801300ba046c7ec82ab07a602fc0918fd12a864fcc7de8fc50282490a091c12302623ef2091c15300ba046c7ec82ab025a3f540ab80130b4e3f0407e8fcd29463ee404c8021004e51241b78fc52856070c3a2874726261ac41af812300d5070e07e8fcd06de046c7ec812d1faa004c1e980fb1f7600bc3fb816183863f3a0a9c11b1fb2169c7e0812d1faa008401381311f7a5124a9e413180ba04b47ea8157002603f47e694a30fba3ee208dc12d1faa01740ab801301f63eec07e8fcd29463ee4010811b1f8a4fcc7e881310fba3ef2098c13100ba04b47ea802101f63eec08d8fc527e63f4400994a31f72169c7e08157013203f47e685212a723f240139569060603741b783cb306e0ab4abc82231f9e177c3a28fbf0f22090c9cf85ae826301740968fd50042) (ReplayFast.packedGroup 6 0x40a4355934e8017002c1138225013e3efc0ed8fc08017015c06094a11f723f240cb800b26a24d843cf86a70156025c7e5800f1f820af482b933706be016c28e805f03920162007d3eb29423ee47e4819700ae0304005879f0d4e025c7e580a9002600d499993b71f7a5ad40078fbe812f00f404e400b9f9252847dc805701520294009807300ea00040058fc31f9e025c7df81dd108a3f2c04f809d0d4e4c9c07e96b51f8103f615e820c813f015c0548225265e3f0204ec0570182004c01a80b700ca550c14e4097a9423ee47e4822709463f0415e8866801f015c055800e80b7015c0608fd12a8603847de94af1f89003e7c7853b1f990026004879f26a24ce435393610006003cb0c806704263f2c1b7851d00b3136c7e6400980ae03847e894a11f72030403980091f8604ac9c792ad1f961ab4b0c405780ae3f3404f8059079e3cf47ea405980ae3f3404e80591f82089404f94a11f72065c7e481911f7601e402d81991faa4a7c7ec80971fa2178413280cd10d2025c7e880571f9a027402c8fc1044a02dc7ca409f812e3f4404f80571f9a016c04e80591f82099411280cd002600d407e8fc302463f2c01e8375016e1b0c353807500164c9c7e7820d079254cc105412380ae3f3418e80571f9a0d7404b8fd1013e015c7e6809d00b23f0411280cd07a20f247ec8fcf0bc201d47a840fd812e3f4404f80571f9a027402c8fc104ca0894066807303aa3decac193510a3a1c1c35580b71f960c749a096271f9e60b47ec40b7807a0dd47bf4097812e015c7e6812d016e3f3c7ec80571f9a0f0c01a805b024603f4a998fc30abe01647e081d5013a0994112961d2699048e05b8fcf00ea015c7e683c3013e016c04e80591f82099411280cd006a04bc7bd81230e0904be02b8fcd025b14748964123813e027402c8fc104ca08940668013006a0a9c99b40fd9f920f0c01a819b031a3f547de944b28121c9426f40b780ae3d3a04fcf471fb2015c7e68f4b2ac5015e00980351e82015c9858fc9006a062c7de96591f8d015e0098035026a015c7e8809f0143025c7ec409f813e147404e80591f823ee402b8fd104ca0894066803511160ef4221812f1ef611347e18fd5078a4a6426f95330e49027e7dc809d00b23f041328225019a027c7ec8521077a110c41893a9266e1e7c00281272f31027e02b80971fa1015e1a6809d00b23f041328225019a00d47ba815306de0ebc7ec961f0a3a3f5c04f8fc300f60a0c05f80571f720284401879f26a21b0ca1586a726c200140358127041902860cb80b71f91027e02c8fc1013a089413283af019a0dbcb0f8fd70a3a3dd47ec834d02a6004c04f8fc90512028405b8fb928f201e47dd8195037902de00980351e2606440cc818b1f763f547de943f0bd619b40b7849f02d1028602c8fc103aa01cc1d7836f013a099411280cd002600d43cf935128561a9c9b0806b041a049c7a0409f80b23f040ea8073075e02741328225019a004c01a930b26a24d84153820c80b30274066805904c20a1c13f82851fb23f0c7e48073013e3f441d985e1016e3f341b780a11f7e076c3a780fd0a3a16c42d786710abe3f547e7952b13061c047e540fd813a033402c826104fe3f0c04f8fd1016e3f341b780a12d223efa05bc09f1fa2016413f8fc3050e3f6405e809d019a3f5c40b85391f964d041088fce814300ec11381d3278201a204fd46500b3016404e8035013e3f449a18fcf0246027c7e88059006a0df40508fd5078a203405f8fc3012e3f642af9299012e3f5c2fb858110f5028604f8fd1013a004c01a80971fb2028413480cd29721c2c13482970bbe0fba050c1991e81027e7eb809d013e3f34050851d0a663f6413485e1016e03f4091c2272d6a3efa07ec0cd0392001c3e887450e220a4a05bc5e1075e0dbc06686a70d621cf43b583188143027c7e6809d051600d4ac08fbf0076089c0e486af0e223e4c10c81312c0d027e29c809e813b3f147eb80b7013a3f0413c85390259027607e8fd11f8a02dc02d803502c202741d983ad1fb23f3c13e807d017d02760b08fc71f8a02dc02d8fd7006a02747ec827d03fa02fc17f9782813b3f1405081231f8609ac07e8fd1019e0274039935126c2583c0b080b700b6004c01a81e71f9e01f405f827b04170a9c7e441e782463f0c13580fd1fa2033c04e80730d8e1c1c349409d82c2048c7e181d51f8e3f1405b805b01423f5c01a809d263209ec17f80bf03fa0ab403e8fd90bbe3f3c2af8f7c82c3048c7e181d504d603f47e880cf1f8a02dc1d583cf07920f447ea8fcf1fb23cf403986c70e0e1afa091c1231f8e088c7df80fd1fa2033c7e280b700b600d49e981f502c24e3c1e783c907a2177c18282ff1f963f547e78fd91f7a3f241ba807504e60634948412381fa3f440678fc5016e016c050803503ce4f4c09183ab079e0f241e88fbf1faa3f3c7ec81d100ea58d41399313045a4ea20f3c0fd1fa2033c7e280b700b602847eb80351f8601cc135934d26c24c4c10581e7017e0eac1e786c71faa08b679d96151f71079e7e1807d10f2079c7e7420b9f8601cc067827d04f63f647e493192669079e29585310b0a3f642af887a824703f47e88fc5016e016c01a93d303ea4e3c1e485df1f963f3c01e8375069103f67e28fd72abe02de7eb80b72d4e02dc7e680a11fae))) (q (ReplayFast.packedGroup 6 0x3c96b7c8b069e3f03343814f1781865672789d73313413b4e93b956e9d17410409e90969d0b09c413691748df303e437c4e5398f2190c6924097897a0f7404b4e518c6a18c47454e2b9d123b4a6c2c3e507be3892382c0df0e091a4e31c8692872f06241cb4c8787765cba0a1c0d30285223631d888c98eb062c78b4c7380e64eca2dcc5870b7124b6016892c818f064c0634c03876a593a5c6c3992c2d202630b880896170ebc94a4a6d848a5e22508c3cf2a5d24ce061893293070a842cf4813806e46f234ec3cd0d3904fe09f88128983161c26049778b1660ca4a5c4b329cd0a9e0b582a69287161c914491b80de246a49cc0db218924d697f97da925b006cbce4925ad725f7247dc4d52eb923c618e8327087923be1e1938a914337246f284c31bb1222e0fb81f903ba56ca438c0d710e1048e253812290f7013c97a41138226045c028951890df0edc1cc84e7272e31d498d4869809a0c7c1a2482d833619c4ad84817a0aa20561b88f24901b21ac90148098c3a189414e410f8222043c95a46e5850a087222dc4f708b61b92401c33908da2c2a3fac4772ed21e5c3cc87a30fce5c94afa44438886097a3efd6e90ca91f7625d949c856f0adc93447d9b0365c6c0e147cd896a20223e4c4c32cc11a2e2c5948c894b189c30f96f3094a4af2281c4f70a061a2a3e3d37510091ec626994828dcb1b94962477fa256197488a44f19a9e530c1eb84f08ed342e432e90dc8e9f166411097048e93249498e84388e8b166493d473b80a21cbe0de83448e570b14332470989ee59c2382c3c700251c0623492d08dfb17f418746fb868241d2373c3392ea61b96b8d85128daf102c6af941e8dab1b5478385a31e151b562c985991e051b2e7848f110b223c3a349c4ff0b461492346c593190e57da309c7c90bc517bebe297dd1b7628942338e528af715ec5a145dd921e16ee10e828505b115ee60c857b0e261de438c87a7180216ec61f9703187516ee61d81f12d6225c43068c3d137e169c6228c39186a130c96945b3847e07aa2d3c2f30b8a4b922bdcc010562040c15d81f1187515a68858141214d155e14282188a770bcc1a8c3512de514de3e687b12ce11386021833d0e76020a251c4f50c0e56f42bf449d88c249fa24bc4611009110e0fb81f90b164e621f9d257288d0f5682891071fee428c8b2916b07361d221e4c5ef0cd90e5e0a3881486bf14cc472435186160c24a248682869b3f6c863434986920d345cf432986520d721a6d58706920ccc5c64349acf6561a047c0d7011d0d1e2c9981086571924342432381d21b2a18cc0bb014e5a9a176c181009205fa170c04f0096060a164d3e9304e0b62155c0492d890a9e078819d02d10a761948360852f592cb568e2a85273a2477842838a9a49e213fc27f044e088c884427fa2060894880413b8c76223430994cf100204ec4784279835e1c92119c589047a0972116c3e10bc5084e3d187152bf61452108d1b3044645ca106c2f33009082e2db868283fb16d41fc41e78b160a8430241e58b7651520e1c3390a2506f6017801f0225069e6528c8f07c231520b0c07d0796559a0a9c1c501ba0c22098d0b9027a419a097c4bd1d5904b674284c31d6504ae75b98171da1048e0d496c081fb61440a2814b205902965088a1708da2882050c2a10611027e1bf951f092d027627b88a0812f0dfcbd6934880cb161c191857c80bf361478f405b880a31ca02cc5892d1609642c795dc80af53aca42917d2f1d00d60d784de8047162411e858280430ec40cd879e80270a24ab5400f822e40ea005c0d1038500260d39844800f034ca3e40058ba6176c1e685828007001c7e094a11f72000c02b8005260a3efcb7296a4800b001400180571f8a038c13480a0800f3f1c00182711f9209947e282ff05890016001805701ba3f141318fc304d23f64132935d1f81000e02b8003000a3eccaa140058006002402b80e3000a3f3c0038f4e800b52847dc83b9076e0012004c003000e3f3402b80a9006a03849a98fd11fb20eb47d68fce800f52847dc8057075e0ef41dd8fd12a8600167ec80211fa9000e00480031f820014a508fb900ae0304054932f043a4c1c7df82271f8a3f5c07080dd0a723f447de8fcd00461f72002c00929423ee400281411f8e50647de4005800a003c353936529423ee40c88fbb0012000c7e08f59000e3f1416a8fc3243e074c9c340058012000c7e08f5900ae03049f59332800752847dc800302823ef40048fc70602553c1648fd68007000c02b80c100163f144a5800300ae0304032800f00020012007c05729423ee40c58fbd2a8606647ea80c12c3201ac7e5836f292e3f32002c00b1f8a000ca508fb900ae0304055879f26a24cccb5786a726c20014035820f069e603a005c00300123d64003d4a11f72015c06e8fbd031603847e880c101561e7c99986a7007a003c0354003801252847dc8057018202ac1128fc501c203747e88fbd0282062c7ac879f26a21a9c3a0961900263f2c0038003267208243e8800a8027015c06080ab2c32019c007cfcb06de002ea268fcc801352847dc8057018202ac7e4819700163f1407080dd1fa23ef40a0800f1f820af498b80091f7d003e0058fc51f924c147df803b00ae5a8ca508fb901ba3ef40a080e11fa2065c0608217121e3f5c0f28fc30a6e) (q (ReplayFast.packedGroup 6 0x1341a2454f8c46189c7a1414990060bcc2a78645041a4b94b5e814904161a8456b880305e6153c97296bd02920834322820b0d4250e454882f32f064b94b5e936b041a191410586a1022e15842ef862b0cde5a7c15094c32516068c96392c90182079c4bb865d2d2e04cc25c849f124a41bc83090392066064495946a185e65e0c67b81bf298632020a4c6a11b7a370c401854f05e62e1c0f889fd2d7a12ec972858f1b76368c1f0822d0f961f4c109879d1122052427746a18d422b7ca1c8add1e7e35e41588aa89af357b453b46a19006153c179978306825af425d820d124a120449191010b4e61840768c8309aa1a849488fc324fe4b741fe8d788d43379c6e68a0525ba33022a7c80305e61a846de8dc50a9e1c946df9709170d153e3508db71b8a27f42428e6924ea1fb43ce8dbb1b86200c6d183ef07c2224492f84bb0a9e5bca350c8030d42599c762c2cb2ee91a8640186a11d8a0bccbc182cb2b9a5dd495892be9d8b0bcc39285b9054203b42aa820b0afa4ff43108123257916e61799783061a3b142dc81bf088e4d3c34145b985e65e0c1868ec5037e4d3c46097e90d0e18741e285b930851a8673486a091830bccb9c96f28d43122492b86a1118246f46d448c18c1249cc4ac89fa8d43379c6e68a05092f590c3508496915312147da48039a5223046988803157a18ac9ba8d271a5a273469a88a918314dde0768a8ea5234a444fd48a98b6e08f44548894a6eb22ac2c387cc9af332dc6bc8cc49f87372c6328a03197e049c8654017802e3f0a3cdc0170f354dbe00b98589f7b005c7de4413802e104a29dc0170a7521ee00b887a9eb3005c7ac536b802e5912087c017021d1c1600b870486a3005c1a843f3802e0fca0b0c01702c10a0e00b828283cb005c0f25343802e4d0a422c0171089009e00b80268027005c0094f27802e3c9a641c01719054d9e00b9838a1c3005c8705363802e4dba441c01711054d7600b96ba922f005c48b535b802e61aa9a9c01730b54d3e00b94dca69b005ca245339802e5e1a99bc01730614ca600b945e99ef005c67b48ed802e23b298cc0172ef12a7e00b8a9ea62f005cb32530b802e57ca97ac0172ad14bce00b9532a5b3005caab52d1802e55b2966c017279d4b2600b94b6a58f005c9f1529f802e4a7a962c01727c94afe00b92d8a543005c95040bf802e02fa019c017006549be00b926ea52b16dc11e9294a56f16dc4b1823d0c4a1874a3882df02461a0295ac39925954abe3d79670a5331edc3d7529591521a02401cd291a5e23046938d371a625b0c4015291941227345005289867227ea93fcda51ba227346e45279a222258a3e3c4bd0f8d495e1f783411c1236cc3df92571bdd49ce6ea91bd1b4923066958d311cd2349c69c88c12ea549a6952854a88b70ce422d5267abae08b20e1c60d0385200e19c95050f2e1f2c44897f10459182619c88030c0e1824ac28512a4af0f8491a5243aed653b2919c1f124cd48a61be8942915351c445484c0a43f0dfca88457d802e161c2db85ff09ca51bca4c857d28ba187410551c3af9636ea4e6c33906fe2734bf89510882b00b420a51bdaed65c328d7cd871409464e3249698a1fb4904919848f21f92a9611e8aa50045192e3259484a2cb189ca42513582c60b7288dd2e50ae20b723dfcdc50f7e37da888c01724ad17162e283f8a2130ce46944f51824615f2454c50d11511b5636a8f5089cb161c272483f802e20fca7582390825440e2e29600a203154cb4e50cf83a602049bc94d49f1b0c0c7c64f7f889a3dfa864d40102691ff655387fca18f0c4c19e50a5a40a46242909216a12f2244116908f89765eda83dd16d044646ba83bd51701d9415e2599502a0ab6064830427f829a09fa820c223214940be8838223222140b6245838e9fd302340be4fdd88c21f1a049c09300cd1fbe3f790ba9fb710ccbc54fd98c8e198a281c4f72f75140628085029faf0704b83491d8b122474a7d4fd5881649ca29dc2f32f0614ea7e9c4d3089d3f4683b987b2495150631286210c4e151cbfb85409f9f248c47096bc962712dc21f45638ac6178a584c39b0109157e5898b0909962c820d5c55f23850036c4b800d03553f360c5819722353f2e03780751fd138e62738e389f933bdc75f8e6f2f5238f27e3c3ad07360fa49bd80829f8b01cc037807520013f0e937843c9f833b6c7808efd1df257bc7604fbf8b222fe224ec63509393ef63148413882610440194fbba42e17848e34fb988da2ed21a6cfdb069a3f741cf90d49f670ecc2f083ec9f5b5bfc05e957c916318fc4584f9d8c6653427ccc023079a258a7cac04b03f13e4e14592f29f23258c79d80229d373b6474d84c31dfd3e3e0cc88529f1708f49ff4f7f961652d4a4a488f80ee095c447479b80f61e6a7bec071278d38e61d680d300ba505a6d6cdad1c2a0cdc71c483586de20d27bdd4d71db93dd625f84bd1bad158e1cc85629edf0bcc16c43d5a26a0f5241dd21b107646327adc3b328e93d6634194490d093d4e039826326a11b56bbf8def08c62832365c6d50d952c3e19c8b0f03853d46bbf8a3b1baa11e474a4f4f8c4218942a14f4b837a226205ac459258e02d41bd4f4789ee57d27a1c3290a953d0631c84bf0ced3cfe237846b13213cf61f085e898c700646314f3b879a0e3a798c2250691) (ReplayFast.packedGroup 6 0x2c3a5bec40b08fa0c7c2574b759a860ce46a94287850e1a0a47bc60d0841209625a81631169070e0e188248bd30f8411684f3112217a447b8269031e4c825adc07b00ee09724fac4ff0b4659c24dec3352211263ea3092cd2bf202fa3bcd4d325b652fc13797b48e53164cae8468f89f2602a23ec40b3042113a234c33102062c4a023c0470d1e26f2023c04708fa11a461a868f8e521a3c4c74729808e11f455e868f808e566c31684b72d3e3eca023c0471962011c4fa868f008e2b32347c0471b12011c46a8b7d0c6e193c3f187790e3e1f943b787150f460ac4b5881f130c6183427d84fd2e620cc46c38103021204146ac868f2506415c39486271ae6532c6b382c30582114402d827103360ba2023c047195e2d6c27c81f110e927be4968d4892b3384c1f08e64808f011c7d94483826e40ea0e8d6a3043a2394c004047808e18dc32787e50f46120c56440478c6e193c3f287a3008e0742241c4f927e22dd4a608b7283a330946b795ae808f011c4f589f113de445c4d340478c9a1a2c24196510c6e193c3f287a312b256bcafb80470f6e534c27c858b0fc619b425a8d6103a125664ac8d649ac318dcb6493f11ac1074627c8637056259549f881d116f1445e0f8849c90ff21fc2f14fe987ca38ba0dac1b5261914fe09b952311c214fa7efc1491b8d23f609c952311ce23f26aac1392a46239c053819f1fd125664ac8d548e031c0409c88e7033e445a7d9c64d24ad20fe7ef883e8c1311b4304488f80f6223a06ac0d51f65394e31a8e528e9f18e43a74c5b8186316a9aec0d326b94f8e25a9500925b00bc4964df9829237e27e5c0711f954f860bb8431022d227e16a889e9eb709a47ad4917af06245a191c14b064541ce0689072800f063c00353dd8b12621a232c4652e1d4d760c794108def065c37b523faf064d722a7c61f0a9d474e91a91d30bc248fa9ecce6924294dbe19b983e885b173c9b744098c520c84216985e83a310240e852d985f60be496c4bcf82a2058cbd48bce8deb0bcc86b4505a5d63a0a203c5931119074638f812725d20b0c0e88271041e1bd43478505080e1a629ebc13911c2067c1854ed19d5a10147684f7b85e60caa7a7c6270c42586c7a74aad955a3dea9e9c04f02f94f3e1c884b0a797009425645418c3615029e0c63327813a3e08589e4825b04b425f8e8ea78f0ffcad54e779cee11b4772538788ea4e1a9e2cd0708da3392416c3bf10594f0631a863719d916e615085b8a73f4e7c12c53b781ae096a9d9c0b92e454ea620984a8a74f03b454e53a58ca61f943b787152e2a0aea7dccfb917b94e8605c80a705514e76054939ca73f1ef412d5117a0d2051c88b538f897a3b92382d87303ce1c140504017a876005a9c3ca4908da289a7bdcf7b1d614df605397c2a6f70a2c7ca53798cce18129bac31d1b1d4dae25b8623021e10e29a5c1412171150e2a28543079e619a7cac2591f2a096a963d34b08714ace31884bf25954a460d780bea4ff0df4a42527587a6320a2e8c5d10b9e02fa934c267004130de25f949d186d3eee7dd920ca387470c6d15257aefe15641659135890e48522e4ce690ab2122416592148b8f0fe42e385c92652575405f4f7f829234ea7a5c9232175372e45084bf0996372a250c12709411b5e2e385c9017d17ae93494b083673d2cbdf4149829206cc89a8f7f0c8a18b492b82f30ac24b94392821d24ea12cc96f86d7272a0f242f5913f14ed49d6322820d05e6082cb7988c1039a06a4a619744a4e71014a435257836644940a45077896e1a2c83b51bd880a48ca89ad135237a310a7a8c5b70b0e082c9fe86210c3a3d4416d51bda26a06cc0a4868b15cd44d60d98149226a449454851358366052489a814903663dfc17994c30d1606c456e87c715b144d696f868b15b54496345862d096e41da3e3c4610f8d41be2db85fe9eff2af40a481b30d1630620d9c1b315ca3dfc83781b315be2b7432282f32de64b942c78a7715224bec57197030f461f2c1168ad4a1af4674341506f836641bc5738f7f21ae2b84324911b859614ea880c7a10f6a604286bc4f70c664fc453b506f83662b7a806c66b04bd03d607a81129eff06cc55e4ec5833e04e22d3d2092022486490890bf1efe47f20d9c1490c5a12dc0d9866d201a41bc762820d22023f0c2d380ec9d8b05240d9900d20de3b12846c185009a546a837cc8105e612dc0e081bf20de05acb8092bd05ba18843cd8682a0df10e430f88c0a01b06cc1798149096e18b43368487041a4b94b5e8f3f2cb63f0c13e858d0552446c053816318213f0eb2d82f32f0636dc0c08f4382b64d6a79fc1c1037e07343cd91349b6f0bcc129824d2cb605b416e4d79838206fc180980530c202fa059c0b3220a05148464cf786063d62492d11d30ba4492401d0d921960e6486b47698ed2200c1cd83992015200e8fa839f20191da6807920b073a47da0d9c1b307de34bc69397cd183205246978d2b291a279c401951d08c6239c86c951d11ce1da2401cd2f13ce118c25b8803124a34b40a894f699035adcad0492583065dc40bf824d2e99200e25b81632b423f4c48e8898836719bc69888c51a6e34e44f38d2f1a4e11ec32a87ed0f3a1fac34f87e50f465f3411684f3112217a447b8269036606d498686c903e25c0c39896f511d11f4eb5b894a8d43)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56bc8a68c9b2a2e15425d8c4b7176130369b987e30e3e27246068c9305620824161812718dd327e64c81f12dea327a5d8c1f12dea2a7258dc4772ed12a56bcb8a952ab651e458d881103e211b45a34b1b8a3625c473b93730fca084c20d8c60952b2a54bcb864f0fca1fac34f8b1b16b203b45d8946396aa2d442cc94629763161c8fe8bb0a9bb0b2c18451fd82c65b4cb2b84bb0c365baa58dcb1b2d460d0432682cb23f92c6e32682cb0912471a54ad4dd28f229c454a970916355376bcb864f0fca1e8ca6e8a9b152a0ce4a77897115e54f6670893d8a3fb15548fe98950691535610e828506112ec63b7834929aa2ec2a76c02d02d10a26144830ca9cf01e403e84aca9bb193c3f294dd153553563d194d4a8f351e464454dd8f46535ea77851aa9ab2374a828c60a9a711c4b3a53a9a66e4ea27e3c0c91f8d213eae897fb0b1e213aa68ce331b5e391ca5c8e2882cf12cc0b38b7c963711b458d54cf8b322cdaa65d7952a31531626f983b07a6180aa5dcbb517ea2e945e883ff2f0952e61f292b2a96f0dfc5d654b585c6530aa57c2f31ea1471e8a48227238d52b66f883df1c6d529e9ee804d0465529626a80bea94706a405f54a1b06e180aa4cd76705fe0b62836d89520d9524e0439720a9173f440a454839d3a3b0477c93491c7d51f692885f1102d51e62368c5e83d718a40f5926e9b97372c0a45475814e5df2a38ca4506fe2882a35c3c7078a1a1a7f8c39f07323fc22f5c5070bd551a671f8ec106fe3be2a31cb4516aa08b45a64bb197624e045e6529597a22f14bb28bdca2034404ad744c1847a130494a4511a54e1442170c2e12f55172e2e685cb017d518648790aaa8bf5a8c18654138c86504a84bc7970f96425a4c7c58b131d517673383e11c2d51565d58bb3172e4d245d6529985ea6182685ca83150229ec3048a789a030dfc94c4ce1ab7608b266acd0b19c234043048cd4a8a713e427f8be288b72ecc5f28ba317da116c5e15299abbe4a64c04544fae5a5d64c0452af89f261d4957544991c204e40cf94c29ce35d547385413a8265f1aa05d40b19e218fc68b540b8c82190c7515107a20e050485151f181c20fc2836d1b920da42fc8c6948b23e13fa61998a189cff0f7c7f447bfa8161efa2abce7f1c9914162828032850f08642ab8286a1cb0ce487244c18c3a1302a23ce7108de3b6a0aec4d502b948969ee8049046527ee50f89fa839300ec0e445058826489220fc41f0a09511627b8524a22f569c2f249ff85b2624c17e434d93fe04f41a648099012445aa15c03700763fca88ed11d06ea44a2a11d563225a17faa0fc94b148d4a264fe9289140910462878410a837119c902450d826e03f2208d1110a1a01eca00438d82c612d4208838d095d38ae05e973c92ab255428a432f8c3e1874197456d815202ac2ed450d8ba644442bb856d015e1432096c12d1c5548961c6832ea44348941b79220a82f621412c540ba81639c419983371c7d502e19a83371c3149ae935941683cb62340f29400a707117c4ed52a9a7063b0a286c50d28024aa42ed4ee58a1a1612095c4d702553b26c1484aa825704ac9094e7f867239fa744d119028242fa096c12d1d9212f47524e2b825a3b92149ce89052638ac25e8eae942b28540318b9aa7e750744144c6598ca36ea9ecce65066638ba911c335066e311a708c335066e38420d5c1ab2bb1465e24493d8a32b46548cb51d1a7e60ddc1bc91d0a43b51ac1f7510fa08a088c88751d7a4460dd490e5037844a475a745ce8b028e050481b50719052502c92f4d41841226724ffc9ff1a8241c292fd25f06ee0de491c511fa23e0f741f28ba4a23f2f741ef8b9ca19b447c0a090cca83354fc86c525fa47a0dd492f54179c1236cc1f08deea80712dc1a049fb941627ec1f08a02a4bb43741ba90cc949b135c50f8a4724b9287e50f8a4d07be285a88bd2a5282d1c16382882ea01f04f485b427b84f60aa26fed00f0da9354e6fe8d52943f0f741f28a1ea01f5dfc88b4d7389ae500a403d189028a429a361c8071ae504a609486c30186403aa0bd5630b0946561bc8377232950468c1836f230d0016002857ea807228490954018afe160403e9110a663085c998830ca26744cc1118225227944ce8bd8227226545768b3836f22b94166b31822306ea455282ad059044a415282cd059027a42aa9fec341102d4fcea5391e08e0b56d438253eb86d6468a8dad14506de451a8cbd19706ea469a703ce07222906ae11291b50356472a982d305260e0c228e7c5350651467e8e78225232e0dac8cf53e9815202e40e25361819a0994148870f0d564d84a5253e5878655f26e5c35d102d22866e588a11eea37c2437c48f10dd4c86af095ae9bfb5a046fe525781c2500a904d21106ea47f2435ce9d1d82132c78046138b26184a406c80d10d659e288bd11708f2117c51d5117949e119c74a510987de205a097d21106de4822095c12f02554306a2595631129423e47089230d0935ce6b991f89ddf2d840938baa9bfb37f47054e9387ba393234dc5910d3504ae7498eef099604aa097d817025e04aa703c375222537ee13e85d69b13130c3a74d7386d648126b0c3372ffa5b526acd1470446461a3a6d2b127f5075e0eb908f0e99354e6fd8e069a93430485c85e1216102d619980b48a6f14dc1164cb189ee) (ReplayFast.packedGroup 6 0x5bd42ca856b155e2ad45598aab2e0619243d184f28ad718dcb9693f10fd613e434f8b1d165a15ac57a4595966648ac55b433b85e612741798b19164a2bc45588b272e5a513c3f5833b164515ae3248ce089e71f2c670449d847a4beca70449780b202944c1897705e608dca61966725921704a358d4e814b2a6c02c80a514e20bcc0f896f5151a2a84b968a9915262a743f5833b8c921a7c67041c38b1e08b2052ca9b00b229c41798f510e4a07c4b7a93a680b3016405281c30676125c00a8ba91c6e392c0f8849d1c450056892801511022f845fc8bfd036a11ec4dd41b587c21954b4787eb0fda1a7c3ce85e9045a224427985970b2a063c0da4015a24a07c400a84f92b5e21d494087a90f56115430586350ebe1c7415d81031626541c1988e511d5a56dc74b4015a24a07c4b7a8eeb1e1a25f41f092fd24a629a432a88752d1e041408487eb0c0e13ec27e828d0d3e4b2c00a822d0e6223a224bcbeb1c823b7477d896b224a3bfc1f08a5b08f61954b4787e50fd61fb4146828f0eb21a7c3ce822d0e5222442ca8ec306fe600ca6684f3031e010c379433b814a016419d8471892e07c42388e371c36392c2368c6c88e307c423884f910ea4a0431b93c488e33bac3048e7c8677016476e8e7308da19543f2876f14b6590c74f41c3814a01645458b2b03e22c8459b84f910ea11ec4d140a588e2285c02c80a508e22c0457d8b070c122c82052c05908e2285c5954059814a01649b987e50f4611c450b81c3067613b443f81f12b5e146c1098e330662040c929905729a113b69b987eb0d3e1f943db87a30c6213b427c95c329824fc42b18b9089db4dcc3f6879d0fd61d2c3f287590f4613b42b5837b07c21ca492992b31bbd1ca6ad0949d09765e5444884552a3115ae9b987e50f462f6c0f8851b066a37aa276d3730fda1e743f5874b0fca1d643d18ee706f6380a1f1cee71d4e5d94765433ba6e61f8c93b833b1c5e38f471d85932dda4d7c25d949d1c4d0cee9b987ed0f3a1fac34f833b07c65e9c3948de687c74dcc3f6879d1db23a6c58d8df486773bdc76b8a5507c211ec95988910fba3af20e1c0a508e2016450b93730fca1e8c1f1856b26e61fac34f87e50f4618c40e18aff09da4dcc3f287a303862bfc3f192770fd61a7c3188bb31456305c48f945d03e24fc423d8f3d098e08b4965851b042613ec27e8269051e132419d8105264913b627c97a72a990f8e50b93730fc649dc3f2876f0c624e1c1f18e3d143238ec70996ed2602361c25d97291c4d0f8e9c393730fda1e743f192770fd61a7c3f287b70ede18c450e8b0309da22dc2c997df2f4e5bb4a7285e304ce29240cd83db07c64c04b598c5089db4e1c76c8e9b25c213b458a8ebe96073bdc76b8a5509e62c0c58ac1b113df12d44f74a1d9cca39bcbd38e6c942f16249ef82332db601dc0448c0d26523e64312911102be53ea2b5c87f03e256bc1098a1d0216385a052c56b08e2260c11580590b160a849b987e324ee1f943d186310c9a47f489293df142e2c545a98b5908f602925a9ce292e062e6a58ad3730fc649dc3f287b70c62070c58a84f9297e4fc4a5b4b159cbe28ac23d8b58942f1e8c57f81c3142e4c047124aff9cce5c0c5d7456b80b211c42c582a126e61f8c93b91fd224a4f7c9c3856b16b2389c9b987e324ee2d645e68e5d0c622bfc03193011bb52c0e75e95a91cd92bfe5208a5525c2289a2b5c6311cca3ac49808a4880b3317c9b987e50f4611c42b58059160231345a993730fd61a7c57f93730fca1e8c0f897030a36084c4cf8b1d0662040c23d83e120ae4acc58a4b01847a4f74a5392250036007c82b8f910c4a5d24a7d456b98be4dcc3f5869f08e219345418af1164e312c2b54aff95025e9c5424059a6e61fac34f87e50f46342c0f895af2dea146c57f833915ee2bd402c8af295ff2c045818aff00b308f402c4c5f88e219344c18977059620bc05092b101ae4c2a5a9c87f03e256bc57a487fa6e61f8c93b87eb0d3e18c45d28ba310da22dcbef8b530b2621fa62bc51b066a2b8a626c631150e5b8c5994c4ba7be08f49ee82cb003a085c02c85513129070e3d181c298672f6c5d186091765305e7738e470c1239e2606c23d154a0b74c3883cd1e852d669af96dd25652d1e165830e952b163cc3845638b26158a2b5cb19164e5e9c592437b9e8e0dea238c471152a2d1c2b58b5926e61fb43ce87eb0e961f943ac87a30a3a2d345a2837b168515ae2388b470ad607c460b8c570c6e19443f29863066a31122b5c471168e4dcc3f28631181a31340f8821330c64fc408183310c1a2a4c82b92831896189c2b5437b88ee5da41ee8335298212fc26183a127aa0dea606c471168e30343268c33224a0b2c2ac83ef29fa4842619d3730fca1e8c548833529ad30369b987e50f46204428d833518712d1e64c8c4f26e61fb43ce8c8915362d1c58d8c3a968f12ec25f949d18f9125e5dc8be10c122ea2238cb4708e232646488c570c1231a2238c49726e611c43f244979912317c4e4849718dd2d1e5ac93730fca2d3c3d18b45168e070e19c81c297630ce419a8fde88e31e8c6068bb1186211c4af44c0d986607c4911851a97630ce40f8851a952b2a545d88b5926e629c43f5869f224a518a5d8cc9f152a5e5c316864d059630345d893730fca1e8c32681f12dea)) (q (ReplayFast.packedGroup 6 0x186c16f413b88ae130c1fe813a8a4f13dc2934af7a85a54aa57ac39f2526055a579c5312ac52bbe1d6839926350046367873d089a0eec008913a95a700f4033974f0196443220ac415254d0b86a1082e095972ab49544ab7956e3db4113822522f12b060d081a32d79253e0a5894f028a40aa55fcf1d207d2ade7b684452082426a13fc27f22651cbe09b97e7003600bc3974ab5a0ba04f48574ab38652205a557c0bd27852aae2fa9362954351d4c094a9d9a82263254dd171044646c254cc1491bf22ec46da4a938baa02e4534490392060b6a546d5c1071d29e65b38127177929a606e82ac94575aac21d4a278152519250ed25f102e196414e49a3a4de10ea472c6e511ca4b924bed03d027a424a4b5d44b2ac61a024acc3c70bb5247e25a8ec88fe31fc418746c587a61b12469d3f924112206a348fc090ff44b41b19563294121ee964825e82a7054c1854875837a58aa432d3b7273d2176a8492ed25d5214e22f88d2906b39fc1f08daa843313ac42e970483c7086420a81e2905b17e42a847dd83e226923e7c1bd11e1041e2d181072a4244023e4c7cf2add1f064b8859910e625b43d087a304e249dc3e597050bc6179426488528ef3432496b81348e6b57041ca473188e6219215bc335056e3d1a397c34508751ca61ef94348c170fbc1a0847f0c151bce1ee94f48d23393c19c8e808c171efc7348607246913666d6833909b117a625985e88c0f49ac7768e931c1117a62058ec8802750042c183cd0025173e11c97a289fb0cdc19a8d3c89db44148b3915522da139c708446982be0b7a0f4c2f3169607a4b7992750d050b961e783d10d0d04fe2e6887a814b30347c5405b814a3ea200ac0210c9a01642cb801505e653741218f6f29c20b7431081a902c6230200ac05903da008400a845500b604fc30386510fca084c2349862827f4a04318863705ca341a02dcf23002b01642e681ed0b2e04fc01086550fca1e8cad78213020621d428d84f5066213f425b9057087a189c7c880151c962d4c02d8e1c802b008427680148b9b00c4b6f456bab8a4ca227ec13f0c9a172227dc5cb30e111c693f8778840313f499c413f804204fc2dc8596827f008409f862d096e5a7c2cb413f8bbe19342cb82a10ad60164a6e81ed05c611c4318937324f65a843f287e3077e1e8c38a871f2b5e30cc66a82b12f425cc4b7a92810a360b041028201008a039c27d85af0f821b4c348813f123e490c482456b8042165c2c582a10c9a01642b585cd0aaa5bea2e6c58b0b6708f4ae2459783ee016227ec23f247d128e2c783f888f70b2c05042e5a50221d431b847b13c9070e2618890820f25c476987a08043070c23281ed0b2e2aac31b96f515e6194494087e509f613f4c318a9315ee2bbc2d9846503da18dc32887e50e2a0ac442682bb008a1f8c93b87eb0d3e16241fc85c5047a163c57d84a32bfa35fc2f184c709920b941f38021264a1cd4083833c8b2f070c23281ed0b9a18dcb7a8af30ad6165a2e6c1c3155516ce55586370b2f11940f6928109f22bd22b5c5b507f207da0e1c59708ca07b40e1804715a65bd456585c5151d070e2cb846503da16cc31b96f50ad6194494087eb09f21a7c59b8b2d163a192417987250d06070c599456b88ca07b42cb85b32dea18dc2b586508b6711940f68abb155e5bd45598a8d0c920bcc2e287250d062ad455b858f24ce56ba2cbc63108ca07b42cb937325021f9427c87a318ad165e23281ed2dea4dcc2b5c7e50f46146c19a856a8b2b0df4af1456b95222b840fe8fb288b70acc22d446580b22b2402c8abf00b22b0c55e8059151e0cd423294d3159a2c04560442186721082279c2e330e1136619a8dbe892f28645138333140912569b7928888fb0bcc8c9446188724b1c397843688b7143c2d9442d89662df220fc4b308f90bd611282f487c70f4c79f41b3879606ca1eac66b1f850cee13a882c8657034c9dd42f5875e20d20dac63b0f9103d625980f52a0d005e21e8055002d02961b58fa080b3016417980590c9a0bd4a6e829f083e5e0c0528649059610b2052c0590c9a02940da82f529ba0a6419d841f0656163c145855111ca175c8ce949f079a0f4c30a862f2e025384c3c81512a4608ac122824707c64a54a46866d02de05c4bf783d503e23f22195c4b508b60cac2e784d5192a320a22dc5d7233a0f341e9861f2ec5107e02c80a505ea1934a6e829908c21a1c25d86830c9218bc310833b036a0b6495e822b048e523432887e50f0a107ca5d845b28aa3e745e78ba0883f016432681b50d0619242a880a529ba5a8c19d868705ea0a6423097e12f0618845a592c505b2091495e95230c2a091c336816f02e20f54317948d0ca21f943c2876f02a212ec14581f11f924e1c85489592e96107c24a841d05723fc471344618d06187c34384b509aa134cc268c8286770bd450b80a485eb06d402c82f506760bcc32694dd2b1a5ddc6fd864905960d4219dc059014a0bd40da82f30c9a1734a6e82a903825afa17ac2f5036a016432682f329ba1a1c9d0977709b10bd602c82f300b202942238682836b0164052864d036a162c15095b52db6537417b82f5269e3c9cc3986490aa906d605280ed295e0162052c497014a016419d82f3093a2a045438a79107a2a140da846114f90cee24b8059014a0bcc24e833b03e2) (q (ReplayFast.packedGroup 6 0xdc2d683bd230e0304353876100d20fa406a97ed073e463c04c9180993700dc1de91870b5a3f1a64ac06f077a461c8c583b1000e16b41de918701821d841f4839b19234a948c24bf1a89a460a2d6c5ad01562fc4644d44d23012fc61de8375230d16b61de9410877f15e416885ad0a52588a1dec0e101b645dc7fc83bd231e0efc5f88f172fda17c41f74c7b95e64632636c37706e246048c68099230531a6a4b9182989b5014875475585aa43aa1dfc0df2216029c62643bd81b63fe401b80df221603041de83bf23161d54aed8bf100ce317e2b48147138e414a3aac3bf23160ef48c080e122ee036c7fc80ab014e0d7439692a50622122c8c283b9073a0e043aa86bd29550efe06f910b031e036c7fc83bf01c245dc13483bd2302581435580a718ae576c95294a92309315e8858c51926631362b48c41828e31025f8c6a90d6a036c62d8ff897af0b548ba43bd81c245dc13480db1ff200dc03780df22160304a3d9183077a2f5c8c483710ff21a9c5e6879e97af51ec8c183bd01c245dc13480db1ff201bc06f910b01822f5c36086b517e1312e2b48c41a63a414a5f8d4e917cb4ed48294bd781be442c5e6c18903162cbe8759523214d298637480cd286d25ce79b866c925f174c90d491d82c6247248fc65d0bde44ca45bc67122e1185e16581528b674144111905a827f364c09f8b2e88f70bcc15081e730e60f1c994982701b63e2a09fc47b05e6327409f858b12e615540f39873078e4ca42d9982688f7327423d813e8a4708dc12d413f827e2cba27dc589047a61c455292fb0a460f342b6928f273d04fe09f8f07193a13ec05480bd046e0a6416e81631c8a0fd47718ec707c2185c0b5816d14c2548c9ff8f0307260dfc86a813d20fd185e09f8c9d09f60a6418644fb827e3c1c64e8dff09f602ec0ad82db05ba1884771892f047a0f942eb8683193a04fc0ad82dd047a087c77182db0c4e345c78486cb235a489c15e90df035a53ac93184bf1d8d13ee09f8c9d09f6185c78188058b12537c11e86250009185e27d86171e1204fc7838ee32bde3b1c94281630c4e247a27dc617027e345c1588c9d12e6320c05584fb1e06435c310862f088e3dbc7638ea304561014b6b84f91de5185e09f8c9d06fa2a943258f031d8e0dfc722413f9de60bcc78482ef05c6327468b8973100a162411e80050c46189430b861d0a1e0b7c0a888b70b1e16045978a1702c6057c7718845027e3b1c94193711ce922de27a82f31e12345c31e82e30cea1fec3d196b117e1201678382f31e12345c31e82e31e0622dc3fd87a31009184e45b87ff0d3e5b44b2491170c2523de28c877511ed2016b818bf08fcf2a0c5eb8bbf18822f9c5eb8bbf18961e5c3cc87950f0a1f9c93b8407111a5f445f2858f17c61624a58837d24da2f3425a976f100a2fa2625cbe717ae2efc2618891173d310623189b2986b032c9914c3393ba295c52a978d14b530969fe8148982f4fcc92f4c0d8c8218e46924bf9a34e08948f04ad7a8722b5a55bcab722652f8626193bd11192f3e1e292909767049c5e7865d17b62ecc76288e72242051c83c4bdba7f20d84896802f026e50625e7cbcf27f20d84896802f026e49725e7cbb31d8a239c891814720f92ece869865d21a12ec66a986728a0718cc2819610975300746734b9180e6519a5c4c5a507052df624584d696a7391472697051c9d2d2e0e080be966f04449374ae59a8e325a56cc1f708ca2a8a505d13f14e127d624f84d691eb08e407640a5814a3ecc70448e3a6e61f943db8785097e0dfcb5095e329e60b8c306815118f60b72052ca0b1bda02940a48e0b198e0ac425085148b7f198c3238552814b310469b82e311ea2b942df82dd11c6380cbb781730149238e0a48e0b198e2b9417185bf05ba058c6f08df51b620ac431e84f906fe14543eac4050996521a2dfcdf50292382c6638d3715ca36c41718b9103e20ac431e822b121e08f470185bf1b865234505824704960c2428a853f1bda049c89f84630cba427a2dfc4f92d061e843da8699297e0ffc1be864b1bc116d60f680588a2b37342da81491bae373c27b85bf1ba22e240f885150f421eb44fa8cba8b7f34ac5c485bf002a37522dfc1f10b7e374c2c388e3285230d41f9c587047a0a844c18f8b1f2a5a5c2e6804b03c24b041f98f992c8116fe0a48dd70b6a373c4b68209197516d661a85bf0c5634ac56c85b51ba2141c2c48a172cae1a3e2e68f908b6b37340a48dd70b6a374c5c48ad91b4a07c43ea858f2642229c65d837d06fe0e6431e82b11b921a3c1fd94848b7f16d459b8dd28b6b37343ea85b50b7e2c546ea45bf9a5605246eb854d197618f46e68c3503ce0a8431587d50b6a37442c585bf0b1e238c9c594c305c65b443369329045653223eac7d507f230d22f5c5892d16243c2f547d597121f546e68b151baa1534695987318691f566e98dd119760ac46e6814909f207c4b818dd70f421e9c2c9863d15b249dc3ea867326420fec24684bb29d6372259bcdd50bbe3eca592d15d06f2456a591d1dd044a468a035c0cb00d51ef606b87bc964301d41da9350963b35bc612410f821e4a0a58ac015008d2c1e0f88b4295973b1c67d820917a52ab65658aad1d3d2c0e92f948924a1127617980a509392bfea7d862500452bee19a95d12bae146a22bc1632cae) (ReplayFast.packedGroup 6 0x29c0d884e7031e035485381432302055426687930de215a40dc41558136462c055844d17e1050e1cf95c72929001e00080a7000e035607c8134800f0ef48c3809b2316035c88584e701b245dc2d680c10156429c2b4969b0dda1ba437886ab00221dac5698007230603548c084db0a62463a08dc1df03f1026e2d6814926f901ae09e8be4800f16b4499806b1ff20364bfa400182aa46241468ff901ae442c1de918701b245dc053809b230600048c78269028604e48534001877a461c04d9183075e0a347fc81552312035c88580d922ee001c2d6811b0ff20004188832b22fd0c460a6818d20e6298208dc3bd230e0a347fc81552312035c885814d09d2001c06086ad0dde0cac08d917e860f1ac43b58aef19210a362d687f302aa4624403814b20a6029c98e41c998f6463a0aac1c9000e16b4055815522160524a9741559ff200dc18886b70dc20ef48c3947509160a341cd9185094e43ac0c48154851b030404141c98136001c2d680c101ae07241469181060e019c01c8be4860f001c04d918301ae072414691810d4e0c7c02680d7221603648bb83bd230e0ebc2d680ab014e028c052830722fe0cac8c788ed06ae21a48c243578e7a0df449b80650a3a612c7bf432b8cfe4df218fc73d000e026c06b81c9051a460488580d922ee0ef48c39183075e16b47b485df0bc2463c8c6830722fe50fc28e8529277e109ca869184860f0b8c839830711890a3606b910b01b245dc1de918723060ebc2d680c1015602a401e918d2262019c28e86a70d621aac399876b051a177c2f0918f287e175c8bf855b031a40a45c691750af24612146c3bd230e035c88580d922ee0ebc2d680c11ed222ec8c2812321d601c40c4907300163d4c8bf918f077e45d20e4cc5f2215026e00380ab1ed246348e7944a800f02ac7b480070136460c8c68af306c6153c955409b814e02a405583bd230e462c273910b25923fe401b80dd22ee16b404d918503920f841cf83912302463c18f8269118658f489c41c9814e02a405583bd230e139c88592c91ff200dc06e9177076216b406080850d6e1af43a086ab0ed6327c40983eb0bbe0a3459884c506ae14742a9409b877a461c273910b014e02a405592c91ff20ec42d6831707362c2435b86b30e821ccc3fb84bd0701001e8c5809b230607247fc832b2216001c64d9184800f001c1de9187076216b4060839107d21d8c35a8084872303748bb806f077a461c1d880c10156029c1cf83ed230245d418f82630722156c267933b0e0e1b04b0a81950a5f429ca8990ea899f0c7ca93963d225d0fb61cf9535063e4602195c0c1006e4064188c1b10b5a029c2674007877a461c1d885ad0182463c188917701ba442c0039185062e0e6c1f48e390eca1d8c19587511711001e8c7831122ee037488585ad077a461c053800707da4aec3b284cf8d5631421f6c31122ee0374885818f077a461c1d885ad018202ac2ce85a115ea4604195878d099e0d4e2459620865716b405387410d56321c4998c41214d001e885806f077a461c2d680a7000e1a9c62b431180de0ef48c383b10b5a030413480d50ec21e7c7be82c983322cba0e4c09b2306462c2d683bd230e036406b917722160b248c280750392463c13485e1065507268c2831701ae442c06c9177077a461c8c585ad0b1e0c440e4918086230ec401e8aef073258b43b287631c72089c39c875104c60cfc8808b8c8393461403a80d72216063c06c9177077a461c2d681c922ea098c34b832b0a3a177c0a4856c839301348c280d7221603648bb83bd230e0c449c89139039244ba188c31700ea0ef48c383b10b5a030405580a701523da435386b10e7a41cc3b593bf06a645fc1f6851d089a177c2b685d7214e19ec2bb90c88593035c885818f01b245dc1de9187076216b40608f6905920fb406a85df231a463c29791751ea615243a083108a5f54d4b43852f2b811526189886923010c462d683bd230e03648bb80d5231e0ec406083ed0bbe035c885818f0156029c1a987d1089a147485396870ada45d43378c730f1e133c245838f005e04d2164c0d722160ef48c383b10b5a03043b287610e82327406c9177077a461c0558f6904ce09a4131917f231e45d42bc8391062257043e8867b0a3a0b2204dd18b0b5615248c2832501363fe406c87548137462c04d85aa8eab312c8bb409b8a92461404d85ad018232248bb80dd22161d548298147288624ca644c325189709a4131918f2a6a45d23aac3bd230e0ec42d680c101561d54358876b19111d562d680a7198e24ca2a4c3bd230e0ec42d680a7192a1d943b186ab0ea21ad43aa917701b203747fc910b073615246258932998f4c742b44755877a461c133826322fe45d43aa8cc723011d569cb848f0ea9331e055944c993f5fb44094c958b5a0ef48c380c107d20e6c1cc8ff9230203648bb8269193d16ae1de9187231616b464a8ff901b2035c8bb8cc701aa16ac8c7918d230a02645779180998f442c1de9187076216b40608761193b32747be8cbb0ad132763b287610d56001c00080668b5716b41de918701aa463c2d5918c992b0ef48c3918b076216b406080ab00de325485381990f3e1d84644c3e9073e322264ac3bd230e462c1d880c1015602a40518c9522164fbc8bb8c9d1efa32eea9190ea993f463c04c918c993b)))) (q (q (ReplayFast.packedGroup 6 0x3dc8c0800b2312462c1b88c68832b03dc8c0800b231206540268371281e460a0cac0e522fe09d40c6800b231201ac8c280750086414c01c80cb03134c243fc40f781ca45fc13a818d00164624035918500ea0ddc065930903bd03960059189231601ac8c2804320a600040d780e5078a4bcc8ba81952302011420d831506ee032c0ef86a90d561cdc19e839d1ff201dc94f918f172206240c590eb214e03dc9cd419581ca002c8c4819506e208c6a3d9182832b032c02190530072462c072800b23121fe435486b5032a02047fc41958d4e4d940d78001078a4bcc8ba806b00ee4a7c5e795d904c208c2072c00b2312462c03591850086414c0038001230e03a42748ff900ee4a7c8c78039045e0de43fc90e323021a9c2f0804d26ca45dcab8947322ea44bc0e986be8017462c072800b2822462c091c0013025002e8c580013026001c0219053231600e406580670d4e1b74355812301ca460c0748ff9009a0654853818b001606a46264195a316048c0748ff9009a03948c180070086414c01c80cb00ce1a9c35581ad0016062465d400b80ee01ac8c283b500ea00043cf8261001602fc8bb83d3231e2e440c8d57122e9048e000981300d646140729183076a0c5c8c081230ec606441aa8075230e034c45d8195179a1b020cac5df0a3a09842ce918f07a605242ed41918e7e048e035918500020454c099186822b1d449cb848b0292135a072d44b000203948c38487000e191c330854d13f503961e783f080d704548c3831123020394035910b0086414c003974f0d4e1b740918c4c81cb01ac8858115230e034c003918b031e139c0dc8007062206548c0406b8592461c183806b075e0354003831123025d3c35386cf0d56033c000913b2316048c0b090eb04c201c40c8935081ab010c82980e501ce0352189d13b089a1b643a39456862321a47fc811501d104362f8918e81d3010c82980e902190c1e9529182821b0c1c8c380c90086414c01f800706224614aa086b70d9a043420b83408623001c95294110fe50c1e8c3800728ee4602074c0e701d22cba164c3c127150aa60009431302661da14ac39b068601347fc428d800e06b40d190a72d36442a117d74f275a2bba0efc03d0ff1065637686ab2e9d064e8c7826922ed023636e9536801700040058267231e4a7c8bf4043808612048c485ef0087001c0219187011a46241bc8a030326460c0ca831d0086461c046918909c651048c541958086461c04691890326460c8c09519032a001c183974e832702348c48043230e0db40c98514832b13a4271910b23160f3c0e64193888211148c589c7214d02360219187000e064c04689fa8327010c8c3843323020dd420b8007007a5d3c3548737218e0cf48c18315192102362199181000e00041cf8ff9268a0124046882f06ea279a021c0010086460408a943107e2604c1e3918b1296064caed88a1112a121a0c9d18b230646241b484410a29061ebb98a2e822b0004c1e4043886a061a003c043230e0fbc08a8ff9006e030c0219187000e442c2ef918d01f617f48c7917704d2020414a86ba830f3da40aac3ef285e4632021c043022b001c8858115268a414a08ac007221604f40354043800e442c0219189100e052cc3790528087001c885804300d73b148534043808601ac8c0409b81de3f6a021c3751ff2001c885804301363e34bc1409b800e442c04d839f019201bc7b48f8d22fe0454a4a86bd0d6a1dac1f585df152605549e68187033e1b0485388071d0a04f4123905327c219b20aac00722165254359917f01363da40df935b02aa3a1413a8247231e19b4a6d934d079a05bc829918b230a08bc8754155a2fe0324037879f032e064c2974115800e442c7c6917f01360e7c064806f0002525435986bd0ed60fac2ef82a904c21e7c0cb8193165d010e7fc81150e723fe40218115873e1adc0424043a2ee0e7c021806f000e442c3a086ab1026327c89c822702aa414c0278195022a460cc3790a703be3d6c579918e83bf049428a4115a0a6001c8858313075e0d548638b0b067e18fc20b84f7022a61bc4a2816b214e1ebc87581911eb651120cad053005e039407780f1214e43ac0c88f5b231e58dc8c18313075e0d54585833f0c7e14044aa944482ab001c885813d214e5a5c09940d58266429a04dc3b30762463c9a6918a81070e7c27040078362051c82988e70ad1000600080071ff1000604d918b0002442c1de918709ce0ec42d680c101060fa43b386ef26b9020e1de9187073e460406a83bd230e02ac1cd80828003000435b80a7015202ac9648ff901aa0ef48c3949516124604041d621230900060419053014e02a405592c91ff200042d686ab126604f40ef90a68107035404d918b00020a9c875819502aa046c0414129a2fe0b448ba4083814e02a405592c91ff201bc01b80dd22ee0ef48c3809b23160ec42d680c12272204c09486a904d2098c35a918f22ea2c2404183ed2309055606e80a7015202ac9648ff90b5a0ef48c3804f00a244e48c0881301d74e24a4a40d589160ef48c3809b2316000406080071ff201bc06a910b01ba45dc01b815503be429c16480eb21d60a34040917f24d21aca164c0370dc61ae4040428d85a600020efc0f90265055604d918b032a0b2206ac0071ff20ef48c3809b23160ec400085ad0182) (ReplayFast.packedGroup 6 0x595c325816327c615cc16e433b8536148a195d60d269100465f780111f7d0c8e833865d21050c7e161871f0f410c5e104831380020c46b5194d4860f166474642ef9f560dac7d142cf9e260084b0442c98b262f82154c1f117a50a562e5927883a75694be340e98c62193c3f19277098e1f943db87a32b5e03a41a396ed1caa0f9c0e984c918b9070e5248a331432295c0e18a5a851b19543f287a30b6a56ba13dc3cf2a8909be94d83012d7909a617992e484634bbcc0d422f83e25ffa10ac90f260e09620fdcec511c20c320efd329008d0726a388a6683733fdc1118ffc836f45048a541a585e20c320cad76d0f661a4a0c9d091167d0646bb08c98831f1f744e4418995ca45320c3c58b02c612d4b4f84470c3604043d896d3250a4b644a394930c0505560b18593068e4b6c115837d0253459416f41238b26184a08ac46309864d52086c6d707f103ee11b82ef05b903de2c7910081d3164c0fd40e58412000206ad2ed1121034e33285f9285100460088bee819f022412d4099844a472a04acbaf144a018c6dd4093896a2472046cb1d03ee1564167914c80d744fc48f913880cf0874324961a80cb0c3c13d830a80bb18cc6064045a3564994290924a802316642c98bec800f05245074001800e461c04a8000800f01ac8c280112302001c1ba974f045e1a9c3548733022a05249cb8f7523150046000831d00220d746c793f90016442c06a8ec500020f3c8c5947b230e033c8c783ab0a3a010c829803900d6461403a8007214e066402e804522ee1784134833b266645fc89c82d500a651fa02ec199019e463c035918500ea010c829800722ea57645c8826f0d56585436097810f221d4447485af09960f7c1c2404580020f3c8c590a70332033c8c7806b230a01d402286a70d561b7499a917f05aa563c875404580020f3c8c590a70332033c28e804320a600e4005910b00d6461403a80072f0201148bf82750676177c1ef8a6d2cda3fe2022c0bd060629a4b018e2a80230174008918700d64614000918d0132001c0338045079e0c741cd82951ff2252c0268065030d019e0089187000e145402e83df147101760038a12808b51340004011a8f60006005910b1d8a429c8c1806b230a010c829800700720044000805d0fed0006008804320a600e400090a701ce01ac8c29183062e0ed4005910b00ea001ca08918d01f6463c091918b033244eca1986d10db2073c3a8874707060d642ad95d90b4a4cf406680c322ee3fe4122976680230004853806b230a460c1da800b221611348c581a3002250441a79409253a60ec8c685df091619bc07d80e51806463c10a87528023002c88581a30086414c01c806b230a460c18b83b5000e048c8c380cf00ce1a9c358873d0e661dac49b8c0307060fac2c8848b2fd6463a000c04320a6429c073806b230a460c1da8007000200448c380452302576c1899813231501763a18747255a1ac40499834808b429c0089187230601147fc80c30086414c073806b230a0ed403a800700020fbcc0982a92316066499e80e5231901168538011230e002c8858f69127205e40aa401180d64614005910b07360e647fc9181009a21c487580cf07ae010c8298007282200e4033808d0d4d002e0058011230e139c069806b230a0edc0c78075000e4c8c022918101d203dc9ba918f04d201748bb40f7802250443558011230e034c0219053000e5e02074c0110016461c27380d3031e001c8ec405d802203a47fc8045230201341378190808b0044005918709ce01ac8c28007045d004602e80952306576c008804320a601748c080450016063c0359185000e032c59086ab00cd02560009430802301747b480112bb646341e183630a6214d48c7832904ea09bc094401180ba46040058001002250c48c14011800e010c8298045012a019c353826100d646141db91310022147485380f722ee04342fa814912b104368c7859d231a039405240f78002099c131826922fe45d48c7807b280d03962fe85f103250176005818f0086414c003805d214e0394c3686d30dda03dc04a81b681ef002c02e90a701ca010c82980e700d646141db818f00ea001c065933c81cb1134118405d9ed20394875918d00ba122cb8b83ef280650ba02ec05d231a039487580cb00d6461400583b7031e01d4003947b230604341a780f7186a1b1c261879107de177c2f885b1231d043607290eb01ee01ac8c28317231a032c00583b7031e01d459086c10d921d043a8879306b20e1c26885a3021a0fba07bc1a500f2000413080bf078e463c13a826f17ae45fa072c0cb0086414c03591850016063c003848f0fc21b7437481b680bb0394875807901ee0694035918500160edc0c7804320a6001c00080390196019c35386ad0e7a1ccc02e86ef04c206e405f83c70786463c8c183170fee24dc25e85a5070d03de005804320a6001c85380390196019c353801104610396005806b230a010c829848f072d002e035918500160ed48c183b90391002e005918901ee463c63680f7231e03948bf818d001646248c5806b230a01d40219053000200e406587f903121aa435682671d0a1ad437791770f36065414681a91ff213a48758245230e0c8ca069180832b010ca74905281ef03948bf818d00164624035918500ea010c8298275032a3fe401f80c50312)) (q (ReplayFast.packedGroup 6 0x14365f982e117da048c5f145018d164ac441743eb8a5e14047ec83eb1c2a042c50d43eb8a5e14047ec850d253617bc1a083eb021639ac26c91f887d728a45318a4b07d6281a297c5010cc6040c30f8fd9023a10ecb49813701fa267228dc40508e9143628086630206187c7ec850d1cae0474586450d9fb214040858a348a0314047ec852f0a36152428086630206187c7ec850c8a930c5c5d5450d88760c4400082092d261434134451b9fb20c442a4851b0a5e14040818fd9253600041048a7b2a0e244c26b979f2426118c4c4451b8a5e140433181030c3e3f6408e809509860c440008209135a3bbc231851a8a9314bc28086630206187c94d8549023a14d45dc45498a023f6494d8317151514d610483139fb20c4a297c5011fb2042c18b82688a4716fc332451b9e96484a280c1030cc6187c7ec850108765a4c250813701fa277c4ec89dd000e0adc4ea45018a02337465c8fd919be336c66682b701291406085834113b214047ec851b1986334c1f584a08a37146c1c18cb709ee1f6465f451b8a3633441f58cfc8a37116419b91f88a034a6c55d929b0cc6040c30f811d1d1e33921b4c72305420da489944ebad220d842a982a1233d13a623181b489c71f3c1ae44e1a5a23d6226dc4bd162d1346205905710d212ba248ca9703a61244a0944cf8a62510444a44cda27e13267458268898f082466744c5831643ea253d1390cba44fa250cb67197e018c4ed447b85e61bd4b2d868301520f8c0e2447588c6591a238c66b1b1904a60b18128885b405c1bb9022851b10b44cd40e981d2156c58a40e98ab603a4076898b01d303a42c5855b1432266c4f888e3224a2904b2b84b5125a058cb6986192ff203ec7eb8161290903a69b987eb0d3e11c4bd38a1908e24dcc3f5869f0fc649dc2c996ed0bc6138c14680e888e318c452b84f927e209a2074c0e913e1111619a872888831eb4293433d87e6543a003c007141a0e0c00a89e6800f274c00389bf0c7a279c158862b067a28242c48991142e5234b2b838303da17344fe849514023e4428d83ff09ea4c5219ec441088a0294134862b02920e0c50784f92e0607c42c987a10f564c8493b871d13a60ac431e97312f8219d434c8103091a0b8c4c8833d1401111622084450b1e26fc0a48a0f0b46281c2a6987313cd11164f38a030292283c4df82a10b160e0c220826913a64abc503854d0e46079c22a83d717c21452220ca0d02920e0c50784f92d8e10b60f88268873b058c1ce441b821629ea208c05f080744e41344401a1b204f419142699366269c4c489a5073209a400a89b884d326c44d58401136a09a4892858b0b7222ac4d689bb2e7626ba134c269136510064d9862b1356203c2c4976f142e595ca4683f30b9a26bc4d682e11f225cec23595eb0c3a425c4dd426985c213e4452858f04d24cfa1cec42d2a310b865438b7f08020b8443e82f308060e74b95820116aa013c50b439d873a100c31584b72a1e2d52201c39d08020bcc972887d041a1914b7982e101da07a4159908b080652341ea8db7038206fc7ac879b04ad100e1708401073a21f4076864503d22f9c3138bf52de62e945da972b139a5efca428bd0873b0e745fd440197fa10045fd8be705c2040c9b987e5042616d45bf440196de10045da841117a2102c201441196aa18ac2008bb5096e543c5fa89b7174a2f741bf81d31789100e5fe8be716aa18ac5bf8401176a12dca878bf509f218f4ad094eb02c622d41be83cb2ea212ecbdf80fb0bb257c4018932f2e8e2fba200cbfd05c2040c5bf8b550c7a0ac45f38ba517ba0ce44db846f08461dcc3bb87750f761c74b9881ed03e6285c5fa84f90fb60e5c1fd8401080611c45e842e196fe2a1c20884b70c5a0e745fd82e10c8a0bccb798683067a0f8c460815b02fd0b865e28b6f08222a1c4db812717ba12dc47e82b10c5a2ff426184a105c60cf45e884d7152e40d415c815105c242821cec39d16fd10465b78bb508222fec7dc8bc50c6e194c3f2876f014a5ef45d24411976a2f140528bdd08222ff41f58ba488232f145da8bdd014a11ac3228b6f136e423c240987c87db18642a743eb86661bca1f4c63526ad03e607c813687cf037cc0943bf8b0e41ba1ded3c128150ede0ff905883cb161c0f243b3a9ce4ea21d8c475288d0ebe2838410873f08949b0439d802a2f9a1cdcbdb24090e664d48b5d0a2a29dc1c28b8b08c605245ca979b170e12dc89280a5170a0f841648b432ede2e3a1cbc3ff2b7e611a1c3d5e72b510b861708182870b2dcc1c1801517250e0e61d8d31070637dc56f838711d6162ca1483f31be618ac455948d0732376c6de8de70f0e0ffc1c28771235d0e0e1c38d310b1623ac6fc83971be64dcc3f2878515be52346de83990c360e0c3f192771bf24bfca6382e3250a376a1ccc3870b1652346de96570706376c9e38daa872f0a842c5823d072e0acc7ca439783fa1934a6f855508f50e460b98f8a870f33041c383839bce0e0c6fc43879bce029441a8387140a118c28a43879bf218f4052966109d60b8c3ca8c3b24ee5f043398a951be50e162378a048707130c28a4381ae1634121acc20906b10db627f95ac86d35a4410f898286b30284372800086af10bc1a0435585c653721a3c69f0eba1e9cafa833509ea213a1a1c13d21b90cfe40d892e867b) (q (ReplayFast.packedGroup 6 0x64c8224125820e0454170872316d60adc1cc411585c6041c1f081b505e62dc2066c04304d2041c3158301060a3b140e0839708f2049c0928a79019a04540bc816d2852093416e4115820e010c134862b06020c14762847914f2049cbc181bf0362097c4bb858905c22db408a8b710c8a35e423d826e819b2d7c433862b0a1a14941309015027a03341338003261a05dc1d583d931120fd48114525b03241848e6816b2746422c879917b03ba4c3c8db4261a68e098413282672d6a464223cd0c32166099c23c909f0a1a145e9a38fe08a1b09549e4447984ce09a40208fe102ea4f241268f1f15690e5e762826903ee0e5c84f90c32166099c0208fe102f205d4ac4843f08e70d248654397824e2cfa083c107177e041c5cc826908f22eac0858397178613e4587847307310e5e0838b9908f22eac19c826902162d8c158862b0a1a2f1439185871782190427b83971776595c53e450d820e2e6423c8bab067209a42ef850d1782191c32f8399068211cc1ef83ef2b2914360858cb108de2ef223cc10707321434a468bbf020e11e45e18589169111e6083851705c22e6419a83df04d257dc34687a3179219145de8479212d145e28684b7020e62245a4450d820e29f2224cb0115090fae1998730876f243cb0942c1957e0c14160439b828a4264112909a862f222c12f42bf800607dca779043209e4134824904b06e62a72117c1f70542154a083c107057e265a083c107045e1c8c189c2bf14690aee0f8833905761c6438d87a711ed0b064a79132851f0fbc0038a1f031e454c1bb9166845f1454117865f0c8e0a3a117c553045e270c15fc0630a2908be28a862b057e595ca4685ef00c6284c5198a2f045e288a15fc0430a2a16240318a391426208c51989fb146e07c44538445147a0a2c6bc965a820f147408385150aa60a3e1f7827590524fe492f42298c3e57fa0f1c6e528bd003610482b10c8213dc0f896b10f421eac38f87ad0dfe1c7415f82c30a4a149c1149731032e09d42cd828f027a0032095d6372912353a083c51d0256041c095801f0a3a00c410d802b0a2a558c9fc912d110641c46a791950bde07dc1db41078a2a18ac0838031043612dc2f78341025b494440b85fd0b9a44ca095c12b096a04b20dbc209180d04b6021851d0a2a0d8409584b70bde18aca019251102e19642fe8a2703c6467a095c62b020f545cc4480ec81fb087ca0a85ba81a7049c1a7846717b64344473907880af0ddc1bc92368087010c069850d01fa0fac33186210c3e4a6c1708107062608246918cef20d204ac08b8d030986484c02b92a28257546409541078086143407e8fd905c20c5c67789e108c6340a021c0d30cc6187c7ec8665253606dc08385ef08765464b1787e9037a135c1b083112272010c2fe96a91141041e08381b701a60fac7ec929b03e204b46b990692292546410ad6972a7506de0698fd9073209a4096846708f22ef2096c6c3225a5592083c0fd1fb20e0c0838b69177e09a41a78467024e0e6a083c38301fa3f6494d810719d634444ee8cfd069e130c23392052896484a083c53501f9034e08380d307063f649fc929b01fa198c30e8621036e028441795b931120684a0181c527ce04b4c0a8d4e836f31bc0fb834f2836063c8a2410781a61434686850d01fa3f6418b82e081a7143406981b71826143406981b7117a4a6c69180fd0cc618743108fd905c207c409681071a3506de06986630c5e4a6c16080a10542162c10a81b715ee44e20dbcb6316e206dc5b342c19fb24a6c06980fd09ee0cc40fb81930a2e1e8493b8311058244e41848b6316e20b8c9b68b66858319940698fd927f207dc0c985fd164a3002069c3eb06620ac407e84f70a1a198c31786210c3e4a6cc0588dd0f421eac93b871f0e3a5cc40f681f101a60b8c16084490a5e5d84af29403311114be59d80571da1112608f82e301fa198c317861d0c423f6494d86750cee168c224852f111e2d240968bc28a5f0c0c02f826881a7143417083090142034ca018a7084870c2412182d88a1b19947ec943c8a031f9c5f5421386c20d8c01892b881fb03f4331862f1fb22f6494d8bf316a22f040db82e1098621e45b5861d0c4204b45f694530a1a548498841b7898620bc050839903620b8c42940fd8cc618bc30e86211fb24a6c07e88b919da34646848cff181e130c0f8812d1a2656bcc0f87a11a2a49dc44b80a081fb0fac331861d0c423f6494d852f03e25cc438c87a72b5e03f44ab8c8b1dbe04b6bb783f31f32258ca1294de81fb14bc0f883eb2e621c643d395af04261fec7ec929b0a9204b42318a630a5e07c41f582130ff65cc438d87750e321e9cad7812d12de03f47ec866326da2234171854f03ee318428081b68a9f199431580a1252d04b633186211fb24a6c7528c711d425dbc2a792f1025a12d4586454f85c6537a2a4d1492d2e0fac834804f01fa198c30f96308a5f03f41f586631fb24a6c76a8e991dea130c2979213254654644ba8e6a8a5f3a64291ced508c6294a280d519254503f67ec80fd191607dc6498c71187a2d440f8845f229103f628098650a020fac7ec929b258604dc07e8a2914c6292c4ba8a348a03198c30e85010a465dbc25996210045148e2808fd92536148c2c5882f01420a849c598548087010c111914a8a0319947ec85010aa5) (ReplayFast.packedGroup 6 0x3d67fd82252011034e8cc822523a9032e064814301060c54893408f811e2bdc04780cb0fd228aa065c0430cb2023c0658875031a03d431587e908761cbc3138abf25621ef49c580d3071e0d3456a40cb90ea023c0c680070fd228ac06588952c6e51f488440d3a5624e2c55940cb8086001c0c680f5148e023c31587e90876189c0658057143a1c8c52640cb831a03d4020810707de1c8c0ec408f831a01040da80d3011e03d452380cb03e2266a065d16d22ae0ddc003408f81a606d4021818d01ea010408380cb087e10ec33597e705822afc487820f060a4fa49588865043a53bc047872327f604548b4915f22da3fd41b991568197032c08388e70082063407a81b5016609840f88aad20f6118c58c426d955a0e0c233907a84c32ea499840cb975206f447380ca83b3266c4cc899d237a263208ac55f0986136a069c1d9022a07cc0da818d01ea4fe439d872f0082041c02182c101a6291c00380c708be292c1a7820923410766021811503e606d40c680f500821c8c1f781d90e760b0452389fb22d2088c8d441f3a85a085a08ac1fb03e6243c10780fd0e460fbc39d942d265e02a49f490c5157e095c0c78114841f084c32385390cbd07ce0fd81b5031a03d402081072266083c0f98ab704fe51ec523800706f245a2107cec52562513455b41f3808244cc08381bb03e209fc52441d991ce1cba0ddc45f08c6001a0dad757031b18ac0c684b32546135c9d9865f037606d4472853900ce05242158aa1102d06ee0c684b32546197c021947509ae06ec17f8c1125ca06a42f981f505b906ee945965a836b063425994752516135c0da965a82ef05dc84f41b58086063433584b305fe5e0c0dd8031003e06f40da89a28377063425992a30cbe010c26b82ff18220c64c0281bb086a372a0ddc18d09664a8c32f84d700860bfc6088319300a19ac6e581b5a546197c021810728ea135c17f92e528da163c49184bb00824314160825d1332264c115832b25f6267a0c6c18d08c2189c20592bd09ad064e4729299265d063647992c72e6a10e20b3c341022e001c0b3899508b241d49b78fe882cf58240f88d61132902d64ea80b513ad04960f88a5b09962902090d32905b5047e0f8818f2a1e30ca08acb251521044e827916f1e490426bf380f90c51041682a800681ab243cb51825881a7010483d80d1948e018c45040cd831e018c2bd40cb8082041c021830527d24ac4997835d156d031e06384672705031e0038463197d020632182b12e621c6438987a70e3e1a6404085232b5e3b7c2318a5c81030ac43218209116213fc161812714a900f68aa804311ce427c020803d12be4414180830502ea05ac8a79133227a3fcc874890f018e44da020c10704d202040208269020e29cc09380cd11ce2ea406587c529de427a065c0411502041c1348a73019a0ac406580d114fe124454187e909f21122068c041019618ac25981132a32543c0b340cd8086010453982b1020e09a4065950714fe033408481051502049c321883d2f8e12440e9878106361a8c97482c304e2076434a9313041e147428f8bb307310336a838a7f04d229cc09390331246421c25e8a808197041c02080cb14f609a420d81172d661db438f8a73024e0ac4974903305c6064a065c2690082041c22e8a7a808309a408380410103119c1cc40418a7e020402082b1173e041c3218115019a18ac84a8b4501a20b8406584b72a1e2e8c27c80d306622e8c27c980b080a0e745cd40d3856209a40839519173612445ce40cb85622e7c436864304d22e5c1fe810b11be40cc390877b0f965cac97482c308a2114cc2f80cb031a09c41dd90cb261a4d4419b8f790bc90346020872317420204134810701aa2e5c08580d30731010602080d106820356315907681a3010408a80c50c56432c1a484b72c5e5464a8b861f0c4e1cd432f942f1005031609b944902410106066826900825f9ca9188e7026e04e449181fb023a00bcb6780bb25860e3cabe8925028e40e48439075210221bc8414041822a03340219095018a0bfc85980d10082049484f80d5023e093438190ae824b010c08a82ff21664c1c855811f04ca095428b40d59fc242cc0f693b128c2095a020c1150086031417f90b305c207dc06a909f024a036c7f080412762098c855890f215d049608a82e101aa0f5c0fb909f018a0b8c06693af04d2041c9ce83f510222f3c1e384e9112a0642062c115019a0c3417080c524ae03560fb909f21b20f8440840c5822a09a4066830d01aa427c06290952186032c08f8253048e3f8486790ae823f03341348abf022a5234b95985f08e50356b4b8251157e5234a9d40c5807600dc84f824f1fc1020608a80cd04d2041c5b48b5f024a14fc062830d2986020417081f301aa427c1289428818b2d7c08f8b688103045406681070a7e42540928b5f10ce09a4315830d2986430c170818d01aa543ca148b6d04a6091c7f090af018a020413686b30d721c9c3cf86ef05d60f6c0dd863b0986554a06ac4b5096e2d945b08b67097a0354ad44193aa4603e416d412583ee064c84f81370243006c6aa411f824a2d9a08ac1212d2e07dc0838269024e2d7c08f80cd157e54eca46868b04a20b84186811509410486066810704d2049c5b48b5f14f20494090817729860b841f0937f07de44a20bbc127023e))))) (q (q (q (ReplayFast.packedGroup 6 0x41eada80ae820b008458a80d30c5a12dca8780151846041400a80d317fe005431b81070fea3062083c4bb00422c5400a8107021230dc62241098ca21f943f587ed0f461d643a5879d06f630ba083c149066a24a48818c26820b005460d802101a612dc316950f162903d6311840b081a3e42069cb15002a193497180d301ea34f460e8cab1a5226f42c4863707ba24a43298d570fca1fac3ac8347074248a46ad40f5802a182469384fd0fbd034e00a864d25c62dd43ef809481a33cd479785e11e71033682f813d216102be03d807d015e02c4a2d405f80be5aa400340cba06225f2041c0190105032677082091a05031e9cc825e818b2b440108ac8816700c405940838052020a059c5890a1e02ca05ac58903f20784059c23b00ad024601993192ab9023e9ad830e81172bb40fc40838cd607e45ad406ba5ea060202bc57f1e76160a021c01b00a6357c94181688083173c076403d98f2394c757402d805a191c32f80410a5a14e4021835f121e00f439183ef00ae0d0408385ef0c56205c6128007014a0e0c0848abf08020c048e197a30682085c99791d3017202f454c8c6509be04ec26185e123cd010601e802d0e460fbc02b85ef0c8e0104315806b2d2e07dc09b808304aa51cc9c98f9517f210544fd96570f7a2afa041c043005a01ac39183ef020e015c2f78041010627ec0b38bf9060a022a041c06b2d2e04dc01e80570bde020a045c02d00ae0d04323865f0e460fbc2e680d12d2e04dc01e85ef157e58e4526800680d7022c01e81070086015c01685ef0c8e197c39180410c5601ac182808f2fce548c07c81370272248c847817d0a5200bc05d93a120f604542f593ce811f010c02b8041005a01ac17f83050bde022c1a0942b007a1c8c1f782c1000e27eca0c911d085a3f3487d408b807a00b439183ef00ae0d0408380430bde010403582ff011604dc16080908117010c02b8041005a01ac182872307de0d042f786470cbe18ac00d802f0116546c068965709ae41ec55688a103e213b201ec04300ae00b410a810711ce1c8c1f783410bde010401e806b011e0bfc048c00713f6475ca0c8815232a0af405a403d80ae00b410a85ef022e1c8c1f783410082083c40b838303e200f2047c04300ae085447385ef008201ac182910e810701040218abf060a4152016c02d0aa600b402b8041020e17bc1a083ef24be0e0c052923d18ca2a646c484d8805b015c1a08057008200b404085ef144e44b410e8083011e5a5c0fb953b054241540fb8057225a17bc020800709d64942047c043020e00b4040912d144e087404180570bde01041b48ab7060a17f407a8b0302ee001a041c04300ae17bc020972b0b9a04b4160800681035fcc09c402d80ae0104021862b0102239c07c8137018a512450e802d003600bc0488ad704360d8415f408180ae0104083808324be079c0fb80808107015c2f7804101065a44b4b81f70b9a08bca9d812b102e0412041c0430cb2041c02b85ef008218ac1b48081143a205c312941528960d84579934106c625ac8998031005e007cb9580ab01760c1417f956103ca03b407a8112810317bc003838303e2427c0938c0080af010408380430c56023c25b80cb01a658bc58983fb0c3e189c081865f00ae020c3459517285e033450e803d0102031a041c05701a6023c114962e80af023c0698b13096e1c8c1f780572ede020c10788170af5020e0218041011e034c58984b711fa032c0599519060206fc60884d700ae5dbc0668723051e0c14064839b20f5015e39183ef01a6546402180b30602023c0df8c1109ae2c4c088978311064d140b583052c5e523420680cb00820e542c68fcb04ae243c11a80c920f6320c02b83ab010502ce04780d32c5e187c32f840d2a32032c08384b711fa010408e872307de034426b80b3000e293452380568167135c05981f104da0e0c1078816823b023c0698b1302224ebc44180cb03c6116c065808f01a658bc5898111275e220c0f188f52875034e069811f06be07cc48780cb011e318ca16819304364cbc99887230a5a02f4a97948d0fa658842c2858d04ae02240ba926f0239047e02180cb011e041c25b88fd008218ac0a1872307de318c09283051af22adc18e944106961f4c16080c913f6047c8b44125811e050c631936b2d261c8c1f7804301a6196406584b711fa18ac0c68627258e2a7c18e8125164a02cc00341258086041c0a18723011e3204069865918c64dacb4984b70c56063431392c7153e0c742a5948d0196010447e8ab72a36567c17f815b18224da408f81f104d9047e4fd8125023d063620483210d4206120a1c0d30196023c08384b711fa01049fc8ab7291a17e42a940f59022063c231910e81a7010404780cb0cbe191c25b862b285a034c10d8275243a44fa069c0430082023c065865f0c8e12dc47e942d000e0e0c10d913f060a07c405940cb811e12dc31581f70b9a565c57b962f16262cdc9d1948d28420774128808f096e18aca879519072a3f14b17868b0c3e197c31380410aa60fbc06580d109ae034c1ae83ab01064744112919481a7205c0419245075a0ed492440d18292133c40b40cb811e07a4064c0d10081020e0478b13008612dc47e84170082034c07a8083235208948f1408381960324a4a830102d6020c3599089062a1e7c8ef82652349) (ReplayFast.packedGroup 6 0x33aa089c6490c8a0c4400080f302120c2425d868706160374a36977f2269042609f8acb070212f408440f38c920c44185864501e604845ab86490c8a0c440008121061606c40798113022a082460a4121861606c4324831101e6044c7ee830b0362192418880f30226045409080010412302a090c30b0c920c4407981b102263f745a641158c92191409f8c8b0f8e31fa089c31118e200040db8b48821333c40728bc681e719240508109002a044c0798e98822704240d8864902263f746798bcb01ca3aca089c109002a02840d886490f8e03cc76a410981421914324813f01e71914324855101e6486417281cc81e719143248551243219e441d40759cba01d473180151aa102d64b88209063d01d66dc85df012a0f946dc8e5d1aa200b422a8e0f06820fbc19a95ca80e70f14a51407185e2056c0d2817f0302496c16e406f96722cd42c98b3c80130024037807108162684a4e9485090e532a038c00914ce293c52281c9147629644f184050d4a49b2037ca5900de1ea43ba8a2d149e2884c0d8a3a80df28b40048a6731062882004ca59001229bc4fc8839139e2684036c2f3093a08f4a709871010e0b740d485ca801300242c489ce8013000c0048a6b13f220e44e789a1047a285cae289e303da011c09f896d04121f045274047847a171a004c9cf04d227e40fe813f13c60b2c1ac400380060024010d77f0ca900260048021008e02d40368015000501b6001806d00e201d4037807310b612d40b185670cda3c54b6981150c363d347a483cb071a4a143ad81df04925b6a05ac7e50f0a000c0388075016a0054089893e816b1f943c287b7000602d400a807100e624fc4b2890124fa1834ad140b58b0e5234001801510b5011e001801512cd008600487e5000600543ac807500de2544a6689008027045c31680f28013221c4688003114618dc023807100ea008432887e50f0a024c4668499080a232a001c0030212211a001c10911b20424443812d002618ac09580030c8a5e44bc98a8d047a053c169891a800704ac05a812d002601bc039813b02420024092900500060e4c72c8f8a8007004c037800300e60f04b129003030a3fb427384b7012a042c415412585aa08f40be962507250486009812d025604ec946806f016a000c315814f11260e4c09283cd2c4a236c0be815d05ae1cd43238831043e0484523810b1cb505760378073200e40143388ffe829f08ccc3885750d1d04ee038806f00e65f84923823d1fc504ae009806f016a04b403a807320023f2c16a815b202630440959625030a3fbc46d813b13ea407a09dc07500de19c481083c7203a139c467412b802601bc03a8fcb02b604b426e901f11b6233425f88ce816b02d40098fcb02e204aa05ac12d002605740b39791016a0e5409d8181096e5caa09dc12d02e26224467814f027502d6119838b009e02d20b3c393046602cc845415d80e201bc03982a72c4a3f8c11e8392825b004c038806f096a62240b180931f960604ba88fe72c4a5f94b778feb02ba3f9409683670291057603693e302c63f2c2b3972b2f7e12d40b1818127c65b3c255953b0c4e097c96882da825b12d40c0844f034617a2089d4bd1231004e036862b025a004c0ae811311a105760438089096a23ecb2b883f049a134c16e82f9017d044e0368089010e050c038807500e65e4c876824d291a044a0a1d4fb047a0ad416e82fb0529044e46388cd1192273446a40138026162c34588ab11b6231c468807100ea01bc089893d012a52f419c950a82272334038807500de53cc3c4875d074e0ce446440138226004c4b0815d1219004e096811311ae021c04488cf00da01c4039814329f6162457f823d0c4a0ad4c06940121de0b74009929f21ce139c878414380ea050c47f95ef1209044e46788d70126231c46a811311b50576038807500de26044a6893b299a53649c2414f91b6235c0a1c07500de533408987570f06217a09dc075120e243448295ef02c623fa096c173025718ac2b3866c824b4a0c82b840d072904867fd90270a42406a08fcf99023b162411e856a8213042408e811f106e0474084811f1292159c0908921291a2182090c10b08de53c208fc11f0ace0484092881f291a202a092c1210ace0494488948d10a90496016807503a61204a468842824301d403894bd0f0e1dc401684552de256a440e83331031047e4938827023e245442b85672919047e016845500ea01bc08596b30ee61ddc3ae86db115e049c96e814f074a23fa08ec10912b624f4495802d08aa01c408f88b30c8a5bcc25d811c823f2584459892b005a115403884cb023b30a441541098212047431585672cae202a08ec02d08aa18ac08e85672cae216403a806f1092213408583dd0666108cbd783a2823b18ac08e8567272904762b3965710a1042608e897910c212d44ad810900e201d4076816301f63f5c08f897f2d3e4f2c30d8f4d22fa0f2c9b3411f930a044c484411d90c201b41c68163113a08f450b94fb1236012c98c411582c612d4036807100ea01bc039866d2da6186c7a48f4d1e2a0f2c090953501b2036c301411380ea01bc03994f929990426084811305e612944308163290a111ca75815d05ba1a0c3cd83e30af261a2089c5670c56595c9ca884310a2202c32296f309764b7442a410992b6216431585672cad)) (q (ReplayFast.packedGroup 6 0xb2470240ff842e45f45738163096a4af4a7d80ff1d91085e69c858b22fa0a840a494c481ff383470280a50b2612ec28a863b0ce61fec1c1821718861e8c31386232b5e38147cc94fb0046624407f81632375085e0f88384841f04141c141d5890200b20a1c38d26323ef208ac2c723724044000826b03aa4fd203bc077010e02240a1815f02b60a52069c0930981028608a81e903ae028408a80d3041e07a46b884471591083e1ff81e90c5e194c3f2876f0f0a10741078d451aca12f495a926c841f07a46bd420d8106596a0dbc0832ee906ce27b84ff1df1065e0768aa2822b065c3228d0f17d2085c08a4197832e06cc3228bb7178e0ac40508ba70c8a192409f84f70c5e15720d9c6450c9204fc91993b9088e2c141fe8b10832f1914324813f09ee02846718cf10dce3362050c6451cd1020e03382f301060284b79408380ce0bcc04183e30d06028605094dc81070bccb33861680cf1914b79802d0a76197418282f325ca5e0c1068ac10c56020c1f3825511820f8c25284b325164fa427181b30182035c03384af032e16f40db8243041e227c11741978c8a00b4b79853b12461974179866f08f6151c284948b029258f4910913f223e479413382910e161c9c174819721b9095601686450a761974be7424f82ba3f42121c81b041e0c14472913e847709a44fd8235ae4e4712117c25714e1020e23e80828417121c1f786071bfa4832041c20b045e08d417981e906123e5c0c480a12a1e020c67b418983ee062211ac20b0aa908be165820b805a191456082f32f0614ec4728683041633dc2e5865d00da07040fb8a0a84530d0c842403f807e131210bc2f30211028618280a0842b5cdc342420f8b9a589cb1e948a83eb09f414441f3802a2c9a0b2c4d502ca5c020f4c2f32f061934165810906a107967ed848283c72be41d9407380e606a495041e188ee11ac73141df85961fc20ecd7f327cd02d61898bc0801b0ac43208209001a07c45758931016a1e84225844083af34a44f4806316ed07362f88aa10d0107269f5919a836f079c9a998728007000c3e041b580064c8a0d6c0031f1d064e001933c831b0f4c96a417fa07600220bcc1f1073105de19c81f10576183c30885192e36108206ad69101a905d6b39813e806b38ac01a414f897e132c674413b8a9a272a03ac075029e3082056c2792c0501d60a7866f006e01d432281f7138204ec0ba80ad014e02ec56082f721c24b94a25830d0be62aac8b0836f22d504ee337807502761c920bac66f027630420b9c65d0a7505c656082f72985057632e880c829f19140a788c102b9059e32296030b7a15342a1414f9582053c0aec2c502b9053e3378075029e20ba0aec66f00ea206c0ae85f125ca22540d7872c82bb057417d866f006e01d48b1815d11ca000456096bd289606b40b3868b101a1cec53a903b1539057694d866f00ea458c01b862b02ba16dc44a944b02ce545c0b4c42f10190576337807502ba059e3378037068201d48b190c110190576337803722c61914315868b0ef243040e3880d0e7640ec4cc414f805a19bc03a865d0276079cb5e83e7298504ee1798010825b00b4aa3412b804e4d8a03ac12b006e01d47308d75005a115417081f1191a290a03ac07516f604ac5d6826916ca00dc19b812b002200b4322908f0682170c0938bba80eb04ac01b807503e204b401b81f1005a1154008864503ae323451f412d93a227b2095c011025a04ac32289ed13325234b79820d039a0f52096c12b13890496092812c825704ac5bd813b0022191429d413b825600dc0618011058a00b47e7865d16ca2eec093812d9b0a0fbc86e412b80c600da090c02d0589030e00880c314863a1c75b8cf91f9e049c09083ef052e049632e90b882433a1c5218cf9024e00447e78eb707de0a5c86e40c3805a35d2042c7970f9613bc0d885e70516596a036c2f300da171427d4037829200466f293d117a9002e192832d0a950016002800b01ae004401b81a1038900de00595cf062200149eb83092922093c122906c8023002c09095cf0622001440d862b0e0a05e4286950f312a004419f400b8e0a00b400295cf06224044005829f02424f5cbec81250b125dbc1f7948d085e4a2c95883630b4d002e061803700025fd48e482e104ca0a44387870d0d561ad433e808507be0fbc9084005ab9e0c3cb51911900160a6414f866127ae187440d870502423a241349895041207d412889e513c200142cc833e824b206c2e9833f1076354c9f288d28243048414c829f2b9e0c44330861d0c421c149eb81251d120c0cb378b6b04866252092c81b04d2298c52f989503ea09440028a5d0b260cfa090d5cf06220004bfa91c916d62f041cf812703f642fa08ac6490c8a04fc31082c70bba0392089c90f05b1042632282cb014103ce26984d5257d028607986490622000418583090c8a042408a8113272a04940508120824b07dc02c813f04122a22090c6450c9215448cb41138212192418883090616191408941158c92191430a965702273b14416966e821303cc31092850c8a2ae400a8ab081e71924188800106120a2c322862f01e612ec343858f0212044c0508115024261e46814121824261e4770412181ca61e417041158226192418880f30616028432486450002042400a81b11d8a1544b378cf50f8e) (q (ReplayFast.packedGroup 6 0x2d445a785e10a0503fe01b866703b603fa0bcc0950c561564c2b41018c56040404a8559032904060bc80950a7214f47d88fb70bc20b8411381011ec10656c2b800282f300dc7c48539006e02547c28f8302930dbc001408d81be4c2a011cf61006e18ac333825f0046023204ac095028700dc315862d0ab23e247b0822731360d247d140a5806e0ddc7c04095812a0292091c13d04d1040601b866703b6243c07fcf9503ed0296001987f05de0f0c2e6835c812b014c31693ec806f025401b80fe812b03fc05292a50c5618b42ac85550202250c0fb80950682048c78c8ae500b22c72091c0030c5618b46238c55189e314c1f48c48814b000c3168123014a0d0441940a58246000c315862d06de0292091c037000618ac3168fab06e222a2083c3771f4503fe315862d1cd222a204ac62b0aaa18b404a8f5f01fe14e4b9f8f711f3e088c1a440ff800618ac3168fa7014b0dc42428fae812b000c315862d06de0dd41bc8095090a3ea204ac62b0c5a6272025d3871ce100de31591da8047165c572400da99e2cca003cfb10006615ca0e83751f45000e001800d000e00b42408515000600340168455029203fca14948d09662b7455482b115d22b6c56a85a903a61244571837d09ea008c548400d957a00340eb84b701fe50a4001400d995234bc0a48d3b001a0e0c60c82b10c7a00dc38b8094806f012c3c387b9032a34b401b96f72b260b8c1be815105ba2a941158d352b46349a04ac63d1832012c3d28aa702f21064b98404b89ea13e469a809307f2008c696858f06fa5c7a01bc4bf033500360068d33001a330c0a48037001a2b840068dbf000600b422a8e011bd218f407f862b2cae377425f800702160e1cad4849310ba0b8c3b6837d036249dc61e8aa529862ec201bc0ff291a2b84006c09500962b8c1cc8383006e168c04a81071552050c07f92af001a0a840524107957a025607f81230096041c0528037032a0694a4680951b5e369c6d48da309fe12fc1ff87fd2e090256001802d08aa0524025851d1aa6029401b80951bbe37ac25f95c90431025605284ff012a376429b8398812b13fcb6c836d012a07ee3dc81f587fe2a9a0d2cd351a5a34bcb6c8d26832b03fc45580028247012c08380a5006e03fc001862b198a32dc65f96d92cae32f2083c03701fe000c4558123197a041c25f8cbe820f000c07f88ab024632f401b81070b460e0c27b86392be20dfc65b4123806e041c2d1800302860e641c180ff115608249578195054234b425f8d2e820f000c0a1804b07320e0c07f88ab198a377c3458dc107fe48ca01bc149006e34ea025c04b029234ec02580378292000c0168455070613dc07f862b15d2595ca4680371b8e2a641ff93810eda5b24665404b8286012c00180ff28520524083851d02460b8c11e84fb100a61c416e816f03e9048e08380a52d961fec3d185990246050a025c107014a16640a1804b2d961fec3d18123870625c47c987c88097041c05285990286052428e82e301fe02bc11e880529be61c455282dd04fa189415a82b3268205449ef8f8b108a012c28281231a59041e0a1814901fe000c0d29429020e0fca0d2c383073206940f6863912e21e843d6871f0706050c65487090b1e13cc97341a58732000c1c181430a3a03fc31581a515d62af43d094292cae08f493b8d2f1a5a11c4b888f40834b000c01682a11306087c253419b87fe22b20a1cc1901fe050ca468a908287075400140ff8706050c60c81431efe16240a18d35000619acc4480ff0149050e001866b033662240528383028616241cc81f11b5e00b431583ef1bd60f840d2865d22d6092c1289421237e479481282632a92316a0d2d14704a24c1411a419b87320e0c0fb81f10286000c0168c3f1862161c1f78c3929fa55420a1c0030cd6050c05298890706066c1cc81f7160e06942a6864722c6001c1018305040e414409e81fb2145081e2bd8002840719acc4481f70c56080c1869107227e5f9ca5942038cd6083a0d2c003005a050c05283990cd662240fb8383160e069432e819b0c56001c1018207041f0bfc1e49151220e45cc49188b6840f0c34372913e8407000c016865d07320c1407e913e834b453418885f92271066e0a48c448287050c1cc8003005a05241c18ccb09f207c4b8182b10f561c7457497310206066c01b80071be2124428a419b8cd6058c9f184d10901050e07f83828247301428a40ff8b260e6407f81f122024c84115837d196e0dfc65e8129155103fe1cc82b10c7a13e42c985df0cd607c4b8188a72642607c3d0837d09761a641fd848d09520a5c6ec400d801a156c2ef866f0a3a174c2c9874f0aa6066c07e91b30412080c10381f105ce218c880400d8c72164c09182212add000e1078d3915ce000c0768e05029238346f78143014a36ccb6c8de301fe52743054003829238341c18143014a37bc47c8cc9188608f450b85892b8a07b4023813f001a000a08ec11d0a0e3e620a1cc430b16050c6e2948d15cd050e0a48e0d0286378c6f784bf0732310c69c82a119920ac431e838307fe48cc09f81fd1c0a13e41aa88ac8287310c69c858b01fe5b4c57340ff81fe162c1508149298a068c0d240ff8a2a03fc15986250c42186c31388f9014a37bc5738163096a521436a80fb1fae0f2c0b080bf05da059430381431c1a) (ReplayFast.packedGroup 6 0x3be41798efd002238fc68783e117d2340409f86491ef61a0c25d858f010a1e14a41420f992e0836150820c840f0bcc16e42039652362c64b8edb03fe0024103840b0762129410142078012081c25a816329d6521404980fb1fae05844f742079db612d44b492df1d3a118c0b194eb01f6080c7eb8fd32949080e77e8e3f07c23c040498ef905923a72084d35b021208520ffc58b033507ce03b823283d717f47d6802d0ab107a68fd91f5091e43d20d8c1f113e105560168a8e81a7205c001400f801e100a059c0030aa625ac7e8402181a6359c01080b31aca307c2c58d3f1586066c34580111ac6075c1bf8339139a35b425f97d31136115439180b481a702cc60f858b1a7e2b0c0cd80d30d1600446b18d6d03ae5cec00140b3958632b46b280b31ace13e46b48d3f16f207c40f497030f961e843d587b50e3a5cc408181b11ada164c0aa8563243e00420d8c0b31ace35946b497030f521d7c0f487cb0f2e34fc0108d6307c208b42c78895097613bc0d8965f0022000c19a98028167307c2c48d63047a024c0598d651ad2307c69f8b791f2a07a414587cb1e7900860108d6a83d31e8c0f58aeb016900863268d6503d2075c97180210fca5dac69f41e99aca07cc6b380210fca1e8c0f495ae83e72b0c25b81e1183d07ae6b181f10f0a1e8cad78d67183e08f428385c50b12160c6b696b106fa1834af18039158507a60f88b78800f001cbad41e3800e10520f0c0072a1d0776003851083b7001c0f541d3800e0a720e7c0072555070e0038f4e834b001c3e6419b800e595a0cac007194505e60038fbc82eb001c1944159800e545a0abc0071e09050e0039590824b001c57e4119800e52ca083c00710410416003969e8203001c98b40ff800e4c0a074c0072c35034600394208187001ca1740b7800e4a9a052c0070c5102567b79299048101d698e8135081e10f2034c003241259f41e184e280af001c3364015820a00546b28015195e000c6bd847713e2193416684870e0100e60498010802b165c01c846503da19340f4801500065d0459592f70fca1fb438a879d1632015c0088ab115e25cc458d8103059e12ec82b84b31abe50b40f14057a5ee1fb43ce87e324ee18c425f9509297219dc0d894b503e500e600a8039000607a476e92710fda1e743f2876f0c9a390402b8b1a8073000c00a81e90c9a0b2cba092f70fda1e7401c868b0a02018c0e14039a5ee1f8c93b864d00060d0424491f92aca4f6401c83ee80af12ec720800314b60fac73984870fa62ab201cc0070542162c5ac9657002300444f6800300c62dea008c057002201d4758806900060f7405b80570022025405283ef00ce00e40168481096e23f406584330282381c32e912a816f015c008866f014a030c1f78039005a120425b88fd024a000a052c00700ae01d401c802d090212dcb4f8c7c80b344941f740118022025400180631795004604a80a51d0601a402b802d0022000c26183dd090200e4892803900ae00b424084b709ae23f400183ef21b601640318500814b000c04a8063177601a40018057005a115404a80630022130cbb487970f321e8c3be8b6500d2000c04a92d30c1a57d204ac06900ae00b422a8003147e09a45208075066a07c452398630f2e5da203fc80d000501a650a800280b330244e2812718d5015e02b810500d1015e6b88069002a31f4758806903d2004431880591d7e19443f5869f00ae3af4bd38e2680af01a40f48011128200e42c4823d2b8a011c75d805726f60c1a02cceb1128201a40f480110c6200e489280591cba07b4236807f1d7a4e9408580e880ff001c19e40578a1e00c400e806903d2004401c8015047e080475d82e30e8a3afc2c3805680d33b041548d771c5a3b040018335190a01a476783df088a2bec1d4828b00fe3e2c7668593041a0042034cec10006321401c868b1d72398c0f08c8d0011016e2c7859902e900ee1ef80028073266453f803780c6000a003c62d00064fdc003834100b60ddc1b88f9a800f00dc9fb8007007218b41a08fa1000600ec9ed8f311ee500ee0838fb4806f4fdc00180370c5a3e1c1a080a4800f00e400380370cce180c9bc8af3000618ac316848502b100e6315862d1cd1008e1bc8002800f00dc31581430c5600ec05b800701fe025401180390ab23ec201cc0371e8a199c0fb8f95039e0074b4b82e10a3a19a4316810102ae01a401c81191e5a25cc06882f50a623cca0abc6a70d5e4c9c38897d70522098c7b241018c561564c03403b81fe18ac01d80370201050e2ac8f88816f025401b814303ba07e402980b71f0a3e04075c375000502de05b80ff0c5600ee112803a816f050c9c9809503ba07e4029800701fe0b84075862d016e0d247cf40b78a3a178405b8fa31ed63e9417a85311f3502de28e80b70d4e1aa439e86b502ae52547948f2b0a623c82075c0371f0a3c6c7c080eb016d0406c3f8f88804718ac07f8023007715647bb4023800e18ac07f810105c2065401d851d012a5f8c99386a70cfa05e42ac8fb1004602dcb9f8fa2832b147407f80951eaa3d7c17a85e11eba3d842988f628203040411382251ea9040601b8f5704463d9a003c0ff012a00dc31585511f123ec47bb822505c217840038fb681ff025401b862b0cce07fc0808551043e3e247d880ff1ec209641138ae516aa)))) (q (q (ReplayFast.packedGroup 6 0x1c9200cc0ad2c06006401580f309a64b34049402b803202b4015858b010a4afc049c16705290216b01802b0b0e17e42c58019000619242de83cf0a8622fc07f809302760044005808505cd024e3248cf7266102160258335052e025c131402b8022580c00c800309760a0c025802b284e002c04995f70f421ea43c1875f02ca02141ee9802810b192405680848127012c0018649015a0cd4042c8c105cd00ae00c8283015a4b3495f82948033000c2de8019005601f405180b128de0fc40428011012617fc2a6830700160c24025834507ba48c2049d46f0e4a162c1799376810b02c405183f1005616f41ae80850bfe22fc335984c810b02c405183f100560d7403c946f083e153423f8c24806b02843424025804a018c89280c4804b009495b8063004a03140498085004a4b3c09f811b009613dc2c5825905360b8c031810313fd009607b80630b16021408d8259053605e44ff80350c4e0b4c01284b082f3018c06280f7010a018c171800b009613e408182df023611c40824103855e040c14440f78b16021408d825904ba2d6c07b8063020a0bec05082c7259a1ec425c810b02f604d40bf411b810a03dc031811b05f6028406280630b16042c22b813503c607e4163804f02fd05de1ee800282370214171811b00c60a24967813f009613dc0f680630c720b9c0eb83390a3203143d0809324ee0c5433b411b80c60314042858b08ae018c0f6800b0096004408d815106520b9c1ff90e48237018c062808501ee0b7c08d808927a5042e15a84688207004414981ef007a22b2042c085048a0b5407b80630096045c0c0817d096e040c12a82e702ee075a042c063018a021400882d501ee12d40bc8180810b018c042848b018a44941894085810a0b5407b8063021603140bcc23d05a208e416a828100f6018c4128187096a24b40438089224a4f2c0488179068206bc9b383cb079e0cba085c0632ba60312042c063018a004411e800b009613e4140822b01ee162c0d082fb0d16042c19080ab010e263c04281ed020655643d087a90f6a1dd4ad1984705d90686892831882d309240fc804f0109042e17d810a81ef068407b80630ba903de07b811780c6031207bc58b01ee0a0419d859f019e045a07bd88b02d20684031858b0396589406b821904b63e2c0f6822b0016180c07b804a83bf162c22141698342018c9ac411782da51fa085d88b0b160be434580a11e4d018e0b48003009600242448e6903be0b3c08b806302160cdc37d41df82d20024001804b054207fc00880630552042c13389d12f6207b49ef800a82d30a842c581df0c0618142aa8531020a000c16581692d51077e15081df01be2d1a0efc2a103be04120b2c2f526920b22005c00b0575005600a816480970054025405b802a016a0d9c0150365082e00a820a831300540c44197802a065a0bfc01502fd01be00a806e80130054004403d802a00f209fc015027d0cce00a8ae4865b00545a9432b802a1a42194c0151ab90c9600a8556864300543df431f802a4ee2149c01505250c6e00a86ca834f00540d34319802a60ba0f7c01503dd0c5600a977a86270054ba1430d802a2b12184c01512150c1e00a895c860700544c342f7802a3aaa17ac0151d290bc600a8d8285df00546ce42ed802a3862175c01518a90ba600a8e2085cf00546a542e5802a3932164c0151c690b0e00a8a888583005458f42bf802a2ce215dc0151b310ade00a8cb2855300545ef42a7802a319a14ec01519490a5e00a8c8e852b00546164291802a329a147c0151dd90a2600a8da084ff0054788427d802a393a13cc0151d5d09c600a8ef084df0054692426d802a3482135c0151679099e00a8ba684c7005463b4255802a2e020cdc015162104a600a8ab8821700545db400b802a392400580111dd2066c78796e7025200240858f0b07c2146c754410b802a00247248263224a39ec025810b02ee2fda094c0151a39002e00a8b35002a09540cd8f0f1dd23474005808927c604440048e7b2f363aa2005c01504aa25ec0058129290a08e4209400b802a09540b181ff033620fc25d84b51fae3c2c7748f0f12f60f2c9948e4907c2493c005813e84c7005459a4261859606da0cdc01503362cd212ac0151941066e0cd8255002a03b42dc8d988337005407684b502c6066c6cc80831b6e060212ac0151e163ba412a8e4907c2004475484050976347423a800884ab00540768d9901060bccb79965b29c20284123948c8487005468e8d210b263492120d6cf002108fe2058010846b0f94001422d9606000a005c16301f64a14325804105ba189c310869d265e53ac00597be825f04bc0014227a0ae0042087c10f0149089625480108443113c008421983424b4443d4217800628441f3880c841f4a946c7894b112a2ab20e4c0672a5d070e5918003227e0dac57b90370391059e322854d02ce1c94b0185bd050a04640e188bf079e05d2101c333000505966908d1d2db23362042c25b05aa05f2025cc9704060594042886b1d3a3b6c6c58f011102520c3c5878510021e5c594936d111a1a2c171858f009613c20b2ce9d1a1e0ac410180110b1208f40428f010c763b6c084858f0b020df44b184f50fa90426202888d180a1fec0a887850b2a2bfa042cd8b192e25a4179808502ca020c084965a810b3b6c107896900da) (q (ReplayFast.packedGroup 6 0x2c27c8015012a025c0048c79007a0b8c01c80e301c212ec1fd8627115a0b7c11596d10562090a01cc03d05c6005404b8095007203ec7eb8035001600241be807d2ea25c4c91d9329027e037c1e580470482187c31180912c7e152a01ec039006a002c00a8095012e0024bc182db0c4e0384008804706fa12ec44d813e8073005404a809700ae00e416e82db049a189c0c080e100220f2ca974039806a005404a8097001200e412682d11206060201cc2e30016025404b82df0c4e188431280e100220df4ba881a1128e48ec142854b027d00d601c8015802a00d401e823d15fe53ec16e807d0c4a009408f82ee807b0054004804b001600f403180250d16010c1bf82e680870b7411584f9297e0adc0fd81d6807b002c01a801500120a3c13682e506fe012c27c805d0c220abcaf182db0f160b8c400984e806b002400a803d001600d41648d4d05e900d6005804b09f25b6417496d90bbe101431d80350ff61edc3eb8877265500f600485df002a162411e94fb015e0b7402d8625023e0bc40848020802b0054154800902a200f400a828f00960b2408b82f5013e1d3c602800b094604fa00ac03d02a200240258043001613e4005801505620174b6c8593180a0ba202ec2e506fe023417b4043801212fc0ad81510b1208f40218aa530e20df42c794f30f162004339805d0c7a04fc15b95c500e5010e01e8009097e056c02182e7010e39641c8404385c616240af815b00f2012c50b8083023e07b409f89350c460ebc43987fb00860c94c31408785de0784b6c800a807b054403182e700c6002402582f1010e002c27c803d0f0e1a2c19481f5056d021e25f802503fa2a94c38813f06fa163c02e971d29e500f61bf94f31a3e0bd2004c1a9051200f4004809d0606011c11f85c8808f025407d8fd7008e038400897512e265efc1e580310a123ad4c47403d84fa012c043800b09f20dfc13782b1022e09e401e9272810f002404e823d05ba020c1444009813a056c04b8009047a141c2c480731f32160c043902d0b9a08ca004c09702a209f4005837f032a0024138811704f2118cb70409d84fa042c04a8097027e012c0d4827f032a033c005831b034a02741be81630655042e0d9800b0352033e025827d0b1204fc27b8271060609fc0ca80cf0f961e8c289948d0655033e11e810b0b12178c79e858f0516033c93c41b384fa0dfc0d281a980c60a220d2c55b009604fc27b827f032a0c6c42541a3ac160b9a0d0c2dd035e0bf20cbc20329025364c01419584fe0f84138416982d2482a0c4c37f05de0ca4a40878905e21d743e141878b220bba071c097012a038a078c0f112a500360068b2c82ff42ec08690b682fb125424b4179a2d605248b040d9861e015c06c825300c905c6a01818482d3483c24790f882cf024c112416583e2012a0b1c23f01c105760dd8be08277068c9264129878240b208ec3c52499045e1868271097a09e2001c36b000504361b8800280c30184001410386ee000a07bc34f00050046255801081c712b400840e1895e004206fc3890021031e26a8010817f134c008409782c6004204ac4b50021024e2598010811b18ec3ea408588fa0252041d459023901ee00790d680db003c0364071837e01c2021c04f008501cea2c810c806b0b9413e84c3111a101c196858f07f2002a007c073001e191489284810259006600181f729de46d2007c00f151e003c01a94af05e65d140db80832cb617cc2fc80570d061a1c24f8621035253b4a4c400fa56e003c3228116801f00642b0821d2b72041401a807b09721ec41068085011a1a0c34285f10be6135424f80bf05b60b7407182b5049204d4162800e811b041403d84b90f6256e42c5801905f60094966800321820d0404b87b12b720bec9668561017e041401a858b003217c406d86812b32097c24d82d10b9a0772042c10500f612e43d880190ac256e401a858b09c221940428025043202342e694512182000c0ae8c24810b162c082807b09721ec4adc84e1041a00d400c86830d0a17c4a96825f0b9a514408b8365010a000a03dc58b272a01cc03d8171118101ee01a858b272a01cc0e6800300324304082809306ae551a039c0350032155201ac07b0206162c08295b90bfe18142e092cd05f601cc25984d5006901ce081807b0b1617fc082801901be01cc2179423291501ce03d81032b72162c2ff85c10c0a4b3417d82a30b1e4e341df81e70032028407b80e1058a0abc039866105ba002c11580c6823709d40014103820601ec32283bf032d037e00c80de8207040c08d866b0106065208dc2c50cc20622081c07b077e4ddc03d86050ac20efc17997452de60a94bc1807281ef03848be934e81c31a0434282fb269d037e60b8002818f04fc02581b3077a0c7cb66407bafe6289c03d80f701c24ddc2c5810502065bec30080db0b1e5664806822b03da031c06f800b2202012a06fc1ed0236069460840c7820a162cb7d80db201a07b4acc822b018e18042c780df02d2046e56691011591040e00c92c5293e2aac012868681c313942be80e1268503de17980832cb651ac95f407b80f201eca3782072b724dda079c1f700064ed481d818f236902de07f8286815b02dc0454097810a180a049c24f01a50216127947c8057082409440198e4a0bcc2de80190126162c300854d004a) (ReplayFast.packedGroup 6 0xb4395800b001212dc0aa400b803600240058012803710aca16801b03f2002401a86630c8e5a4c631842b003650b4019831d096e00ac01681c70cd6505c10f841103d6017a01ac1210011004e21b843b2c5e006c009800902420024155866b005a199418b85fd1f59004e0048051001210ecb1780130c8e034c0de83608027034c00981cf03a5004e21d801b2c5e1894009401b80124b1c335801f005a006c21d804f009200d4806825d06ba0d8413b80ab0e460ab200dc009258e00b40268053201a006c1f785fd0e55006e963805b003612dc035812d001101ae004802d0c8e19649fc808c80b70024028c65f0c8e046a01ac009003e0144027804901a640341f785fd0e4608b2015d693026d002e30f812c8013002c0358008802b08fc049816b03820884070807902c1002601a801500b600ac00483f90b1e01cc03a4009806a016c004407796fa483a036d1f900064812004c00900e9012e11f8166805701ac01a806d027e005403b82c300960594015896c80f302e497c407780b601d600a82be8017002c062406b80d6098414a406b84c201aa032d24d042a2df200bc54d07de00b432e854d011e019403b807f0a724a94033821700f2005c25b80930fe259ac0b4401780fe4a94045948d037e01d4041948f0262028c11d8253048e094400b4083885205ac0b4816680f3019401680770cba019c10b807f254a023c04180790852059c045816b0121022e95884e2810712dc04987f12cd6024203cc54d13f6019401680770cba019c10b807f0a7200049528af3087a23c4207823f07da04cc05092b120d607dc068948d01ea1da41258251019a099403c81ab01321784723407985c206b46a4407780ca023c016865d085e109c03b81c525624a2c0ce84e3002201e41a9816880ef00b4213842f0866019432e854d0c8e147403b81832a46020ca4b8af30a724a9418e81cf0d02059c00082b305a6022c05090b9228e47b411186f6814327ec835820f014e02840f884cb097a52b417040a7a13a04f482340a383ee04c40c79146810700b421784330cba0194213807703061154a16808b01060c8c15c91468107548c2a6808313f502869968177046a387a041c149201e419203bc869009a05b403380e1068a2df418e808280cb00b403b8427085e023c32e854d0c8e0c2c18794290232019412880012d26079413489fb2d1901de047802d0cba153403f92a500ca0c2c050843108525dbc06c81cf014606f4169944100ed028e169818081431534016865d014212dc06c8184814300b432e86470a9a023c03f85390a560194185830f014210f4271942901b2189c0588251048e01540ed40a1a54a14ac29c8093084a073c37c82d3207627ec0b486c5013f06bc9264077813a01da047c02d0cba153405180a9014e02ac04f8431086601fc57992a506ba138ca4680250142023c06c81810b1a0b54772409f805a197404f80a18156029c05480a302a60094185409f815600b432e86470a764df404f807f254a05d41ae832702ce0b4c04e409f805a19749eb86470a764df406080ab08aa10bc213944d02320004050809f05a60b54052850b011602bc18791390382035c11740af853e037407940a1a4060c8c90790b902620eec0cc844d01ce09a40c9820513b1027e055944d084e10bc04f822101c206340a185071131027e055944d014e493403cc35300f102760b4809181d607a2046c137038e017a043c1b1228d020e0b48079829201be90390f7091e4802031c0b509964e3a004c00900d6018c037807380e609aa03bc0e12f7e0042039c2c1033608d40ae406d801209aa035c009018901761bf819680b7018c01a4057a76a08a2023c19d12a5010e87f9261091e496201ed0b9028a483201cd1f70006480a01acad9002b002414b801502ee0baa00ac00905d6002401e8015052200e401a82a7052e316425f82032fa900f601c8035001203b42c382eb034e012c153829704c6316425e8230807300d400482a7052e03b404a8159053a0bac0d3804b0672098c62c981b10821dbc1be87972f72038a01ac009224a069c2ac83ef066607dc8b54025837e2d2a00ac009052a5234050911a80170a54004c00900160bcc00782cd0415002e00482612f06012c0058009001e009411b8015048a010c01a84bb007a011c01c8096808f002401280152f0608dc1228043006a00f425d800f0096002c01c8095008d00f625d800b0012012c25b803d012e011e05f806a8087009400a82470012523405040358d0a002200ac00b0012005401a8043012e5ecc16d4043801e010c3448649030e04fa021c04b097600f627c82b705ce0084158837f0c8649ca01cc2e703ae0ce40c440358096002c27c8025045615943dc87a52e06095200ac04b001613e42c78015006a025a00ac04b001600942c782372f06156c00482db0c4e1884342807b0072025407080c700ae5e54ba885d10496524ca4582cd0a66005201cc4f9006b0adc17388890041009616c862105ba025c0a8804b001613e400486850d0612ec2c781a280170024007800b0b1217140f9823d00ee03542a8959700da045200ad13904a9002602580350016005404a8097001200e4031802500820b7416d822b046e189c310862501c200441be97510976226ca5f813f0f760adc74887ff0c7a53fa01cc04b006a))) (q (ReplayFast.packedGroup 6 0x34266825300490036004802d000a1974003801703ce003432d801f085e0054958808b00ce526a012ce8b04d227ec81781b90b6600fc86e4019801200b40028007003e5a4c09b842f0cb6109c056865d0866005414c93e900b6133200bc025000f001c5138009002e0014016801f0cba0034003947b03ee1504c20865b0866109c07485452fe6009c9a984cc802f0204003c53f0012007c01680050cba196c2138015002e0c149f4800701d2282a00bc0090032007c01680050cba196c2198015099210cc2138017254a5134a4b804b017a016400380e91535005e0fb801680330024006801f005a001432e8427003215040ab80848033002401680050cb6007c13d944c801b002400f802d000a197432d8433084e0054006800f211e02dc015800700321d3492b84cc80330064015c009005a007c21380050cb6003405b908f0cba10bc219976f00ce2bdc264913f05fe0a6403d400d805e0034012c02b07dd0036004802f005a007c002865d0cb6109c0f3810715ee5a4c09b800d227e00ca006c009005a0014017865d003e4fe42179693026e196c57b976f03ce174c21381070866005418284c9006e0844012869b001900be004802d003e4fe4002865d0cb6109c00a802f2fe6001c00b402f8012007c01680050cba10bc2198015027250a407e81f7003207641f785fb09990066004802d003e00140fb93f90cba005400bd4ef02f1001600480190056005c2a9800480570024016801f085e041200bc009002e573a00cc009003e00b400c842f07de030c0fb801529de453200cc0090032002400f95cf27f204ba00cc017003e4fe400a8018804b299451c8a5f01ee495200fc009004a089c00f8017005a197400a802b16fa010c03f92a506c60d8405d802f12a60272021c01503b20024016801f0cba1bf41f7402b801200b400f865702e50096004802d003e197400b8015037a0d8403f843101860fba00fc009005a005400f86450c8e196c0028069012610c49eb831116fa07dcc4a8269014e41ac0c884bf1021007e0048661005a0054024866b084a024c00f830503b24ac49f48ec50392019c30280e9004a017c0228056804b4a941ae8043005e011a00fc009005a0124212801500b600941f7802b250e0f0ca18801f0b9a47c406d81df141500ae004802d0092109400a805b004a5fcc049866b005647c41f8805101b6254c4429697141500ae1f78015078e61cc015405180120124049802d0862109402d802500a25fcc08e813923e23a2c87e826900062c8a028d7f302720fbc03e83c102524afc2e684cc804b00940048055005a10c4049801506ba05d4018801f01f207e40288b7d001e014c065828d22d501460048055005a05d407c843101265bcc028805901d6490202cce8b00250156004802d0862024c33580bb0272009413d83d1079e17fc02880539d1627ea028c0cb00c5012600a805500a6009495284e3079e012c05d8059008603c421e4045a17a15140228051009202d409390dc80a700540ec80092852019402a801509c60fbc51391f1020a17b40fb94ef00a644fc883826880cb00541e183ef020a00ae0fb94ef00550166004802d002a4ac405d80bd0cc2103411f84291faa0164a20806507a6132417f8053038501660048043254a5e4402f80570196004a02ac8e72fce10f2029c009043a03a431196fc802b12dc0388014804b017c91c800324950056004805900aa005401684b700a623f4012877f21ba31d40a086eb0dbe54dc87f809716fa018e0099260804b009402984b7002a016447e80eb219a48e489289fa80b703fc9984055801200549d580550256596a02ac009291a003c016805b0cb6014c01280b3291609ec1ea847d01d9005600480670012016c02983012f0600b432d802500aa00542a0810f0c46044c2a3401580aa00545be8053004a4a9403188ef0085018e004802d00b6196c0298025096e05ac21e88f10c46189c1db8d9a80ab00545be84b700a6009402a92a5225a0d84478816b008743f4075804280ab005402c8054802b009400a822680ab016c1808053004a2df402b8063291a449407e806b0ba615bc2c4857103ee0b7448b816b02da0152035c04500bf03ac0a4922e80b7002402c84b7004a014c330861f087a0444a7195cf00b60c2c187951b03020b54002807f101203b202dc00900b212dc01280530cc2187c21e881b005a00545be805a8037006c0f4405b80fe4a940b580910105015e02b80eb029248b202bd23700064922012c009096e50a4004806b005a016c32d80530866109c25b80250b12141cbe480a50a824a9418e8d8f05ae1612012c009005a5a4c89283ef096e109c02d865b015a017c02988fd0b1a009405e80e9227e09a4170805700df08d401d8b9c804b002401684b7084e016c32d80ad00d6017c0298433291e51342a08101011205c412b8237004901ae02c8009005a016c32d842700a6041c02f84b711fa02b489f91250065017e004805b005a10cc25b8305211900ce170826927f200cc02b823514f1016e00480532b9e4fe402c812e80a7449400480170aa501465258a63098602d2009c0132f4a2942009c4cb0025013653184bf1495012605a8cff0986346201ad1ef021a040c8f593f923d100ce869814921b900ae8b0800322b1006e001806e802712fc518400b8012) (q (ReplayFast.packedGroup 5 0x187c00385f7225a00940e88a2706825fcca1696930002011c00592c7307604d40fc9337006a08940bf9139057a043400f814f240d008600883ef004100ae037802987de001a002c0050023015c01e4005800a016401480110be20082014c0590bfa008601180068023001402c8023000e44b403685f70022018c0e88a2706825fcc852800b0e92011c3f78b6a802360acb4891c6800b018c008921326fa01e4014804900423eec01680630022484c9be8079009200a490b80211f762df401f85a3008200e4025823d012e0012010c0632afd004600880b500c6014c261802a8023019c00895632409004690a806706be00040318011003e08240174011807a008430f84bb089a130c26590bb2a46004404a805480cf019c852803d0c421772033c4bb00c6084c1b1807300ce0f0c7dd982305c20394691402980f25452011c02902924fe401192048053008c07591f8804b043408191f2803b00c4014801d0049001600281a08013458c0044073800a2aba038c00510fd01ae00285d480d300147d64067800a38aa032d7d90011018e94d800880c3001498f405f800a589202dc72300110166332800880af191c0044055800a2b1a029c0051af901460028d42809700145674049800a0ab2023c00505f9011600281c6808700144fb4041800a365a01fc0051b2100f63318008807300146154033800a3602017c005196900b60028d9e805700146ca4027800a29d2010c005004100961008040802700145a04007800e4834009810d2405004e0098007241a040c9fc91f6802700247ec8007802600940034013800a004c0159203004a009c07b89f2804f001401289ea802700240028013084e10bc323802504d202b404340138012009c1138013103601fc004864715e6133c340868306b6027a009c025002601da013c009004e00b401795cf005500be004802d2e56573c1b08026805b00949da91f702fa00240128269004e195c214802b0a7204946ac402b80124a94012944b2182507c9074027a76a01fa012c027026200f401292a5276a00e2012c005004a44540138131007a4f8424081c72c4a10a4041816b02760382013c005004a44540cf952330de419c0a5920d0902071c25b9770804b05340a3934b241a419c04d80ef00fe4e6c9529523263a05a405d82212e560d72003c341000d007e0028b82803300141624017953a0002001d1430662000c075912d228d000e8a280032285005603080eb222647d485a91ff23f60ee40c5827309ce06d2006c36500fd001e0be91f6800b00240ea8009005a0014003801f2d2604dc217865b084e02b4a14865d002e079c219801901d2) (ReplayFast.packedGroup 4 0xc853f000a001c00180010012014401d8032800b000400483ee800700040028037000500160008009002d000e0048043046a00a2000c011003e000400980050d1604141a0834900064f840bd967f215a402a001d0b50246418a000c011003e0034000800303ee1734b4b858b0d160414b1e80150016609403f400bafea0254b1e9597001e0f5c51397f3291204a42f88047001600745529339009e00841f3816f0035008681d8a5d009a286c02e8a28802b58f400a85fd00c90056003807f2682512cb13836500be54ec81d80148007004400f800d000a44e4c4a85f90bfa000ca01810500c201c403580f28007003400082230005003610e821b017a289c018942d0019007e1f78007003e03f4000401f803e00840158235098e38c2010c2e11c86082466b401f82ee00ec06482e0802f00ac1704011803e00140088017175210cc3f4821b000600041118026802f007c022903b04d2005c07e801f802201140048021003e40ec3f4802500e6008a00fc009003d009600281bd08661fa41ae807f00d2008e89c8026804300240088021000a2ea42198431265e02a405e84e307ee01fa010c009008a40ec00fc3ef13f6001a008c481000b0044011800700b200842fe80048017000404c85212381001600280630042016c02c803d0046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37360 : (runProg 6 (evenMask 217) (s37360,get4 s37360 0) p37360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h52 h64 h68 h76 h84 h90 h91 h93 h100 h102 h107 h112 h114 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37360 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,Z6976,(R u1 Z4 1)⟩,⟨Z919,(R (R Z4841 u76 76) u100 100),(R Z7748 u28 28),Z919⟩,⟨(R u57 Z2091 57),(R (R (R Z5210 u22 22) u91 91) u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2926 u128 128),(R Z5701 u100 100),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4187 u84 84),Z7159,(R (R Z268 u14 14) u22 22)⟩,⟨(R u71 Z1169 71),(R (R (R Z4914 u14 14) u84 84) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R Z5288 u22 22),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,⟨(R (R Z3258 u125 125) u128 128),Z5788,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4531 u102 102) u114 114),Z7398,Z436⟩,⟨Z1638,(R Z5017 u14 14),Z1638,Z1638⟩,⟨(R u57 Z2521 57),(R (R Z5490 u91 91) u112 112),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3517,(R Z5862 u114 114),Z3517,Z3517⟩⟩,⟨⟨(R Z702 u94 94),Z4727,(R Z7589 u28 28),(R Z702 u94 94)⟩,⟨Z1893,(R (R Z5125 u32 32) u84 84),Z1893,Z1893⟩,⟨(R Z2769 u125 125),(R (R Z5635 u32 32) u112 112),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3724,Z6502,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4014 u76 76) u107 107),Z7026,(R u65 Z25 65)⟩,⟨Z971,(R (R Z4857 u76 76) u102 102),(R Z7780 u52 52),Z971⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5239 u22 22) u32 32),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),(R (R Z5723 u102 102) u107 107),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4318 u32 32) u91 91),Z7212,(R u7 (R Z317 u3 3) 7)⟩,⟨Z1223,(R (R Z4934 u14 14) u22 22),Z1223,Z1223⟩,⟨Z2330,(R Z5308 u22 22),Z2330,Z2330⟩,⟨Z3337,(R Z5807 u107 107),Z3337,Z3337⟩⟩,⟨⟨Z497,Z4583,Z7470,Z497⟩,⟨(R u65 Z1694 65),(R (R Z5041 u14 14) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z5506 u91 91),Z2632,Z2632⟩,⟨Z3574,Z6074,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4749 u14 14) u76 76),Z7615,(R u71 Z739 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5143 u84 84) u102 102),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2834,(R Z5652 u32 32),Z2834,Z2834⟩,⟨Z3775,Z6614,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4062 u14 14) u91 91),(R Z7080 u52 52),(R u1 Z41 1)⟩,⟨Z1072,(R (R Z4877 u76 76) u114 114),(R Z7815 u52 52),Z1072⟩,⟨Z2194,(R (R Z5255 u22 22) u100 100),Z2194,Z2194⟩,⟨(R u57 Z3033 57),(R (R Z5742 u102 102) u114 114),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,(R Z4366 u91 91),(R Z7256 u28 28),Z334⟩,⟨(R Z1364 u28 28),(R (R Z4981 u14 14) u32 32),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2406,(R (R (R Z5448 u91 91) u100 100) u114 114),Z2406,Z2406⟩,⟨Z3384,(R Z5826 u114 114),Z3384,Z3384⟩⟩,⟨⟨(R u4 Z551 4),(R Z4628 u114 114),(R Z7522 u28 28),(R u4 Z551 4)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z5060 u22 22) u32 32) u84 84),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2660,(R (R Z5600 u32 32) u102 102),Z2660,Z2660⟩,⟨Z3645,Z6202,Z3645,Z3645⟩⟩,⟨⟨Z798,(R (R (R Z4773 u22 22) u76 76) u102 102),(R Z7690 u28 28),Z798⟩,⟨(R u71 Z2007 71),(R (R Z5160 u84 84) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2859,(R Z5668 u100 100),Z2859,Z2859⟩,⟨Z3821,Z6888,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),(R Z4115 u14 14),Z7124,(R u4 Z160 4)⟩,⟨Z1129,(R Z4896 u76 76),(R Z7846 u52 52),Z1129⟩,⟨Z2248,(R Z5272 u22 22),Z2248,Z2248⟩,⟨(R Z3119 u128 128),Z5765,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4478 u100 100) u107 107),Z7287,(R u71 Z370 71)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z4997 u14 14) u100 100),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2453 u107 107),(R Z5469 u91 91),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3445,(R Z5844 u112 112),Z3445,Z3445⟩⟩,⟨⟨Z632,(R Z4671 u112 112),(R Z7550 u52 52),Z632⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5092 u84 84) u91 91),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2738,(R (R Z5617 u32 32) u107 107),Z2738,Z2738⟩,⟨Z3689,(R Z6394 u52 52),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4810 u76 76) u91 91),Z7723,(R u65 Z847 65)⟩,⟨Z2044,(R (R Z5177 u84 84) u112 112),Z2044,Z2044⟩,⟨Z2888,(R Z5684 u100 100),Z2888,Z2888⟩,⟨Z3854,Z6913,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3974 u14 14) u76 76),Z6989,(R u1 Z12 1)⟩,⟨Z926,(R (R Z4845 u76 76) u100 100),(R (R Z7752 u28 28) u52 52),Z926⟩,⟨(R u57 Z2099 57),(R (R Z5214 u22 22) u91 91),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2940 57),(R Z5705 u100 100),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z290,(R (R Z4207 u22 22) u100 100),Z7179,Z290⟩,⟨(R u71 Z1175 71),(R (R Z4919 u14 14) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z5292 u22 22) u112 112) u114 114),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R Z3263 u125 125),(R Z5794 u107 107),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u26 Z454 26),(R Z4547 u102 102),Z7412,(R u26 Z454 26)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R Z5022 u14 14) u107 107) u112 112),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),(R (R Z5494 u91 91) u114 114),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3525,Z5868,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4733 u14 14) u76 76) u84 84),(R Z7593 u28 28),(R u7 Z707 7)⟩,⟨Z1908,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1908,Z1908⟩,⟨(R u126 Z2807 126),(R (R Z5639 u32 32) u114 114),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3738,(R Z6526 u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4022 u76 76) u112 112),Z7038,(R u65 Z29 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4863 u76 76),Z7798,(R (R Z992 u28 28) u52 52)⟩,⟨Z2166,(R (R Z5243 u22 22) u32 32),Z2166,Z2166⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z5728 u102 102),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4330 u91 91),Z7220,(R u71 Z321 71)⟩,⟨(R Z1231 u84 84),(R (R (R Z4954 u14 14) u91 91) u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2342 u125 125),(R (R (R Z5431 u32 32) u91 91) u100 100),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3352,(R Z5812 u107 107),Z3352,Z3352⟩⟩,⟨⟨Z506,(R (R Z4594 u107 107) u112 112),Z7479,Z506⟩,⟨(R u65 Z1701 65),(R (R Z5045 u14 14) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2640,(R (R Z5588 u32 32) u100 100),Z2640,Z2640⟩,⟨Z3608,(R Z6094 u52 52),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4756 u76 76) u84 84) u100 100),Z7624,(R u71 Z746 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5147 u84 84) u102 102),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2840,(R (R (R Z5656 u100 100) u102 102) u112 112),Z2840,Z2840⟩,⟨Z3782,Z6638,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4075 u14 14) u100 100),Z7087,(R u65 Z66 65)⟩,⟨Z1108,(R (R (R Z4883 u76 76) u112 112) u114 114),Z7824,Z1108⟩,⟨Z2202,(R (R (R Z5259 u22 22) u102 102) u107 107),Z2202,Z2202⟩,⟨(R u121 Z3055 121),(R Z5748 u102 102),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4431 u32 32),Z7267,(R u7 Z338 7)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z4985 u14 14) u32 32) u114 114),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2411,(R (R Z5452 u91 91) u100 100),Z2411,Z2411⟩,⟨Z3390,Z5831,Z3390,Z3390⟩⟩,⟨⟨Z559,Z4643,(R Z7527 u28 28),Z559⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R (R Z5064 u22 22) u84 84) u107 107),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2664,(R (R Z5604 u32 32) u102 102),Z2664,Z2664⟩,⟨Z3653,Z6246,Z3653,Z3653⟩⟩,⟨⟨(R Z808 u112 112),(R (R (R Z4778 u22 22) u76 76) u114 114),(R (R Z7695 u28 28) u52 52),(R Z808 u112 112)⟩,⟨(R u71 Z2016 71),(R (R Z5164 u84 84) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2864,(R (R Z5672 u100 100) u107 107),Z2864,Z2864⟩,⟨Z3826,Z6892,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R Z4138 u32 32) u84 84),(R Z7133 u28 28),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u7 Z1139 7),(R Z4900 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2252,(R Z5276 u22 22),Z2252,Z2252⟩,⟨(R u126 Z3205 126),(R Z5772 u112 112),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4490 u100 100) u114 114),Z7316,(R u1 Z392 1)⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R Z5001 u14 14) u100 100),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2472,(R (R (R Z5474 u91 91) u107 107) u112 112),Z2472,Z2472⟩,⟨Z3469,(R Z5848 u112 112),Z3469,Z3469⟩⟩,⟨⟨Z647,(R Z4688 u114 114),Z7558,Z647⟩,⟨Z1820,(R (R (R Z5096 u84 84) u91 91) u114 114),Z1820,Z1820⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5622 u32 32) u107 107),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3694,(R Z6410 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4828 u32 32) u76 76),(R Z7733 u28 28),(R u65 Z856 65)⟩,⟨Z2052,(R (R Z5181 u84 84) u114 114),Z2052,Z2052⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5688 u100 100) u112 112),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z3861,Z6926,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3983 u22 22) u76 76),(R (R Z6999 u28 28) u52 52),(R u1 Z16 1)⟩,⟨(R Z942 u3 3),(R (R Z4849 u76 76) u102 102),(R (R Z7761 u28 28) u52 52),(R Z942 u3 3)⟩,⟨(R u121 Z2126 121),(R (R Z5218 u22 22) u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),(R (R Z5710 u102 102) u112 112),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4223 u22 22),Z7195,(R Z298 u102 102)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R (R Z4925 u14 14) u22 22) u100 100),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2313,(R (R Z5297 u22 22) u112 112),Z2313,Z2313⟩,⟨Z3321,(R (R Z5798 u107 107) u112 112),Z3321,Z3321⟩⟩,⟨⟨Z484,(R Z4555 u107 107),(R Z7421 u52 52),Z484⟩,⟨Z1659,(R (R Z5027 u14 14) u107 107),Z1659,Z1659⟩,⟨(R Z2556 u114 114),(R (R Z5498 u91 91) u114 114),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3550,Z5872,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4739 u14 14) u76 76) u100 100),Z7601,(R u7 Z716 7)⟩,⟨(R Z1920 u102 102),(R (R Z5135 u84 84) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2826,(R Z5644 u32 32),Z2826,Z2826⟩,⟨Z3756,(R Z6550 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4031 u76 76),Z7048,(R u65 Z33 65)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R (R Z4869 u76 76) u107 107) u112 112),Z7803,(R (R Z1047 u22 22) u29 29)⟩,⟨Z2175,(R (R (R Z5247 u22 22) u100 100) u102 102),Z2175,Z2175⟩,⟨(R u57 Z3019 57),(R (R Z5733 u102 102) u112 112),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4342 u91 91) u112 112),(R Z7238 u28 28),(R u71 Z326 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z4960 u14 14) u91 91) u114 114),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2347 u125 125),(R (R Z5439 u32 32) u91 91),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3359,(R (R Z5817 u112 112) u114 114),Z3359,Z3359⟩⟩,⟨⟨(R Z519 u3 3),(R Z4603 u107 107),Z7494,(R Z519 u3 3)⟩,⟨Z1712,(R Z5050 u14 14),Z1712,Z1712⟩,⟨Z2645,(R (R (R Z5592 u32 32) u100 100) u114 114),Z2645,Z2645⟩,⟨Z3613,(R Z6130 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z758,(R (R (R Z4761 u76 76) u84 84) u112 112),(R Z7630 u52 52),Z758⟩,⟨(R u7 Z1986 7),(R (R Z5151 u84 84) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2850,(R (R Z5660 u100 100) u102 102),Z2850,Z2850⟩,⟨Z3787,(R Z6682 u52 52),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4083 u14 14),(R Z7093 u52 52),(R u65 Z70 65)⟩,⟨Z1115,(R (R Z4888 u76 76) u112 112),(R Z7828 u52 52),Z1115⟩,⟨Z2212,(R (R Z5263 u22 22) u102 102),Z2212,Z2212⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5753 u107 107),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4447 u32 32) u114 114),Z7274,(R u7 Z342 7)⟩,⟨(R u93 Z1484 93),(R (R Z4989 u14 14) u32 32),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2427,(R (R (R Z5458 u91 91) u102 102) u114 114),Z2427,Z2427⟩,⟨Z3424,Z5836,Z3424,Z3424⟩⟩,⟨⟨Z599,(R (R Z4651 u112 112) u114 114),(R Z7537 u52 52),Z599⟩,⟨Z1779,(R (R Z5068 u22 22) u84 84),Z1779,Z1779⟩,⟨(R (R Z2714 u84 84) u114 114),(R Z5609 u32 32),(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,⟨Z3663,(R Z6310 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4783 u22 22) u76 76),Z7707,(R u1 Z814 1)⟩,⟨(R u71 Z2022 71),(R Z5169 u84 84),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2869,(R (R Z5676 u100 100) u107 107),Z2869,Z2869⟩,⟨Z3830,Z6896,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4154 u84 84) u107 107),Z7146,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2256,(R (R Z5280 u22 22) u107 107),Z2256,Z2256⟩,⟨Z3231,(R Z5777 u114 114),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z418 65),(R Z4502 u100 100),Z7340,(R u65 Z418 65)⟩,⟨(R u93 Z1582 93),(R (R (R Z5006 u14 14) u102 102) u114 114),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2479 u64 64),(R (R Z5479 u91 91) u107 107),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3475,(R Z5852 u112 112),Z3475,Z3475⟩⟩,⟨⟨Z685,Z4703,(R Z7564 u52 52),Z685⟩,⟨(R u4 Z1827 4),(R (R Z5101 u84 84) u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2749,(R (R Z5626 u32 32) u114 114),Z2749,Z2749⟩,⟨Z3710,Z6430,Z3710,Z3710⟩⟩,⟨⟨(R u26 Z879 26),(R (R (R Z4832 u32 32) u76 76) u114 114),(R (R Z7739 u28 28) u52 52),(R u26 Z879 26)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z5185 u84 84),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z2910,(R (R Z5692 u100 100) u112 112),Z2910,Z2910⟩,⟨Z3866,Z6953,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4003 u76 76) u100 100),Z7018,(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4853 u76 76) u102 102) u114 114),(R (R Z7766 u28 28) u52 52),(R Z966 u84 84)⟩,⟨Z2145,(R (R (R Z5235 u22 22) u32 32) u100 100),Z2145,Z2145⟩,⟨(R u121 Z2952 121),(R Z5715 u102 102),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4239 u22 22),Z7202,(R u7 Z309 7)⟩,⟨Z1210,(R (R (R Z4930 u14 14) u22 22) u112 112),Z1210,Z1210⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5302 u22 22) u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3327,(R (R Z5802 u107 107) u114 114),Z3327,Z3327⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4567 u114 114),(R (R Z7451 u28 28) u52 52),(R (R Z490 u76 76) u90 90)⟩,⟨(R u1 Z1675 1),(R (R (R Z5036 u14 14) u112 112) u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5502 u91 91),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3568,Z6046,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4743 u14 14) u76 76),Z7609,(R u7 Z723 7)⟩,⟨Z1925,(R (R (R Z5139 u84 84) u102 102) u107 107),Z1925,Z1925⟩,⟨Z2830,(R Z5648 u32 32),Z2830,Z2830⟩,⟨Z3760,Z6598,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4044 u76 76),Z7064,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u93 Z1054 93),(R (R Z4873 u76 76) u107 107),(R Z7810 u52 52),(R u93 Z1054 93)⟩,⟨Z2185,(R (R (R Z5251 u22 22) u100 100) u112 112),Z2185,Z2185⟩,⟨(R u57 Z3029 57),(R (R Z5738 u102 102) u114 114),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4352 u91 91),(R Z7252 u28 28),(R u71 Z330 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R Z4964 u14 14) u91 91),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z5444 u91 91) u100 100),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3376,(R Z5821 u112 112),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4618 u107 107),(R Z7512 u28 28),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1729,(R Z5054 u14 14),Z1729,Z1729⟩,⟨Z2649,(R (R Z5596 u32 32) u100 100),Z2649,Z2649⟩,⟨Z3635,Z6166,Z3635,Z3635⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4766 u76 76) u84 84),(R (R Z7650 u28 28) u52 52),(R Z780 u14 14)⟩,⟨(R u7 Z1993 7),(R Z5156 u84 84),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2854,(R Z5664 u100 100),Z2854,Z2854⟩,⟨Z3805,Z6884,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4095 u14 14) u112 112),Z7103,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z4892 u76 76) u114 114),(R Z7835 u52 52),(R Z1124 u94 94)⟩,⟨Z2244,(R (R Z5268 u22 22) u107 107),Z2244,Z2244⟩,⟨Z3106,(R Z5759 u107 107),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z363 71),(R Z4463 u32 32),Z7283,(R u71 Z363 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R Z4993 u14 14) u100 100) u107 107),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R Z5462 u91 91) u102 102),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3430,(R (R Z5840 u112 112) u114 114),Z3430,Z3430⟩⟩,⟨⟨Z626,(R Z4659 u112 112),(R Z7544 u52 52),Z626⟩,⟨(R Z1791 u3 3),(R (R Z5072 u22 22) u84 84),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),(R Z5613 u32 32),(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,⟨Z3672,(R Z6362 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4804 u76 76) u91 91) u107 107),Z7713,(R u1 Z827 1)⟩,⟨Z2032,(R (R Z5173 u84 84) u112 112),Z2032,Z2032⟩,⟨Z2875,(R (R Z5680 u100 100) u112 112),Z2875,Z2875⟩,⟨Z3837,Z6900,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4172 u84 84),Z7154,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z4910 u14 14) u84 84) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2260,(R (R Z5284 u22 22) u107 107),Z2260,Z2260⟩,⟨Z3254,Z5783,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z427 65),(R Z4508 u100 100),(R Z7357 u28 28),(R u65 Z427 65)⟩,⟨(R u93 Z1594 93),(R (R Z5010 u14 14) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u57 Z2512 57),(R Z5485 u91 91),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,(R Z5858 u114 114),Z3503,Z3503⟩⟩,⟨⟨Z693,Z4715,Z7581,Z693⟩,⟨(R u4 Z1836 4),(R (R (R Z5118 u32 32) u84 84) u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2761,(R Z5631 u32 32),Z2761,Z2761⟩,⟨Z3716,(R Z6454 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4836 u32 32) u76 76),(R Z7744 u28 28),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z5189 u84 84),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨Z2917,(R (R Z5697 u100 100) u114 114),Z2917,Z2917⟩,⟨Z3881,(R Z6961 u28 28),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3903 u84 84),Z6977,(R u1 Z5 1)⟩,⟨Z921,(R (R (R Z4842 u76 76) u100 100) u112 112),(R Z7749 u28 28),Z921⟩,⟨(R u57 Z2093 57),(R (R (R Z5211 u22 22) u91 91) u102 102),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2928 u128 128),(R Z5702 u100 100),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4194 u22 22) u91 91),Z7163,(R Z269 u14 14)⟩,⟨(R u71 Z1171 71),(R (R (R Z4915 u14 14) u84 84) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z5289 u22 22),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z5790 u107 107) u114 114),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z440,(R Z4535 u102 102),Z7400,Z440⟩,⟨Z1640,(R Z5018 u14 14),Z1640,Z1640⟩,⟨(R u57 Z2522 57),(R (R Z5491 u91 91) u112 112),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3519,Z5864,Z3519,Z3519⟩⟩,⟨⟨(R Z703 u94 94),Z4730,(R Z7590 u28 28),(R Z703 u94 94)⟩,⟨Z1894,(R (R Z5126 u32 32) u84 84),Z1894,Z1894⟩,⟨(R Z2770 u125 125),(R (R Z5636 u32 32) u112 112),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3733,Z6506,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4016 u76 76) u107 107),Z7027,(R u65 Z26 65)⟩,⟨(R u4 Z973 4),(R (R Z4859 u76 76) u107 107),Z7787,(R u4 Z973 4)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R (R Z5240 u22 22) u32 32) u112 112),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),(R (R Z5724 u102 102) u107 107),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4319 u32 32) u91 91),(R Z7213 u52 52),(R u71 Z318 71)⟩,⟨Z1224,(R (R Z4935 u14 14) u22 22),Z1224,Z1224⟩,⟨Z2332,(R Z5309 u22 22),Z2332,Z2332⟩,⟨Z3339,(R Z5809 u107 107),Z3339,Z3339⟩⟩,⟨⟨Z499,Z4586,(R Z7472 u52 52),Z499⟩,⟨(R u65 Z1695 65),(R (R Z5042 u14 14) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u52 52),(R Z5507 u91 91),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3575,Z6078,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4750 u14 14) u76 76),(R Z7616 u52 52),(R u71 Z740 71)⟩,⟨(R Z1946 u46 46),(R (R Z5144 u84 84) u102 102),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2836,(R (R Z5653 u100 100) u102 102),Z2836,Z2836⟩,⟨Z3776,(R Z6622 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4063 u14 14) u91 91),Z7082,(R u1 Z42 1)⟩,⟨Z1103,(R Z4880 u76 76),Z7818,Z1103⟩,⟨Z2196,(R (R Z5256 u22 22) u100 100),Z2196,Z2196⟩,⟨(R u57 Z3034 57),(R Z5744 u102 102),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z4422 u32 32) u100 100),Z7261,(R u7 (R u4 Z335 4) 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z4982 u14 14) u32 32) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2407,(R (R Z5449 u91 91) u100 100),Z2407,Z2407⟩,⟨Z3385,(R Z5827 u114 114),Z3385,Z3385⟩⟩,⟨⟨Z553,Z4630,(R Z7523 u28 28),Z553⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z5061 u22 22) u84 84) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2661,(R (R (R Z5601 u32 32) u102 102) u112 112),Z2661,Z2661⟩,⟨Z3647,Z6206,Z3647,Z3647⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4775 u22 22) u76 76) u107 107),(R Z7691 u28 28),(R Z805 u76 76)⟩,⟨(R u71 Z2010 71),(R (R Z5161 u84 84) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2860,(R Z5669 u100 100),Z2860,Z2860⟩,⟨Z3823,Z6889,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4118 u14 14),(R Z7129 u28 28),(R u4 Z161 4)⟩,⟨(R u7 Z1132 7),(R Z4897 u76 76),Z7847,(R u7 Z1132 7)⟩,⟨Z2249,(R Z5273 u22 22),Z2249,Z2249⟩,⟨(R Z3120 u128 128),Z5766,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4480 u100 100) u107 107),(R Z7288 u52 52),(R Z386 u68 68)⟩,⟨Z1553,(R (R Z4998 u14 14) u100 100),Z1553,Z1553⟩,⟨Z2459,(R Z5471 u91 91),Z2459,Z2459⟩,⟨Z3446,(R Z5845 u112 112),Z3446,Z3446⟩⟩,⟨⟨(R u93 Z635 93),(R Z4675 u114 114),Z7554,(R u93 Z635 93)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R (R Z5093 u84 84) u91 91) u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R Z5618 u32 32) u107 107) u112 112),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3690,Z6398,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4811 u76 76) u91 91),Z7724,(R u65 Z849 65)⟩,⟨Z2046,(R (R Z5178 u84 84) u114 114),Z2046,Z2046⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5685 u100 100),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z3858,Z6920,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3975 u14 14) u76 76),(R Z6993 u28 28),(R u1 Z13 1)⟩,⟨Z935,(R (R Z4846 u76 76) u100 100),(R Z7754 u28 28),Z935⟩,⟨(R u121 Z2115 121),(R (R (R Z5215 u22 22) u91 91) u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2941 57),(R Z5706 u100 100),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4211 u22 22) u102 102),Z7185,(R Z295 u102 102)⟩,⟨Z1182,(R (R Z4920 u14 14) u84 84),Z1182,Z1182⟩,⟨Z2295,(R (R Z5293 u22 22) u112 112),Z2295,Z2295⟩,⟨Z3317,(R Z5795 u107 107),Z3317,Z3317⟩⟩,⟨⟨(R u26 Z456 26),(R Z4548 u102 102),(R Z7413 u28 28),(R u26 Z456 26)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R (R Z5023 u14 14) u107 107) u114 114),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),(R (R Z5495 u91 91) u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,Z5869,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4734 u14 14) u22 22) u76 76),(R Z7594 u28 28),(R u7 Z710 7)⟩,⟨Z1909,(R (R (R Z5131 u84 84) u100 100) u112 112),Z1909,Z1909⟩,⟨(R u126 Z2813 126),(R (R Z5641 u32 32) u114 114),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3739,(R Z6534 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4023 u76 76) u112 112),Z7040,(R u65 Z30 65)⟩,⟨Z1023,(R Z4864 u76 76),Z7799,Z1023⟩,⟨Z2167,(R (R Z5244 u22 22) u32 32),Z2167,Z2167⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5729 u102 102),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4334 u91 91) u107 107),Z7223,(R u71 Z322 71)⟩,⟨Z1232,(R (R (R Z4955 u14 14) u91 91) u102 102),Z1232,Z1232⟩,⟨(R Z2344 u125 125),(R (R Z5433 u32 32) u91 91),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3353,(R Z5814 u107 107),Z3353,Z3353⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4595 u107 107) u112 112),(R Z7481 u52 52),(R Z514 u3 3)⟩,⟨(R u65 Z1703 65),(R (R Z5046 u14 14) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,(R (R (R Z5589 u32 32) u100 100) u107 107),Z2642,Z2642⟩,⟨Z3609,Z6098,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4757 u76 76) u84 84) u102 102),(R Z7625 u52 52),(R u71 Z748 71)⟩,⟨Z1977,(R (R Z5148 u84 84) u107 107),Z1977,Z1977⟩,⟨Z2842,(R (R (R Z5657 u100 100) u102 102) u114 114),Z2842,Z2842⟩,⟨Z3783,(R Z6646 u52 52),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4078 u14 14) u102 102),Z7088,(R u65 Z67 65)⟩,⟨Z1109,(R (R Z4884 u76 76) u112 112),(R Z7825 u52 52),Z1109⟩,⟨Z2204,(R (R Z5260 u22 22) u102 102),Z2204,Z2204⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z5749 u102 102),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4435 u32 32) u107 107),Z7268,(R u7 (R u4 Z339 4) 7)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z4986 u14 14) u32 32),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2413,(R (R Z5453 u91 91) u100 100),Z2413,Z2413⟩,⟨Z3413,Z5832,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z561 4),Z4646,(R Z7528 u28 28),(R u4 Z561 4)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R Z5065 u22 22) u84 84),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨Z2665,(R (R Z5606 u32 32) u102 102),Z2665,Z2665⟩,⟨Z3656,(R Z6254 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z4780 u22 22) u76 76),(R Z7696 u28 28),(R (R Z809 u76 76) u112 112)⟩,⟨(R u71 Z2018 71),(R (R Z5165 u84 84) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2865,(R (R (R Z5673 u100 100) u107 107) u112 112),Z2865,Z2865⟩,⟨Z3827,Z6893,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R (R Z4142 u84 84) u100 100),(R Z7134 u28 28),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u7 Z1141 7),(R Z4901 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2253,(R (R Z5277 u22 22) u107 107),Z2253,Z2253⟩,⟨(R u126 Z3207 126),(R Z5774 u114 114),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4492 u100 100) u114 114),(R Z7322 u28 28),(R u1 Z398 1)⟩,⟨(R Z1578 u32 32),(R (R Z5002 u14 14) u102 102),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R (R Z5475 u91 91) u107 107) u114 114),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3470,(R Z5849 u112 112),Z3470,Z3470⟩⟩,⟨⟨Z679,(R Z4691 u114 114),(R Z7559 u52 52),Z679⟩,⟨(R u4 Z1822 4),(R (R Z5097 u84 84) u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2745 u61 61),(R (R Z5623 u32 32) u107 107),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3696,Z6418,Z3696,Z3696⟩⟩,⟨⟨Z859,(R (R (R Z4829 u32 32) u76 76) u107 107),(R Z7734 u28 28),Z859⟩,⟨Z2053,(R (R Z5182 u84 84) u114 114),Z2053,Z2053⟩,⟨Z2905,(R (R Z5689 u100 100) u112 112),Z2905,Z2905⟩,⟨Z3862,Z6927,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3990 u76 76) u91 91),Z7003,(R u1 Z17 1)⟩,⟨(R Z943 u3 3),(R (R (R Z4850 u76 76) u102 102) u107 107),(R Z7763 u28 28),(R Z943 u3 3)⟩,⟨(R u121 Z2128 121),(R (R Z5219 u22 22) u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5711 u102 102) u114 114),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4227 u22 22) u112 112),Z7197,(R u7 Z304 7)⟩,⟨(R Z1205 u22 22),(R (R (R Z4926 u14 14) u22 22) u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5298 u22 22) u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3323,(R (R Z5799 u107 107) u112 112),Z3323,Z3323⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4558,(R Z7445 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R u1 Z1663 1),(R (R Z5029 u14 14) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5499 u91 91),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3563,Z6030,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4740 u14 14) u76 76) u102 102),Z7605,(R u7 Z719 7)⟩,⟨(R Z1921 u102 102),(R (R Z5136 u84 84) u100 100),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2827,(R Z5645 u32 32),Z2827,Z2827⟩,⟨Z3757,(R Z6554 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4038 u76 76),Z7049,(R u65 Z34 65)⟩,⟨(R Z1049 u29 29),(R (R (R Z4870 u76 76) u107 107) u114 114),(R Z7806 u52 52),(R Z1049 u29 29)⟩,⟨Z2177,(R (R Z5248 u22 22) u100 100),Z2177,Z2177⟩,⟨(R u57 Z3020 57),(R (R Z5734 u102 102) u112 112),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4343 u91 91) u112 112),Z7244,(R u71 Z327 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z4961 u14 14) u91 91),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2380 126),(R (R Z5441 u32 32) u91 91),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3372,(R Z5818 u112 112),Z3372,Z3372⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4606 u107 107),Z7497,(R (R Z540 u76 76) u91 91)⟩,⟨Z1723,(R Z5051 u14 14),Z1723,Z1723⟩,⟨Z2646,(R (R Z5593 u32 32) u100 100),Z2646,Z2646⟩,⟨Z3620,Z6142,Z3620,Z3620⟩⟩,⟨⟨Z765,(R (R (R Z4762 u76 76) u84 84) u114 114),(R Z7632 u52 52),Z765⟩,⟨(R u7 Z1987 7),(R Z5153 u84 84),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2851,(R (R Z5661 u100 100) u102 102),Z2851,Z2851⟩,⟨Z3789,Z6686,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4086 u14 14) u107 107),(R Z7097 u28 28),(R u65 Z71 65)⟩,⟨Z1118,(R (R Z4889 u76 76) u114 114),Z7831,Z1118⟩,⟨Z2213,(R (R Z5264 u22 22) u102 102),Z2213,Z2213⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5754 u107 107) u112 112),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4451 u32 32),(R Z7276 u52 52),(R u7 Z343 7)⟩,⟨(R u93 Z1485 93),(R (R Z4990 u14 14) u32 32),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2441,(R (R Z5459 u91 91) u102 102),Z2441,Z2441⟩,⟨Z3425,Z5837,Z3425,Z3425⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4654 u112 112),Z7541,(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1787 u3 3),(R (R Z5069 u22 22) u84 84),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R Z5610 u32 32) u112 112),(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,⟨Z3668,Z6318,Z3668,Z3668⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4801 u76 76) u91 91) u100 100),Z7708,(R u1 Z817 1)⟩,⟨(R u71 Z2023 71),(R Z5170 u84 84),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2872,(R (R Z5677 u100 100) u107 107),Z2872,Z2872⟩,⟨Z3831,Z6897,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4158 u84 84),Z7147,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z4906 u14 14) u84 84) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2257,(R (R Z5281 u22 22) u107 107),Z2257,Z2257⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z5778 u114 114),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4503 u100 100),Z7349,(R u65 Z421 65)⟩,⟨(R u93 Z1583 93),(R (R Z5007 u14 14) u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5481 u91 91) u112 112),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3498,(R Z5855 u114 114),Z3498,Z3498⟩⟩,⟨⟨Z687,Z4704,(R Z7566 u52 52),Z687⟩,⟨Z1829,(R (R (R Z5115 u32 32) u84 84) u100 100),Z1829,Z1829⟩,⟨Z2755,(R Z5628 u32 32),Z2755,Z2755⟩,⟨Z3712,Z6434,Z3712,Z3712⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z4833 u32 32) u76 76),(R Z7741 u28 28),(R u26 Z884 26)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5186 u84 84),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2911,(R (R Z5694 u100 100) u114 114),Z2911,Z2911⟩,⟨Z3868,Z6955,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4006 u76 76) u102 102),Z7019,(R u65 Z21 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4854 u76 76) u102 102),(R (R Z7768 u28 28) u52 52),(R (R Z967 u84 84) u91 91)⟩,⟨Z2151,(R (R (R Z5236 u22 22) u32 32) u102 102),Z2151,Z2151⟩,⟨(R u121 Z2953 121),(R Z5716 u102 102),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4243 u22 22),Z7204,(R u7 Z314 7)⟩,⟨Z1212,(R (R (R Z4931 u14 14) u22 22) u114 114),Z1212,Z1212⟩,⟨Z2322,(R Z5303 u22 22),Z2322,Z2322⟩,⟨Z3328,(R (R Z5804 u107 107) u114 114),Z3328,Z3328⟩⟩,⟨⟨(R Z491 u90 90),Z4570,Z7456,(R Z491 u90 90)⟩,⟨(R u1 Z1678 1),(R (R Z5037 u14 14) u112 112),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5503 u91 91),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3569,Z6058,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4745 u14 14) u76 76) u114 114),(R Z7610 u52 52),(R u7 Z725 7)⟩,⟨Z1928,(R (R Z5140 u84 84) u102 102),Z1928,Z1928⟩,⟨Z2831,(R Z5649 u32 32),Z2831,Z2831⟩,⟨Z3761,Z6602,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4046 u76 76),(R Z7072 u28 28),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1056,(R (R Z4874 u76 76) u107 107),Z7811,Z1056⟩,⟨Z2186,(R (R (R Z5252 u22 22) u100 100) u114 114),Z2186,Z2186⟩,⟨(R u57 Z3030 57),(R (R Z5739 u102 102) u114 114),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4358 u91 91),(R Z7253 u28 28),(R u71 Z331 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z4965 u14 14) u91 91),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2401,(R (R (R Z5445 u91 91) u100 100) u107 107),Z2401,Z2401⟩,⟨Z3378,(R Z5823 u114 114),Z3378,Z3378⟩⟩,⟨⟨Z547,(R Z4619 u107 107),Z7515,Z547⟩,⟨Z1731,(R Z5055 u14 14),Z1731,Z1731⟩,⟨Z2655,(R (R Z5597 u32 32) u100 100),Z2655,Z2655⟩,⟨Z3641,Z6182,Z3641,Z3641⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z4767 u76 76) u84 84),Z7668,(R (R Z782 u14 14) u32 32)⟩,⟨(R u7 Z1995 7),(R (R Z5157 u84 84) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2855,(R (R Z5665 u100 100) u112 112),Z2855,Z2855⟩,⟨Z3806,Z6885,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4099 u14 14) u114 114),(R Z7105 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z4893 u76 76) u114 114),Z7837,(R Z1126 u94 94)⟩,⟨Z2245,(R Z5269 u22 22),Z2245,Z2245⟩,⟨Z3107,(R Z5761 u112 112),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z364 71),(R Z4467 u32 32),Z7284,(R u71 Z364 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z4994 u14 14) u100 100),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R Z2450 u107 107) u112 112),(R (R Z5464 u91 91) u107 107),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3439,(R (R Z5841 u112 112) u114 114),Z3439,Z3439⟩⟩,⟨⟨(R u93 Z628 93),(R Z4667 u112 112),Z7547,(R u93 Z628 93)⟩,⟨Z1803,(R (R (R Z5089 u32 32) u84 84) u91 91),Z1803,Z1803⟩,⟨Z2719,(R Z5614 u32 32),Z2719,Z2719⟩,⟨Z3674,Z6370,Z3674,Z3674⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4806 u76 76) u91 91) u112 112),Z7714,(R u65 Z840 65)⟩,⟨Z2033,(R (R Z5174 u84 84) u112 112),Z2033,Z2033⟩,⟨Z2876,(R (R Z5681 u100 100) u114 114),Z2876,Z2876⟩,⟨Z3839,Z6909,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4176 u84 84),Z7155,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z4911 u14 14) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2261,(R (R Z5285 u22 22) u112 112),Z2261,Z2261⟩,⟨Z3255,Z5784,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z428 65),(R Z4510 u100 100),Z7367,(R u65 Z428 65)⟩,⟨(R u93 Z1595 93),(R (R Z5011 u14 14) u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u57 Z2515 57),(R Z5486 u91 91),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3505,(R Z5859 u114 114),Z3505,Z3505⟩⟩,⟨⟨Z696,Z4716,Z7584,Z696⟩,⟨(R Z1839 u52 52),(R (R Z5119 u32 32) u84 84),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2764,(R (R (R Z5632 u32 32) u112 112) u114 114),Z2764,Z2764⟩,⟨Z3718,Z6462,Z3718,Z3718⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R Z4838 u76 76) u100 100) u102 102),(R Z7745 u28 28),(R (R Z915 u90 90) u114 114)⟩,⟨Z2083,(R Z5190 u84 84),Z2083,Z2083⟩,⟨Z2920,(R Z5698 u100 100),Z2920,Z2920⟩,⟨Z3882,Z6968,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3939 u107 107),Z6979,(R u1 Z6 1)⟩,⟨Z922,(R (R (R Z4843 u76 76) u100 100) u114 114),(R Z7750 u28 28),Z922⟩,⟨(R u57 Z2095 57),(R (R Z5212 u22 22) u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2930 u128 128),(R Z5703 u100 100),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4195 u22 22) u91 91),(R Z7165 u52 52),(R Z270 u22 22)⟩,⟨(R u71 Z1172 71),(R (R Z4917 u14 14) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z5290 u22 22),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z5791 u107 107),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u26 Z443 26),(R Z4539 u102 102),Z7407,(R u26 Z443 26)⟩,⟨Z1649,(R Z5019 u14 14),Z1649,Z1649⟩,⟨(R u57 Z2524 57),(R (R Z5492 u91 91) u112 112),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3521,Z5865,Z3521,Z3521⟩⟩,⟨⟨(R Z704 u94 94),Z4731,(R Z7591 u28 28),(R Z704 u94 94)⟩,⟨Z1895,(R (R (R Z5127 u84 84) u100 100) u102 102),Z1895,Z1895⟩,⟨(R Z2771 u125 125),(R (R Z5637 u32 32) u112 112),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3735,Z6514,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4018 u76 76),(R Z7029 u52 52),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),(R (R Z4861 u76 76) u112 112),(R Z7789 u52 52),(R u4 Z976 4)⟩,⟨Z2163,(R (R (R Z5241 u22 22) u32 32) u114 114),Z2163,Z2163⟩,⟨(R u121 Z2962 121),(R (R Z5725 u102 102) u112 112),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4322 u91 91) u100 100),Z7216,(R u71 Z319 71)⟩,⟨Z1228,(R (R Z4936 u14 14) u22 22),Z1228,Z1228⟩,⟨Z2334,(R Z5310 u22 22),Z2334,Z2334⟩,⟨Z3341,(R Z5810 u107 107),Z3341,Z3341⟩⟩,⟨⟨Z500,(R Z4590 u107 107),Z7475,Z500⟩,⟨(R u65 Z1698 65),(R (R Z5043 u14 14) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),(R Z5508 u91 91),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3579,Z6082,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4751 u22 22) u76 76) u84 84),Z7620,(R u71 Z742 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5145 u84 84) u102 102),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2838,(R (R (R Z5654 u100 100) u102 102) u107 107),Z2838,Z2838⟩,⟨Z3778,Z6626,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4070 u14 14) u32 32),Z7084,(R u1 Z44 1)⟩,⟨Z1105,(R Z4881 u76 76),Z7820,Z1105⟩,⟨Z2198,(R (R Z5257 u22 22) u100 100),Z2198,Z2198⟩,⟨(R u121 Z3045 121),(R Z5745 u102 102),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4423 u32 32) u100 100),Z7262,(R u7 Z336 7)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z4983 u14 14) u32 32),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2408,(R (R Z5450 u91 91) u100 100),Z2408,Z2408⟩,⟨Z3386,Z5828,Z3386,Z3386⟩⟩,⟨⟨(R u4 Z555 4),Z4631,(R Z7524 u28 28),(R u4 Z555 4)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z5062 u22 22) u84 84) u102 102),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2662,(R (R (R Z5602 u32 32) u102 102) u114 114),Z2662,Z2662⟩,⟨Z3649,Z6214,Z3649,Z3649⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z4776 u22 22) u76 76),(R Z7692 u28 28),(R (R Z806 u76 76) u112 112)⟩,⟨(R u71 Z2012 71),(R (R Z5162 u84 84) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2862,(R Z5670 u100 100),Z2862,Z2862⟩,⟨Z3824,Z6890,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R (R Z4130 u84 84) u91 91),(R Z7130 u28 28),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u7 Z1135 7),(R Z4898 u76 76),(R Z7848 u52 52),(R u7 Z1135 7)⟩,⟨Z2250,(R Z5274 u22 22),Z2250,Z2250⟩,⟨(R Z3123 u128 128),(R (R Z5768 u112 112) u114 114),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z387,(R Z4482 u100 100),(R Z7290 u52 52),Z387⟩,⟨Z1571,(R (R Z4999 u14 14) u100 100),Z1571,Z1571⟩,⟨Z2461,(R Z5472 u91 91),Z2461,Z2461⟩,⟨Z3447,(R Z5846 u112 112),Z3447,Z3447⟩⟩,⟨⟨(R u93 Z641 93),(R Z4679 u114 114),(R Z7555 u52 52),(R u93 Z641 93)⟩,⟨(R Z1817 u107 107),(R (R Z5094 u84 84) u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R (R Z5619 u32 32) u107 107) u114 114),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3691,Z6402,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4812 u76 76) u91 91),(R Z7725 u52 52),(R u65 Z851 65)⟩,⟨Z2047,(R (R Z5179 u84 84) u114 114),Z2047,Z2047⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5686 u100 100),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z3859,Z6924,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3978 u76 76) u84 84),(R Z6995 u28 28),(R u1 Z14 1)⟩,⟨(R Z938 u3 3),(R (R Z4847 u76 76) u100 100),(R Z7759 u28 28),(R Z938 u3 3)⟩,⟨(R u121 Z2117 121),(R (R (R Z5216 u22 22) u91 91) u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2945 57),(R Z5707 u100 100),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4215 u22 22),Z7188,(R Z296 u102 102)⟩,⟨Z1189,(R (R (R Z4922 u14 14) u22 22) u91 91),Z1189,Z1189⟩,⟨Z2306,(R (R Z5294 u22 22) u112 112),Z2306,Z2306⟩,⟨Z3318,(R (R (R Z5796 u107 107) u112 112) u114 114),Z3318,Z3318⟩⟩,⟨⟨(R Z462 u14 14),(R Z4551 u102 102),Z7418,(R Z462 u14 14)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5024 u14 14) u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2550 121),(R (R Z5496 u91 91) u114 114),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3546,Z5870,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4736 u14 14) u76 76) u91 91),(R (R Z7595 u28 28) u52 52),(R u7 Z713 7)⟩,⟨Z1914,(R (R (R Z5132 u84 84) u100 100) u114 114),Z1914,Z1914⟩,⟨(R (R Z2821 u102 102) u114 114),(R (R Z5642 u32 32) u114 114),(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,⟨Z3753,(R Z6538 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4026 u76 76) u114 114),(R Z7043 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z4866 u76 76),Z7800,(R (R Z1044 u22 22) u29 29)⟩,⟨Z2171,(R (R Z5245 u22 22) u32 32),Z2171,Z2171⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z5730 u102 102),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4338 u91 91),Z7224,(R u71 Z324 71)⟩,⟨(R Z1233 u84 84),(R (R (R Z4957 u14 14) u91 91) u107 107),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2345 u125 125),(R (R (R Z5434 u32 32) u91 91) u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3355,(R Z5815 u107 107),Z3355,Z3355⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4598 u107 107) u114 114),Z7483,(R Z515 u3 3)⟩,⟨(R u65 Z1704 65),(R Z5047 u14 14),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,(R (R Z5590 u32 32) u100 100),Z2643,Z2643⟩,⟨Z3610,Z6118,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4758 u76 76) u84 84),Z7626,(R u71 Z749 71)⟩,⟨(R u7 Z1981 7),(R Z5149 u84 84),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2847,(R (R Z5658 u100 100) u102 102),Z2847,Z2847⟩,⟨Z3784,Z6654,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4079 u14 14) u102 102),Z7090,(R u65 Z68 65)⟩,⟨Z1112,(R (R Z4886 u76 76) u112 112),Z7826,Z1112⟩,⟨Z2207,(R (R (R Z5261 u22 22) u102 102) u112 112),Z2207,Z2207⟩,⟨Z3071,(R Z5750 u102 102),Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4439 u32 32),(R Z7270 u52 52),(R u7 (R u4 Z340 4) 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z4987 u14 14) u32 32),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2423,(R (R Z5454 u91 91) u102 102),Z2423,Z2423⟩,⟨Z3415,Z5833,Z3415,Z3415⟩⟩,⟨⟨(R u4 Z564 4),Z4647,(R (R Z7529 u28 28) u52 52),(R u4 Z564 4)⟩,⟨Z1765,(R (R (R Z5066 u22 22) u84 84) u112 112),Z1765,Z1765⟩,⟨Z2697,(R (R Z5607 u32 32) u102 102),Z2697,Z2697⟩,⟨Z3658,Z6270,Z3658,Z3658⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4781 u22 22) u76 76),Z7701,(R (R Z810 u76 76) u112 112)⟩,⟨(R u71 Z2019 71),(R (R Z5166 u84 84) u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2866,(R (R (R Z5674 u100 100) u107 107) u114 114),Z2866,Z2866⟩,⟨Z3828,Z6894,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4147 u84 84) u102 102),(R (R Z7135 u28 28) u52 52),Z194⟩,⟨(R u7 Z1143 7),(R Z4902 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,(R (R (R Z5278 u22 22) u107 107) u112 112),Z2254,Z2254⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z5775 u114 114),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4495 u100 100),Z7337,(R u1 Z402 1)⟩,⟨(R Z1579 u29 29),(R (R (R Z5003 u14 14) u102 102) u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5476 u91 91) u107 107),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3471,(R Z5850 u112 112),Z3471,Z3471⟩⟩,⟨⟨Z680,Z4695,Z7561,Z680⟩,⟨Z1823,(R (R Z5098 u84 84) u91 91),Z1823,Z1823⟩,⟨Z2746,(R (R Z5624 u32 32) u107 107),Z2746,Z2746⟩,⟨Z3707,Z6422,Z3707,Z3707⟩⟩,⟨⟨Z864,(R (R Z4830 u32 32) u76 76),(R Z7736 u28 28),Z864⟩,⟨Z2055,(R Z5183 u84 84),Z2055,Z2055⟩,⟨Z2907,(R (R Z5690 u100 100) u112 112),Z2907,Z2907⟩,⟨Z3863,Z6934,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z3998 u32 32) u76 76),Z7005,(R (R u1 Z18 1) u3 3)⟩,⟨Z956,(R (R Z4851 u76 76) u102 102),(R (R Z7764 u28 28) u52 52),Z956⟩,⟨(R Z2131 u107 107),(R (R Z5220 u22 22) u91 91),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2949 121),(R Z5712 u102 102),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4231 u22 22) u114 114),Z7198,(R u7 Z305 7)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z4927 u14 14) u22 22),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5299 u22 22) u114 114),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3325,(R (R Z5800 u107 107) u112 112),Z3325,Z3325⟩⟩,⟨⟨(R Z488 u76 76),Z4559,(R Z7448 u28 28),(R Z488 u76 76)⟩,⟨(R u1 Z1666 1),(R Z5032 u14 14),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5500 u91 91),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3564,Z6038,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4741 u14 14) u76 76),Z7607,(R u7 Z720 7)⟩,⟨(R Z1922 u102 102),(R (R Z5137 u84 84) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2828,(R Z5646 u32 32),Z2828,Z2828⟩,⟨Z3758,(R Z6558 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z35,(R Z4042 u76 76),Z7050,Z35⟩,⟨Z1050,(R (R Z4871 u76 76) u107 107),Z7808,Z1050⟩,⟨Z2180,(R (R (R Z5249 u22 22) u100 100) u107 107),Z2180,Z2180⟩,⟨(R u57 Z3021 57),(R (R Z5736 u102 102) u112 112),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4350 u91 91),(R Z7249 u28 28),(R u71 Z328 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z4962 u14 14) u91 91),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 Z2384 126),(R (R Z5442 u32 32) u91 91),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3373,(R Z5819 u112 112),Z3373,Z3373⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4607 u107 107),(R Z7499 u52 52),(R (R Z541 u76 76) u107 107)⟩,⟨Z1724,(R Z5052 u14 14),Z1724,Z1724⟩,⟨Z2647,(R (R Z5594 u32 32) u100 100),Z2647,Z2647⟩,⟨Z3632,Z6150,Z3632,Z3632⟩⟩,⟨⟨Z776,(R (R Z4764 u76 76) u84 84),(R Z7633 u28 28),Z776⟩,⟨(R u7 Z1990 7),(R Z5154 u84 84),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2852,(R (R Z5662 u100 100) u102 102),Z2852,Z2852⟩,⟨Z3801,(R Z6694 u52 52),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4087 u14 14) u107 107),Z7100,(R Z87 u68 68)⟩,⟨Z1121,(R (R Z4890 u76 76) u114 114),(R Z7832 u52 52),Z1121⟩,⟨Z2242,(R (R Z5266 u22 22) u102 102),Z2242,Z2242⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5755 u107 107) u114 114),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4455 u32 32),Z7278,(R u7 Z344 7)⟩,⟨(R u93 Z1487 93),(R (R (R Z4991 u14 14) u100 100) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2443,(R (R Z5460 u91 91) u102 102),Z2443,Z2443⟩,⟨Z3427,(R (R Z5838 u112 112) u114 114),Z3427,Z3427⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z4655 u112 112),Z7542,(R (R Z623 u14 14) u29 29)⟩,⟨(R Z1788 u3 3),(R (R Z5070 u22 22) u84 84),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R Z5611 u32 32) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,⟨Z3670,Z6350,Z3670,Z3670⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4802 u76 76) u91 91) u102 102),Z7709,(R u1 Z823 1)⟩,⟨Z2024,(R Z5171 u84 84),Z2024,Z2024⟩,⟨Z2873,(R (R Z5678 u100 100) u107 107),Z2873,Z2873⟩,⟨Z3833,Z6898,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4162 u84 84) u112 112),Z7148,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z4908 u14 14) u32 32) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2258,(R (R Z5282 u22 22) u107 107),Z2258,Z2258⟩,⟨(R (R Z3233 u61 61) u64 64),Z5781,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4504 u100 100),(R Z7354 u28 28),(R u65 Z422 65)⟩,⟨Z1588,(R (R Z5008 u14 14) u102 102),Z1588,Z1588⟩,⟨Z2507,(R (R Z5482 u91 91) u114 114),Z2507,Z2507⟩,⟨Z3500,(R Z5856 u114 114),Z3500,Z3500⟩⟩,⟨⟨Z689,Z4707,(R Z7568 u28 28),Z689⟩,⟨(R u4 Z1831 4),(R (R (R Z5116 u32 32) u84 84) u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2757,(R Z5629 u32 32),Z2757,Z2757⟩,⟨Z3713,Z6438,Z3713,Z3713⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4834 u32 32) u76 76),(R Z7742 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5187 u84 84),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2914,(R (R Z5695 u100 100) u114 114),Z2914,Z2914⟩,⟨Z3875,Z6956,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4007 u76 76) u102 102),Z7022,(R u65 Z22 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4855 u76 76) u102 102),Z7772,(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5237 u22 22) u32 32),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),(R (R Z5721 u102 102) u107 107),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4247 u22 22),(R Z7205 u28 28),(R u7 Z315 7)⟩,⟨Z1217,(R (R Z4932 u14 14) u22 22),Z1217,Z1217⟩,⟨Z2323,(R Z5305 u22 22),Z2323,Z2323⟩,⟨Z3333,(R (R Z5805 u107 107) u114 114),Z3333,Z3333⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4571,Z7464,(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1689 65),(R (R Z5038 u14 14) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z5504 u91 91),Z2613,Z2613⟩,⟨Z3570,(R Z6062 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4746 u14 14) u76 76),Z7613,(R u71 Z733 71)⟩,⟨Z1931,(R (R (R Z5141 u84 84) u102 102) u112 112),Z1931,Z1931⟩,⟨Z2832,(R Z5650 u32 32),Z2832,Z2832⟩,⟨Z3762,Z6606,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4051 u14 14) u84 84),Z7077,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u93 Z1058 93),(R (R Z4875 u76 76) u107 107),(R Z7813 u52 52),(R u93 Z1058 93)⟩,⟨Z2187,(R (R Z5253 u22 22) u100 100),Z2187,Z2187⟩,⟨(R u57 Z3031 57),(R (R Z5740 u102 102) u114 114),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4360 u91 91),(R Z7254 u28 28),(R u71 Z332 71)⟩,⟨Z1358,(R (R (R Z4979 u14 14) u32 32) u100 100),Z1358,Z1358⟩,⟨Z2402,(R (R Z5446 u91 91) u100 100),Z2402,Z2402⟩,⟨Z3380,(R Z5824 u114 114),Z3380,Z3380⟩⟩,⟨⟨(R u4 Z548 4),(R Z4623 u112 112),Z7518,(R u4 Z548 4)⟩,⟨Z1734,(R Z5056 u14 14),Z1734,Z1734⟩,⟨Z2658,(R (R Z5598 u32 32) u102 102),Z2658,Z2658⟩,⟨Z3642,Z6190,Z3642,Z3642⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4771 u22 22) u32 32) u76 76),(R Z7671 u52 52),(R Z783 u32 32)⟩,⟨(R u7 Z1996 7),(R (R (R Z5158 u84 84) u107 107) u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2856,(R (R Z5666 u100 100) u114 114),Z2856,Z2856⟩,⟨Z3808,Z6886,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4103 u14 14),Z7114,(R u4 Z155 4)⟩,⟨(R Z1127 u94 94),(R Z4894 u76 76),Z7843,(R Z1127 u94 94)⟩,⟨Z2246,(R (R Z5270 u22 22) u112 112),Z2246,Z2246⟩,⟨Z3117,(R Z5762 u114 114),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4470 u100 100) u102 102),(R Z7285 u52 52),(R u71 Z368 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z4995 u14 14) u100 100) u112 112),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2451 u112 112),(R (R Z5467 u91 91) u114 114),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3441,(R (R Z5842 u112 112) u114 114),Z3441,Z3441⟩⟩,⟨⟨Z629,(R Z4668 u112 112),Z7548,Z629⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R (R Z5090 u84 84) u91 91) u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2731,(R Z5615 u32 32),Z2731,Z2731⟩,⟨Z3675,Z6374,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4807 u76 76) u91 91) u114 114),(R Z7716 u52 52),(R u65 Z843 65)⟩,⟨Z2041,(R (R Z5175 u84 84) u112 112),Z2041,Z2041⟩,⟨Z2877,(R Z5682 u100 100),Z2877,Z2877⟩,⟨Z3840,Z6911,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4180 u84 84),(R Z7156 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z4912 u14 14) u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2262,(R (R Z5286 u22 22) u114 114),Z2262,Z2262⟩,⟨Z3256,Z5785,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4518 u102 102) u107 107),(R Z7375 u52 52),(R u65 Z430 65)⟩,⟨(R Z1604 u91 91),(R (R Z5015 u14 14) u114 114),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u57 Z2516 57),(R (R (R Z5488 u91 91) u112 112) u114 114),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3506,(R Z5860 u114 114),Z3506,Z3506⟩⟩,⟨⟨(R Z699 u94 94),Z4719,(R Z7586 u52 52),(R Z699 u94 94)⟩,⟨Z1871,(R (R Z5123 u32 32) u84 84),Z1871,Z1871⟩,⟨(R Z2766 u125 125),(R (R Z5633 u32 32) u112 112),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3719,Z6474,Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4839 u76 76) u100 100),(R (R Z7746 u28 28) u52 52),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u57 Z2086 57),(R Z5191 u84 84),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2923,(R Z5699 u100 100),Z2923,Z2923⟩,⟨Z3883,(R Z6969 u52 52),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3947 u112 112),Z6981,(R u1 Z7 1)⟩,⟨Z924,(R (R Z4844 u76 76) u100 100),(R Z7751 u28 28),Z924⟩,⟨(R u57 Z2097 57),(R (R (R Z5213 u22 22) u91 91) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2939 57),(R Z5704 u100 100),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z287,(R (R Z4203 u22 22) u32 32),Z7167,Z287⟩,⟨(R u71 Z1174 71),(R (R Z4918 u14 14) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R Z5291 u22 22),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z5793 u107 107),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4543 u102 102),(R Z7409 u52 52),(R u26 Z450 26)⟩,⟨(R Z1653 u94 94),(R Z5020 u14 14),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2544 121),(R (R Z5493 u91 91) u112 112),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3524,Z5866,Z3524,Z3524⟩⟩,⟨⟨Z705,Z4732,(R Z7592 u28 28),Z705⟩,⟨Z1897,(R (R Z5128 u84 84) u100 100),Z1897,Z1897⟩,⟨(R u126 Z2800 126),(R (R Z5638 u32 32) u114 114),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3737,Z6518,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4019 u76 76),Z7035,(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R (R Z4862 u76 76) u114 114),Z7790,(R u4 Z982 4)⟩,⟨Z2164,(R (R Z5242 u22 22) u32 32),Z2164,Z2164⟩,⟨(R u121 Z2963 121),(R (R Z5726 u102 102) u114 114),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4326 u91 91) u102 102),(R Z7217 u28 28),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z4953 u14 14) u32 32) u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2336,(R Z5312 u22 22),Z2336,Z2336⟩,⟨Z3351,(R Z5811 u107 107),Z3351,Z3351⟩⟩,⟨⟨Z503,(R Z4591 u107 107),Z7476,Z503⟩,⟨(R u65 Z1700 65),(R (R Z5044 u14 14) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2637 u52 52),(R (R (R Z5587 u32 32) u100 100) u102 102),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3606,Z6090,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4755 u32 32) u76 76) u84 84),Z7623,(R u71 Z745 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5146 u84 84) u102 102),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2839,(R (R Z5655 u100 100) u102 102),Z2839,Z2839⟩,⟨Z3780,Z6634,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4071 u14 14) u32 32),(R Z7085 u28 28),(R u1 Z45 1)⟩,⟨Z1106,(R Z4882 u76 76),Z7823,Z1106⟩,⟨Z2200,(R (R Z5258 u22 22) u102 102),Z2200,Z2200⟩,⟨(R u121 Z3046 121),(R Z5747 u102 102),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4427 u32 32) u102 102),Z7266,(R u7 Z337 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z4984 u14 14) u32 32) u112 112),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2409,(R (R Z5451 u91 91) u100 100),Z2409,Z2409⟩,⟨Z3388,Z5830,Z3388,Z3388⟩⟩,⟨⟨(R u4 Z557 4),Z4635,(R Z7526 u28 28),(R u4 Z557 4)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5063 u22 22) u84 84),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2663,(R (R Z5603 u32 32) u102 102),Z2663,Z2663⟩,⟨Z3651,Z6230,Z3651,Z3651⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R (R Z4777 u22 22) u76 76) u112 112),(R Z7693 u28 28),(R (R Z807 u76 76) u112 112)⟩,⟨(R u71 Z2013 71),(R (R Z5163 u84 84) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2863,(R Z5671 u100 100),Z2863,Z2863⟩,⟨Z3825,(R Z6891 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R (R Z4131 u84 84) u91 91),(R Z7132 u28 28),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u7 Z1137 7),(R Z4899 u76 76),(R Z7849 u52 52),(R u7 Z1137 7)⟩,⟨Z2251,(R Z5275 u22 22),Z2251,Z2251⟩,⟨(R u126 Z3204 126),(R Z5770 u112 112),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4486 u100 100) u112 112),Z7295,(R u1 Z389 1)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5000 u14 14) u100 100),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2463,(R (R Z5473 u91 91) u107 107),Z2463,Z2463⟩,⟨Z3449,(R Z5847 u112 112),Z3449,Z3449⟩⟩,⟨⟨(R u93 Z644 93),(R Z4683 u114 114),Z7557,(R u93 Z644 93)⟩,⟨Z1819,(R (R (R Z5095 u84 84) u91 91) u112 112),Z1819,Z1819⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z5621 u32 32) u107 107),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3692,Z6406,Z3692,Z3692⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4826 u32 32) u76 76) u100 100),Z7727,(R u65 Z853 65)⟩,⟨Z2050,(R (R Z5180 u84 84) u114 114),Z2050,Z2050⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R (R Z5687 u100 100) u112 112) u114 114),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z3860,Z6925,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3980 u76 76) u84 84),(R Z6996 u28 28),(R u1 Z15 1)⟩,⟨(R Z940 u3 3),(R (R Z4848 u76 76) u100 100),(R Z7760 u28 28),(R Z940 u3 3)⟩,⟨(R u121 Z2119 121),(R (R Z5217 u22 22) u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2946 57),(R Z5709 u102 102),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4220 u22 22) u107 107),(R Z7192 u28 28),(R Z297 u102 102)⟩,⟨Z1201,(R (R (R Z4924 u14 14) u22 22) u32 32),Z1201,Z1201⟩,⟨Z2310,(R (R Z5296 u22 22) u112 112),Z2310,Z2310⟩,⟨Z3319,(R (R Z5797 u107 107) u112 112),Z3319,Z3319⟩⟩,⟨⟨Z473,(R Z4554 u107 107),Z7419,Z473⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5025 u14 14) u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2551 121),(R (R Z5497 u91 91) u114 114),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3547,Z5871,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4738 u14 14) u32 32) u76 76),(R Z7596 u28 28),(R u7 Z714 7)⟩,⟨(R Z1919 u102 102),(R (R Z5134 u84 84) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2825,(R Z5643 u32 32),Z2825,Z2825⟩,⟨Z3754,(R Z6546 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4030 u76 76),Z7046,(R u65 Z32 65)⟩,⟨(R Z1046 u22 22),(R (R Z4868 u76 76) u107 107),(R Z7801 u52 52),(R Z1046 u22 22)⟩,⟨Z2173,(R (R Z5246 u22 22) u32 32),Z2173,Z2173⟩,⟨Z3018,(R (R (R Z5732 u102 102) u112 112) u114 114),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z325 71),(R Z4339 u91 91),Z7234,(R u71 Z325 71)⟩,⟨Z1235,(R (R (R Z4959 u14 14) u91 91) u112 112),Z1235,Z1235⟩,⟨(R Z2346 u125 125),(R (R (R Z5437 u32 32) u91 91) u114 114),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3357,(R Z5816 u107 107),Z3357,Z3357⟩⟩,⟨⟨(R Z518 u3 3),(R Z4602 u107 107),(R Z7491 u28 28),(R Z518 u3 3)⟩,⟨Z1706,(R Z5049 u14 14),Z1706,Z1706⟩,⟨Z2644,(R (R (R Z5591 u32 32) u100 100) u112 112),Z2644,Z2644⟩,⟨Z3611,Z6126,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4760 u76 76) u84 84),Z7627,(R u71 Z751 71)⟩,⟨(R u7 Z1984 7),(R (R Z5150 u84 84) u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2848,(R (R Z5659 u100 100) u102 102),Z2848,Z2848⟩,⟨Z3786,Z6674,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4082 u14 14),Z7091,(R u65 Z69 65)⟩,⟨Z1114,(R (R Z4887 u76 76) u112 112),Z7827,Z1114⟩,⟨Z2210,(R (R (R Z5262 u22 22) u102 102) u114 114),Z2210,Z2210⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z5752 u102 102),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4443 u32 32) u112 112),Z7273,(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z4988 u14 14) u32 32),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2425,(R (R (R Z5457 u91 91) u102 102) u112 112),Z2425,Z2425⟩,⟨Z3422,Z5835,Z3422,Z3422⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4650 u112 112) u114 114),Z7535,(R Z569 u28 28)⟩,⟨Z1773,(R (R (R Z5067 u22 22) u84 84) u114 114),Z1773,Z1773⟩,⟨(R (R Z2713 u100 100) u114 114),(R (R Z5608 u32 32) u107 107),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3661,Z6294,Z3661,Z3661⟩⟩,⟨⟨Z811,(R (R Z4782 u22 22) u76 76),Z7705,Z811⟩,⟨(R u71 Z2021 71),(R Z5167 u84 84),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2868,(R (R Z5675 u100 100) u107 107),Z2868,Z2868⟩,⟨Z3829,Z6895,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4150 u84 84),Z7141,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R Z4903 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2255,(R (R (R Z5279 u22 22) u107 107) u114 114),Z2255,Z2255⟩,⟨Z3211,(R Z5776 u114 114),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z415 65),(R Z4500 u100 100),Z7338,(R u65 Z415 65)⟩,⟨(R u93 Z1581 93),(R (R (R Z5005 u14 14) u102 102) u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5478 u91 91) u107 107),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3472,(R Z5851 u112 112),Z3472,Z3472⟩⟩,⟨⟨Z682,Z4699,Z7563,Z682⟩,⟨(R u4 Z1825 4),(R (R Z5099 u84 84) u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2748,(R (R Z5625 u32 32) u112 112),Z2748,Z2748⟩,⟨Z3708,Z6426,Z3708,Z3708⟩⟩,⟨⟨(R u26 Z873 26),(R (R (R Z4831 u32 32) u76 76) u112 112),(R Z7737 u28 28),(R u26 Z873 26)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z5184 u84 84),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z2908,(R (R Z5691 u100 100) u112 112),Z2908,Z2908⟩,⟨Z3864,Z6940,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4002 u76 76) u100 100),Z7011,(R u65 Z19 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z4852 u76 76) u102 102) u112 112),(R Z7765 u28 28),(R (R Z964 u84 84) u91 91)⟩,⟨Z2136,(R (R Z5221 u22 22) u91 91),Z2136,Z2136⟩,⟨(R u121 Z2951 121),(R Z5713 u102 102),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4235 u22 22),(R Z7200 u52 52),(R u7 Z306 7)⟩,⟨(R Z1207 u32 32),(R (R (R Z4928 u14 14) u22 22) u107 107),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5301 u22 22) u114 114),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3326,(R (R Z5801 u107 107) u112 112),Z3326,Z3326⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4562 u112 112),(R Z7449 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨(R u1 Z1672 1),(R Z5035 u14 14),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5501 u91 91),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3566,Z6042,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4742 u14 14) u76 76) u107 107),Z7608,(R u7 Z722 7)⟩,⟨Z1923,(R (R Z5138 u84 84) u102 102),Z1923,Z1923⟩,⟨Z2829,(R Z5647 u32 32),Z2829,Z2829⟩,⟨Z3759,(R (R Z6562 u28 28) u52 52),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4043 u76 76),(R Z7051 u52 52),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u93 Z1051 93),(R (R Z4872 u76 76) u107 107),Z7809,(R u93 Z1051 93)⟩,⟨Z2183,(R (R Z5250 u22 22) u100 100),Z2183,Z2183⟩,⟨(R u57 Z3022 57),(R (R Z5737 u102 102) u112 112),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4351 u91 91),(R Z7250 u28 28),(R u71 Z329 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z4963 u14 14) u91 91),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R u126 Z2393 126),(R (R (R Z5443 u91 91) u100 100) u102 102),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3375,(R Z5820 u112 112),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4614 u107 107),Z7508,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1726,(R Z5053 u14 14),Z1726,Z1726⟩,⟨Z2648,(R (R Z5595 u32 32) u100 100),Z2648,Z2648⟩,⟨Z3633,(R Z6162 u52 52),Z3633,Z3633⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4765 u76 76) u84 84),Z7639,(R (R Z779 u14 14) u32 32)⟩,⟨(R u7 Z1992 7),(R Z5155 u84 84),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2853,(R (R Z5663 u100 100) u107 107),Z2853,Z2853⟩,⟨Z3803,(R Z6710 u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4091 u14 14),Z7102,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z4891 u76 76) u114 114),Z7834,(R Z1123 u94 94)⟩,⟨Z2243,(R (R Z5267 u22 22) u102 102),Z2243,Z2243⟩,⟨Z3105,(R Z5756 u107 107),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z362 71),(R Z4459 u32 32),Z7279,(R u71 Z362 71)⟩,⟨(R u93 Z1490 93),(R (R Z4992 u14 14) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2448 u107 107) u112 112),(R (R Z5461 u91 91) u102 102),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3428,(R (R Z5839 u112 112) u114 114),Z3428,Z3428⟩⟩,⟨⟨(R Z625 u29 29),(R Z4656 u112 112),Z7543,(R Z625 u29 29)⟩,⟨(R Z1790 u3 3),(R (R Z5071 u22 22) u84 84),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z5612 u32 32),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3671,Z6358,Z3671,Z3671⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4803 u76 76) u91 91),(R Z7710 u52 52),(R u1 Z825 1)⟩,⟨Z2030,(R (R (R Z5172 u84 84) u112 112) u114 114),Z2030,Z2030⟩,⟨Z2874,(R (R Z5679 u100 100) u107 107),Z2874,Z2874⟩,⟨Z3835,(R Z6899 u52 52),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4163 u84 84) u112 112),Z7153,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z4909 u14 14) u84 84) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2259,(R (R Z5283 u22 22) u107 107),Z2259,Z2259⟩,⟨(R (R Z3234 u61 61) u64 64),Z5782,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4506 u100 100),(R Z7355 u28 28),(R u65 Z424 65)⟩,⟨Z1589,(R (R Z5009 u14 14) u102 102),Z1589,Z1589⟩,⟨(R u57 Z2509 57),(R Z5484 u91 91),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,(R Z5857 u114 114),Z3501,Z3501⟩⟩,⟨⟨Z691,Z4711,(R Z7578 u28 28),Z691⟩,⟨(R u4 Z1833 4),(R (R Z5117 u32 32) u84 84),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2758,(R Z5630 u32 32),Z2758,Z2758⟩,⟨Z3715,(R Z6442 u52 52),Z3715,Z3715⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4835 u32 32) u76 76),(R Z7743 u28 28),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5188 u84 84),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z2916,(R (R Z5696 u100 100) u114 114),Z2916,Z2916⟩,⟨Z3880,(R Z6957 u52 52),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4011 u76 76),Z7024,(R u65 Z23 65)⟩,⟨(R Z969 u91 91),(R (R Z4856 u76 76) u102 102),Z7778,(R Z969 u91 91)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R (R Z5238 u22 22) u32 32) u107 107),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),(R (R Z5722 u102 102) u107 107),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4251 u22 22),Z7211,(R u7 Z316 7)⟩,⟨Z1222,(R (R Z4933 u14 14) u22 22),Z1222,Z1222⟩,⟨Z2325,(R Z5306 u22 22),Z2325,Z2325⟩,⟨Z3335,(R (R Z5806 u107 107) u114 114),Z3335,Z3335⟩⟩,⟨⟨Z493,Z4575,(R Z7466 u52 52),Z493⟩,⟨(R u65 Z1692 65),(R (R Z5040 u14 14) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2629,(R Z5505 u91 91),Z2629,Z2629⟩,⟨Z3572,Z6070,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4747 u14 14) u76 76),Z7614,(R u71 Z736 71)⟩,⟨Z1937,(R (R (R Z5142 u84 84) u102 102) u114 114),Z1937,Z1937⟩,⟨Z2833,(R Z5651 u32 32),Z2833,Z2833⟩,⟨Z3763,Z6610,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4055 u14 14) u22 22),Z7078,(R u1 Z40 1)⟩,⟨(R u93 Z1067 93),(R (R Z4876 u76 76) u112 112),Z7814,(R u93 Z1067 93)⟩,⟨Z2188,(R (R Z5254 u22 22) u100 100),Z2188,Z2188⟩,⟨(R u57 Z3032 57),(R (R Z5741 u102 102) u114 114),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4362 u91 91),(R (R Z7255 u28 28) u52 52),(R u71 Z333 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z4980 u14 14) u32 32) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2404,(R (R (R Z5447 u91 91) u100 100) u112 112),Z2404,Z2404⟩,⟨Z3382,(R Z5825 u114 114),Z3382,Z3382⟩⟩,⟨⟨Z550,(R Z4627 u114 114),(R Z7520 u52 52),Z550⟩,⟨Z1735,(R (R (R Z5058 u22 22) u84 84) u91 91),Z1735,Z1735⟩,⟨Z2659,(R (R (R Z5599 u32 32) u102 102) u107 107),Z2659,Z2659⟩,⟨Z3644,(R Z6194 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z787,(R (R (R Z4772 u22 22) u76 76) u100 100),(R Z7680 u52 52),Z787⟩,⟨(R u7 Z1997 7),(R (R (R Z5159 u84 84) u107 107) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2857,(R Z5667 u100 100),Z2857,Z2857⟩,⟨Z3818,Z6887,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4107 u14 14),(R Z7118 u28 28),(R u4 Z156 4)⟩,⟨(R Z1128 u94 94),(R Z4895 u76 76),(R Z7844 u52 52),(R Z1128 u94 94)⟩,⟨Z2247,(R (R Z5271 u22 22) u114 114),Z2247,Z2247⟩,⟨(R Z3118 u128 128),Z5764,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4474 u100 100),Z7286,(R u71 Z369 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R Z4996 u14 14) u100 100) u114 114),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z5468 u91 91),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3443,(R Z5843 u112 112),Z3443,Z3443⟩⟩,⟨⟨(R u93 Z631 93),(R Z4670 u112 112),Z7549,(R u93 Z631 93)⟩,⟨(R Z1814 u100 100),(R (R (R Z5091 u84 84) u91 91) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2735,(R Z5616 u32 32),Z2735,Z2735⟩,⟨Z3677,Z6382,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4808 u76 76) u91 91),Z7720,(R u65 Z845 65)⟩,⟨Z2042,(R (R Z5176 u84 84) u112 112),Z2042,Z2042⟩,⟨Z2878,(R Z5683 u100 100),Z2878,Z2878⟩,⟨Z3841,Z6912,Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z247,(R Z4182 u84 84),Z7158,Z247⟩,⟨(R u71 Z1167 71),(R (R Z4913 u14 14) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R Z5287 u22 22),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3257,Z5786,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z431 65),(R Z4523 u102 102),(R Z7390 u52 52),(R u65 Z431 65)⟩,⟨Z1637,(R Z5016 u14 14),Z1637,Z1637⟩,⟨(R u57 Z2518 57),(R (R Z5489 u91 91) u112 112),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3515,(R Z5861 u114 114),Z3515,Z3515⟩⟩,⟨⟨(R Z701 u94 94),Z4723,(R Z7588 u28 28),(R Z701 u94 94)⟩,⟨Z1879,(R (R Z5124 u32 32) u84 84),Z1879,Z1879⟩,⟨(R Z2767 u125 125),(R (R Z5634 u32 32) u112 112),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3722,Z6490,Z3722,Z3722⟩⟩,⟨⟨Z917,(R (R (R Z4840 u76 76) u100 100) u107 107),(R Z7747 u28 28),Z917⟩,⟨(R u57 Z2089 57),(R (R (R Z5209 u22 22) u32 32) u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2925 u128 128),(R Z5700 u100 100),(R Z2925 u128 128),(R Z2925 u128 128)⟩,⟨Z3884,Z6973,Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37360 ok37360)
