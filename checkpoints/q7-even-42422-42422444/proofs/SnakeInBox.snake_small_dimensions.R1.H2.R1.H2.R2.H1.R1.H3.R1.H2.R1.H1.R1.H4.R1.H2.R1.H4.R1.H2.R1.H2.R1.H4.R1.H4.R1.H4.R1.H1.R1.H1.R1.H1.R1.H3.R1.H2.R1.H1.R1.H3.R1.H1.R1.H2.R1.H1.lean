import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s28785 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 9329000500) (lf 111063023042582) (lf 548869)) (node (lf 1026915284114751620) (lf 12885426216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 102261695660090) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 1130525563669954602) (lf 2023651) (lf 2023651))) (node (node (lf 42334217805837) (lf 14228185172) (lf 8781623046772594769956) (lf 42334217805837)) (node (lf 3959873587) (lf 7084387488397454164012) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530389) (lf 8486511192379956658252) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326221) (lf 828743704423596040) (lf 3326221) (lf 3326221))) (node (node (lf 117108525670547) (lf 9150359765465805717532) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911309487) (lf 1008908577555300404) (lf 105015911309487) (lf 105015911309487)) (node (lf 1826911) (lf 9150612004428334268512) (lf 1826911) (lf 1826911)) (node (lf 3490133) (lf 101164465176588) (lf 3490133) (lf 3490133))) (node (node (lf 990879889489035404) (lf 1035913683048022044) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14430101703) (lf 837769593363054646) (lf 14430101703) (lf 14430101703)) (node (lf 56631493189671) (lf 16845537300) (lf 56631493189671) (lf 56631493189671)) (node (lf 837755301658050588) (lf 8191093040436098662420) (lf 837755301658050588) (lf 837755301658050588)))) (node (node (node (lf 1597579) (lf 1035927978913873974) (lf 90170288537626) (lf 1597579)) (node (lf 1035923583015338118) (lf 1117009263874179112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8781650092566125297862) (lf 954868681233039424) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147447) (lf 16443490398) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 737291) (lf 12349423658) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 864785693569187884) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641372183) (lf 117661971955796) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195173) (lf 6051225685288554807304) (lf 3195173) (lf 3195173))) (node (node (lf 5972877333) (lf 7084369465202851627036) (lf 5972877333) (lf 5972877333)) (node (lf 1597507) (lf 1116998268757737524) (lf 1597507) (lf 1597507)) (node (lf 122609909481630) (lf 16107044970) (lf 122609909481630) (lf 122609909481630)) (node (lf 3408225) (lf 7674566187574735667212) (lf 3408225) (lf 3408225))) (node (node (lf 1318945) (lf 131951865233436) (lf 1318945) (lf 1318945)) (node (lf 1712265) (lf 8412670160794827784246) (lf 1712265) (lf 1712265)) (node (lf 1974501) (lf 134704670638102) (lf 1974501) (lf 1974501)) (node (lf 112159246352424) (lf 972878684514615316) (lf 112159246352424) (lf 112159246352424)))) (node (node (node (lf 11074084997) (lf 12482723851) (lf 8781397864592202580000) (lf 11074084997)) (node (lf 837765199746654346) (lf 1117018059967332392) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16174948557) (lf 8486511185782886891584) (lf 16174948557) (lf 16174948557)) (node (lf 16712130777) (lf 1103500668712976446) (lf 16712130777) (lf 16712130777))) (node (node (lf 1187857) (lf 15435874315) (lf 130856380121176) (lf 1187857)) (node (lf 16644571321) (lf 1035922479141044268) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769431) (lf 1080980466318524500) (lf 66526963769431) (lf 66526963769431)) (node (lf 3408183) (lf 7969732104954111623176) (lf 3408183) (lf 3408183))) (node (node (lf 50031738707987) (lf 8412553052910864777244) (lf 50031738707987) (lf 50031738707987)) (node (lf 55530505150531) (lf 1117009263874179124) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709890896033) (lf 134702523547656) (lf 123709890896033) (lf 123709890896033)) (node (lf 3441003) (lf 738671705165316116) (lf 3441003) (lf 3441003))) (node (node (lf 1008911880453079184) (lf 117653515960360) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 927853687049044106) (lf 8855446061760190873654) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 1130507970812559392) (lf 1957999) (lf 1957999)) (node (lf 918828887084204043) (lf 972865486348091414) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 1630343) (lf 1026932874287022156) (lf 828753601907441700) (lf 1630343)) (node (lf 1433647) (lf 1026915279751774252) (lf 1433647) (lf 1433647)) (node (lf 5839151171) (lf 8265096220299510841420) (lf 5839151171) (lf 5839151171)) (node (lf 3252619) (lf 1130534362313244752) (lf 3252619) (lf 3252619))) (node (node (lf 1812127763) (lf 1035913683047612444) (lf 1812127763) (lf 1812127763)) (node (lf 532509) (lf 837769590141796404) (lf 532509) (lf 532509)) (node (lf 16711885013) (lf 126458199326806) (lf 16711885013) (lf 16711885013)) (node (lf 3293511) (lf 7674728314962298044424) (lf 3293511) (lf 3293511))) (node (node (lf 1946378261) (lf 8486421093999130017820) (lf 1946378261) (lf 1946378261)) (node (lf 13758931077) (lf 1117015860944044084) (lf 13758931077) (lf 13758931077)) (node (lf 15369789635) (lf 16442818572) (lf 15369789635) (lf 15369789635)) (node (lf 3424633) (lf 6051252713483388846100) (lf 3424633) (lf 3424633))) (node (node (lf 1351717) (lf 954865381221548072) (lf 1351717) (lf 1351717)) (node (lf 121509793849541) (lf 864793390150582330) (lf 121509793849541) (lf 121509793849541)) (node (lf 24696987728) (lf 16443031590) (lf 24696987728) (lf 24696987728)) (node (lf 116553870114827) (lf 891803990382395414) (lf 116553870114827) (lf 116553870114827))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105972) (lf 909834881834975254) (lf 77978150488493595035746308)) (node (lf 56627600613411) (lf 1008918473160097832) (lf 56627600613411) (lf 56627600613411)) (node (lf 7449731143) (lf 125356808634426) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 16443228222) (lf 2056403) (lf 2056403))) (node (node (lf 95118293082253) (lf 1026938371845161046) (lf 108862791794726) (lf 95118293082253)) (node (lf 12282388643) (lf 8264979109117012951084) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 125358016593996) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260687) (lf 720650709317632008) (lf 3260687) (lf 3260687))) (node (node (lf 116558702747794) (lf 864776894657495068) (lf 116558702747794) (lf 116558702747794)) (node (lf 864796144299262110) (lf 1080966172666970164) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690001999) (lf 126458870415456) (lf 53332690001999) (lf 53332690001999)) (node (lf 3424599) (lf 6125012663782550487052) (lf 3424599) (lf 3424599))) (node (node (lf 2080595991) (lf 8412724189696705167388) (lf 2080595991) (lf 2080595991)) (node (lf 14564253893) (lf 8265006136212335362102) (lf 14564253893) (lf 14564253893)) (node (lf 13208400238163494748198) (lf 137999446966294) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 85767946993675) (lf 7231871355800711905300) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 7158066364012550996100) (lf 12214919222) (lf 972878684917268506) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 1035945568885194792) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192721) (lf 8265105220901695832128) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130791) (lf 134703329247300) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433745) (lf 1035951068658057312) (lf 12752191550) (lf 1433745)) (node (lf 855785096552530086) (lf 8412634126500250615852) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610110881991) (lf 8412724220483030745172) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227943) (lf 828750301493461000) (lf 3227943) (lf 3227943))) (node (node (lf 2214764553) (lf 819740900128636956) (lf 2214764553) (lf 2214764553)) (node (lf 6644359235) (lf 1008918473160097844) (lf 6644359235) (lf 6644359235)) (node (lf 53332689952801) (lf 1130484879457419272) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375461) (lf 7969732107153134878732) (lf 3375461) (lf 3375461))) (node (node (lf 6509830161) (lf 864785690750451752) (lf 6509830161) (lf 6509830161)) (node (lf 50033081294923) (lf 9150539923744552026166) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076604459) (lf 1130491477735243802) (lf 61030076604459) (lf 61030076604459)) (node (lf 123154362794024) (lf 8191246162823429537812) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 13221601413) (lf 105559156588555) (lf 114359947362336) (lf 13221601413)) (node (lf 3020251173) (lf 136347495776296) (lf 3020251173) (lf 3020251173)) (node (lf 132505178579089) (lf 1026926275271098432) (lf 132505178579089) (lf 132505178579089)) (node (lf 1121531563521802424) (lf 1130534361507938372) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214731785) (lf 1138794) (lf 972886383511928902) (lf 2214731785)) (node (lf 34638576050203) (lf 9150593961442522431532) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288981) (lf 136353669906516) (lf 6510288981) (lf 6510288981)) (node (lf 3211583) (lf 8191102041038283653128) (lf 3211583) (lf 3211583))) (node (node (lf 102815008792731) (lf 9150422815860589019164) (lf 102815008792731) (lf 102815008792731)) (node (lf 55531042021381) (lf 1026938369496236084) (lf 55531042021381) (lf 55531042021381)) (node (lf 1013431976714698912) (lf 1130512367248523272) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309935) (lf 101165002047508) (lf 3309935) (lf 3309935))) (node (node (lf 2885984291) (lf 7113965608) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 125356540198966) (lf 1679437) (lf 1679437)) (node (lf 61030076833871) (lf 16443015204) (lf 61030076833871) (lf 61030076833871)) (node (lf 94565113888779) (lf 765702099425329174) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 9740061023700435124228) (lf 13691347020) (lf 108862657576996) (lf 9740061023700435124228)) (node (lf 4228243495) (lf 1116987273641361452) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 9150539935839179931724) (lf 14295916739) (lf 14295916739)) (node (lf 3350935) (lf 5903588682303826657288) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 774704901304713244) (lf 14161240211) (lf 14161240211)) (node (lf 11658630516849915559964) (lf 963870381587218484) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 50033349713947) (lf 136353804124246) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391821) (lf 7969903241739952013320) (lf 3391821) (lf 3391821))) (node (node (lf 88521223397517) (lf 954848888949997596) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377247941) (lf 1117018059967332404) (lf 125908377247941) (lf 125908377247941)) (node (lf 1035953273856082082) (lf 1130512367516958732) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539321) (lf 7231844334202947633172) (lf 3539321) (lf 3539321))) (node (node (lf 55528357437477) (lf 102261695397928) (lf 55528357437477) (lf 55528357437477)) (node (lf 130306155323533) (lf 7896125300132025040954) (lf 130306155323533) (lf 130306155323533)) (node (lf 974931) (lf 1130514568285077542) (lf 974931) (lf 974931)) (node (lf 117657073008692) (lf 1071947978161569814) (lf 117657073008692) (lf 117657073008692))))) (node (node (node (node (lf 1335429) (lf 918834388602028086) (lf 972891874627551254) (lf 1335429)) (node (lf 56628540137507) (lf 1117004865827602472) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966989007) (lf 131953878499386) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 16443293766) (lf 1728691) (lf 1728691))) (node (node (lf 112710479093893) (lf 1117010364392734806) (lf 7305766428382346068006) (lf 112710479093893)) (node (lf 3557072917) (lf 8855274919476792344620) (lf 3557072917) (lf 3557072917)) (node (lf 9002984002601856041108) (lf 13691076684) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3408153) (lf 9126985736) (lf 3408153) (lf 3408153))) (node (node (lf 3691175955) (lf 1008892084880834588) (lf 3691175955) (lf 3691175955)) (node (lf 4362592289) (lf 954868679756480564) (lf 4362592289) (lf 4362592289)) (node (lf 12913148743045081579550) (lf 136354475212896) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3391835) (lf 7674539165976971395084) (lf 3391835) (lf 3391835))) (node (node (lf 6375858207) (lf 8486529180390187106332) (lf 6375858207) (lf 6375858207)) (node (lf 1777863) (lf 8855301946572114755638) (lf 1777863) (lf 1777863)) (node (lf 16040911015) (lf 2007062) (lf 16040911015) (lf 16040911015)) (node (lf 94560953106443) (lf 8191102047635353419796) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 2483101701) (lf 954865381221548043) (lf 7305649331493499338784) (lf 2483101701)) (node (lf 58827831877675) (lf 123151745499176) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396716473473078771728) (lf 8855401031261475225664) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577781943) (lf 134704671424600) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 1035953267681312868) (lf 14497022040) (lf 1695883)) (node (lf 1107989974287311014) (lf 8855392013067104190508) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108007568621101266) (lf 9150593983432754987092) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3195179) (lf 7969714090555602108424) (lf 3195179) (lf 3195179))) (node (node (lf 1261025489326342152) (lf 819740901202378780) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 13624729795) (lf 1117004865827602484) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401054597152) (lf 1103469878763061256) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3506533) (lf 118756651761676) (lf 3506533) (lf 3506533))) (node (node (lf 123708011454623) (lf 1035922479140667432) (lf 123708011454623) (lf 123708011454623)) (node (lf 58829979623499) (lf 8855401025763917086774) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630361895557480490) (lf 1130512368456482842) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 126452897726504) (lf 8191327227616722354196) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 7231862348606289805445) (lf 105560230330375) (lf 909828290536620064) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 819749693805723692) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353681) (lf 1035933474525855808) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007277) (lf 1130534361642156102) (lf 2007277) (lf 2007277))) (node (node (lf 10805715085) (lf 774704900767809564) (lf 972888582535184458) (lf 10805715085)) (node (lf 1126004372998013082) (lf 8855464070661142249516) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709622509781) (lf 8412724221582542372950) (lf 123709622509781) (lf 123709622509781)) (node (lf 3547567) (lf 12349145096) (lf 3547567) (lf 3547567))) (node (node (lf 711654513434574986) (lf 8265006121918684200988) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13758931139) (lf 14362001460) (lf 13758931139) (lf 13758931139)) (node (lf 6913040483) (lf 1130484879725854732) (lf 6913040483) (lf 6913040483)) (node (lf 3482023) (lf 1071938082556788756) (lf 3482023) (lf 3482023))) (node (node (lf 12013838499) (lf 864791188308672552) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 12214681654) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957436235950) (lf 1103490771363348516) (lf 131957436235950) (lf 131957436235950)) (node (lf 100064618266676) (lf 891802890870751254) (lf 100064618266676) (lf 100064618266676)))) (node (node (node (lf 221195) (lf 1026937272333533268) (lf 999900283352629284) (lf 221195)) (node (lf 12819226795) (lf 7527091331768779194412) (lf 12819226795) (lf 12819226795)) (node (lf 963886882651390098) (lf 8486466156383682871372) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3178761) (lf 7231754255613330292744) (lf 3178761) (lf 3178761))) (node (node (lf 5704425491) (lf 7822194192156302082076) (lf 5704425491) (lf 5704425491)) (node (lf 96111964126363120197550110) (lf 1035927976698888244) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1558295504352788506) (lf 15301640282) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178833) (lf 6124985642184786214924) (lf 3178833) (lf 3178833))) (node (node (lf 88521223348365) (lf 8855392004271011168284) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412670172895966150788) (lf 136347495776308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603336999258325028) (lf 1130534357749841932) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3383707) (lf 6125057704176870785044) (lf 3383707) (lf 3383707))) (node (node (lf 88253503491431971867082756) (lf 954868679756480552) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707854109071898132620) (lf 954865381624414266) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 679987) (lf 1130534359494672422) (lf 679987) (lf 679987)) (node (lf 123154362794036) (lf 13153894422) (lf 123154362794036) (lf 123154362794036))))) (node (node (node (node (lf 1335431) (lf 100064618561590) (lf 7231844337501482516506) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 1008922871206674472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040714443) (lf 112163071557696) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 16443375696) (lf 2007253) (lf 2007253))) (node (node (lf 7526974222789667537028) (lf 9060565082) (lf 7969885243834116915238) (lf 7526974222789667537028)) (node (lf 11437512784544503578662) (lf 7896071249239915102252) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232775721031) (lf 8265105231896812109908) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244315) (lf 972852292208476168) (lf 3244315) (lf 3244315))) (node (node (lf 5838921751) (lf 1080949679992504348) (lf 5838921751) (lf 5838921751)) (node (lf 12953567416) (lf 1026926274868150324) (lf 12953567416) (lf 12953567416)) (node (lf 1008928926440472734) (lf 131956697071716) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244383) (lf 828750301761896460) (lf 3244383) (lf 3244383))) (node (node (lf 12819095707) (lf 8855473069064303984668) (lf 12819095707) (lf 12819095707)) (node (lf 1777861) (lf 8486421108292781178934) (lf 1777861) (lf 1777861)) (node (lf 16175128805) (lf 138001460477974) (lf 16175128805) (lf 16175128805)) (node (lf 102263641554984) (lf 122055723565076) (lf 102263641554984) (lf 102263641554984)))) (node (node (node (lf 4630683653) (lf 1026922978950807610) (lf 91270202834976) (lf 4630683653)) (node (lf 102816082665643) (lf 1035951066443415592) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101206735) (lf 1080969471202115648) (lf 15101206735) (lf 15101206735)) (node (lf 206716307161176) (lf 138004682702958) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1433759) (lf 15301640199) (lf 122059079008326) (lf 1433759)) (node (lf 136352328261814) (lf 8412679162496524402732) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777753) (lf 125358553464916) (lf 1777753) (lf 1777753)) (node (lf 3473717) (lf 828752500516749320) (lf 3473717) (lf 3473717))) (node (node (lf 1269787) (lf 7527109337371195686940) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 1026937269984591924) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179345) (lf 1130494775062216712) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424615) (lf 936849886958714892) (lf 3424615) (lf 3424615))) (node (node (lf 123708011454609) (lf 102258474123304) (lf 123708011454609) (lf 123708011454609)) (node (lf 99740291233317385788735498) (lf 12214550582) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676941) (lf 1130496975696117792) (lf 15906676941) (lf 15906676941)) (node (lf 94567060111404) (lf 747685501624123414) (lf 94567060111404) (lf 94567060111404)))) (node (node (node (lf 319495) (lf 954875276826345479) (lf 7969876233336327274528) (lf 319495)) (node (lf 129753983303844) (lf 954857684640104492) (lf 129753983303844) (lf 129753983303844)) (node (lf 6107603027) (lf 9150666030031676768320) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 1130525565817438282) (lf 3162371) (lf 3162371))) (node (node (lf 14027071633) (lf 954848888546983964) (lf 999917876880851032) (lf 14027071633)) (node (lf 483373) (lf 1116987273641803820) (lf 483373) (lf 483373)) (node (lf 136904298930391) (lf 9150611998930776129622) (lf 136904298930391) (lf 136904298930391)) (node (lf 3342661) (lf 882806691161735176) (lf 3342661) (lf 3342661))) (node (node (lf 1286173) (lf 8855301932278463594524) (lf 1286173) (lf 1286173)) (node (lf 125907840311491) (lf 737332) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181492323) (lf 1103472078054785036) (lf 7181492323) (lf 7181492323)) (node (lf 3506547) (lf 7231817312605183361044) (lf 3506547) (lf 3506547))) (node (node (lf 15235080355) (lf 1035927976698888232) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920055308) (lf 7822284280641524072506) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131407076245678) (lf 1103503965503078436) (lf 131407076245678) (lf 131407076245678)) (node (lf 105557411659783) (lf 999889283538255894) (lf 105557411659783) (lf 105557411659783)))) (node (node (node (lf 1269899) (lf 116555346771979) (lf 8191246171619522560036) (lf 1269899)) (node (lf 16040583343) (lf 8412535047308448284716) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522515988) (lf 112157300310092) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326217) (lf 5903624711100845686792) (lf 3326217) (lf 3326217))) (node (node (lf 5704491029) (lf 8412490002516081475612) (lf 5704491029) (lf 5704491029)) (node (lf 106115691405487) (lf 864793387331960884) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832804045) (lf 16107044954) (lf 14832804045) (lf 14832804045)) (node (lf 3375445) (lf 7453151215494289850380) (lf 3375445) (lf 3375445))) (node (node (lf 720662262378037388) (lf 8265105201110486532124) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736546106338197510) (lf 16643981364) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676901) (lf 1103472078591655956) (lf 15906676901) (lf 15906676901)) (node (lf 774704906874748956) (lf 7305649324896429572116) (lf 774704906874748956) (lf 774704906874748956))) (node (node (lf 94569074278532) (lf 1026926274868150312) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 8412679170193105797178) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 1130512369530224682) (lf 2007267) (lf 2007267)) (node (lf 125353654517812) (lf 14898937878) (lf 125353654517812) (lf 125353654517812)))))) (node (node (node (node (node (lf 286739) (lf 131950724382772) (lf 114361557975062) (lf 286739)) (node (lf 125355869642884) (lf 954875276826345512) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989323) (lf 12482986042) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 1130534359763107882) (lf 2023635) (lf 2023635))) (node (node (lf 81000833945388945089052676) (lf 14227767307) (lf 828755801064947750) (lf 81000833945388945089052676)) (node (lf 3691405347) (lf 7527109346167288709164) (lf 3691405347) (lf 3691405347)) (node (lf 121510330785941) (lf 9150593979034708475980) (lf 121510330785941) (lf 121510330785941)) (node (lf 3162383) (lf 7969660047360073564168) (lf 3162383) (lf 3162383))) (node (node (lf 117108525670533) (lf 94568469331996) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911309471) (lf 1026922976333217844) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690034775) (lf 125359358771296) (lf 53332690034775) (lf 53332690034775)) (node (lf 3539285) (lf 882782497342144524) (lf 3539285) (lf 3539285))) (node (node (lf 1302559) (lf 85769021243420) (lf 1302559) (lf 1302559)) (node (lf 15503909063) (lf 102266795671606) (lf 15503909063) (lf 15503909063)) (node (lf 61029808136231) (lf 134702523645972) (lf 61029808136231) (lf 61029808136231)) (node (lf 837755301926486044) (lf 8781388850795878055956) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1335443) (lf 100064618692662) (lf 7969732114849716273178) (lf 1335443)) (node (lf 1035927981061849222) (lf 14227767336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712209) (lf 8855392024062220468288) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 16846143582) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187979) (lf 1138778) (lf 111062083518506) (lf 1187979)) (node (lf 105015777091751) (lf 8855301941074556616748) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 1035944469373599828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3309861) (lf 6051252706886319079432) (lf 3309861) (lf 3309861))) (node (node (lf 2214780937) (lf 7527091322972686172188) (lf 2214780937) (lf 2214780937)) (node (lf 4765294659) (lf 12885426228) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 16643981418) (lf 1843297) (lf 1843297)) (node (lf 3440993) (lf 7969714092754625363980) (lf 3440993) (lf 3440993))) (node (node (lf 6509830175) (lf 136349911810076) (lf 6509830175) (lf 6509830175)) (node (lf 1777801) (lf 8486457137089800208438) (lf 1777801) (lf 1777801)) (node (lf 2040037) (lf 138003205521430) (lf 2040037) (lf 2040037)) (node (lf 112155286634507) (lf 999900282278887444) (lf 112155286634507) (lf 112155286634507)))) (node (node (node (lf 13221568645) (lf 954868679756480523) (lf 12349341728) (lf 13221568645)) (node (lf 837764100167843978) (lf 15301640232) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027432081) (lf 1008911876761583680) (lf 14027432081) (lf 14027432081)) (node (lf 16712130745) (lf 1130522266477199422) (lf 16712130745) (lf 16712130745))) (node (node (lf 1140957193) (lf 131948912394251) (lf 972881985465417790) (lf 1140957193)) (node (lf 1531963) (lf 1116987273641672748) (lf 1531963) (lf 1531963)) (node (lf 6510288983) (lf 1117009263874359380) (lf 6510288983) (lf 6510288983)) (node (lf 3473719) (lf 8191093033839028895752) (lf 3473719) (lf 3473719))) (node (node (lf 85231410240267290920763402) (lf 8486340029205837201436) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042021443) (lf 14227767348) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709622460577) (lf 138001058430984) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457387) (lf 747678904554274836) (lf 3457387) (lf 3457387))) (node (node (lf 1008911880453062800) (lf 123151745187880) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 113263389532298) (lf 9150593966940080570422) (lf 113263389532298) (lf 113263389532298)) (node (lf 62129856929895) (lf 1130514567882424352) (lf 62129856929895) (lf 62129856929895)) (node (lf 954857688062918700) (lf 999887084514967574) (lf 954857688062918700) (lf 954857688062918700)))) (node (node (node (lf 1122313) (lf 1026932871938015243) (lf 7010528450110397169700) (lf 1122313)) (node (lf 3154468903) (lf 1035922479140732972) (lf 3154468903) (lf 3154468903)) (node (lf 5839151123) (lf 8412670172889455689804) (lf 5839151123) (lf 5839151123)) (node (lf 3260675) (lf 1130525566756962392) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 85769020833820) (lf 10403094675) (lf 10403094675)) (node (lf 434221) (lf 864791188308672564) (lf 434221) (lf 434221)) (node (lf 16711950553) (lf 1117010363385987158) (lf 16711950553) (lf 16711950553)) (node (lf 3342663) (lf 7969885227341442498568) (lf 3342663) (lf 3342663))) (node (node (lf 18143888187405) (lf 9150503880653881835548) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369674949) (lf 15033172020) (lf 15369674949) (lf 15369674949)) (node (lf 15369789603) (lf 16845471756) (lf 15369789603) (lf 15369789603)) (node (lf 3449251) (lf 6125039689778361270292) (lf 3449251) (lf 3449251))) (node (node (lf 55528088969251) (lf 963872580610506792) (lf 55528088969251) (lf 55528088969251)) (node (lf 112713566560397) (lf 8855301948771138011194) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194321) (lf 16845684774) (lf 16175194321) (lf 16175194321)) (node (lf 117653515960327) (lf 936839987327189014) (lf 117653515960327) (lf 117653515960327))))) (node (node (node (node (lf 1106053) (lf 425995) (lf 936856480001851414) (lf 1106053)) (node (lf 30239724216359) (lf 1026932871938015272) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449862223) (lf 1035930175990972474) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 16845881406) (lf 2056371) (lf 2056371))) (node (node (lf 112710479126669) (lf 1035945571099918422) (lf 118758396592166) (lf 112710479126669)) (node (lf 12282388627) (lf 8412553061706957799468) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 1035940071595622476) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293455) (lf 738665108095549448) (lf 3293455) (lf 3293455))) (node (node (lf 116558232961156) (lf 918820090991247388) (lf 116558232961156) (lf 116558232961156)) (node (lf 864796144030826654) (lf 1116994970222805044) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690001951) (lf 1080987063388291168) (lf 53332690001951) (lf 53332690001951)) (node (lf 3490135) (lf 7231817308207136849932) (lf 3490135) (lf 3490135))) (node (node (lf 4228112411) (lf 8486511165991677591580) (lf 4228112411) (lf 4228112411)) (node (lf 1630405) (lf 8412580088802280210486) (lf 1630405) (lf 1630405)) (node (lf 15504007367) (lf 134701180551190) (lf 15504007367) (lf 15504007367)) (node (lf 1026906483658555403) (lf 7305658332095684329492) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 1089541) (lf 12214255627) (lf 90170691190816) (lf 1089541)) (node (lf 162730472685604) (lf 117654858416168) (lf 162730472685604) (lf 162730472685604)) (node (lf 12396644407632502292496) (lf 8412679173491640680512) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130775) (lf 134703463465030) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695889) (lf 123152416636939) (lf 13289062470) (lf 1695889)) (node (lf 9076653869361651925158) (lf 9150503889449974857772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631495) (lf 8486511196778003169364) (lf 122609976631495) (lf 122609976631495)) (node (lf 3309863) (lf 7231844327605877866504) (lf 3309863) (lf 3309863))) (node (node (lf 5972959253) (lf 8264961085922410414108) (lf 5972959253) (lf 5972959253)) (node (lf 13624713411) (lf 1026932871938015284) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 134699301388296) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391845) (lf 8191093036038052151308) (lf 3391845) (lf 3391845))) (node (node (lf 6510092321) (lf 954857684640038952) (lf 6510092321) (lf 6510092321)) (node (lf 58829174317131) (lf 116560447045686) (lf 58829174317131) (lf 58829174317131)) (node (lf 1630363545429098570) (lf 1130494776270176282) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 123151745089547) (lf 7674755343157132083220) (lf 123151745089547) (lf 123151745089547)))) (node (node (node (lf 11074183301) (lf 1008911876090232843) (lf 118757993938976) (lf 11074183301)) (node (lf 24741897609229) (lf 868392) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079633) (lf 8855464081656258527296) (lf 16175079633) (lf 16175079633)) (node (lf 2056379) (lf 1130514570432561222) (lf 2056379) (lf 2056379))) (node (node (lf 5435957257) (lf 16107044875) (lf 999907981276201030) (lf 5435957257)) (node (lf 105015911211163) (lf 123156845821996) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901717) (lf 117654858448982) (lf 8120901717) (lf 8120901717)) (node (lf 3277119) (lf 8781397851398063046664) (lf 3277119) (lf 3277119))) (node (node (lf 102814874558611) (lf 102265050841116) (lf 102814874558611) (lf 102814874558611)) (node (lf 11953868503918561476612) (lf 1035945568885194804) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1013431976446263456) (lf 1103500665089097736) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3408241) (lf 909808493555531796) (lf 3408241) (lf 3408241))) (node (node (lf 2886000675) (lf 131948911951912) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 8855473083357955145782) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076833839) (lf 16845668388) (lf 61030076833839) (lf 61030076833839)) (node (lf 1080958476085461003) (lf 11006148630) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 79174032212100) (lf 963886877550231636) (lf 118758262374436) (lf 79174032212100)) (node (lf 7449468967) (lf 11543150636) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 116561923440716) (lf 14295916691) (lf 14295916691)) (node (lf 3482023) (lf 6051162634893771505672) (lf 3482023) (lf 3482023))) (node (node (lf 945853788618653843) (lf 6715389547731715719196) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1564735) (lf 100061598367796) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275530) (lf 1035951066443415642) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440973) (lf 7969930263337716285448) (lf 3440973) (lf 3440973))) (node (node (lf 121506840682651) (lf 8412670146501176623132) (lf 121506840682651) (lf 121506840682651)) (node (lf 117111747289221) (lf 15301640244) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 1103492968776024076) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 7305631310497920057364) (lf 3187075) (lf 3187075))) (node (node (lf 55528894308389) (lf 1080966172666970152) (lf 55528894308389) (lf 55528894308389)) (node (lf 8707854109071898132676) (lf 918836584605384762) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974899) (lf 1130517866820010022) (lf 974899) (lf 974899)) (node (lf 9060433972) (lf 11408850966) (lf 9060433972) (lf 9060433972))))) (node (node (node (node (lf 1597573) (lf 954863185621057590) (lf 999917870841004054) (lf 1597573)) (node (lf 56628540203047) (lf 13690830888) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040730831) (lf 136351925076026) (lf 16040730831) (lf 16040730831)) (node (lf 9224480056518695862450) (lf 16845946950) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552835717) (lf 14362402902) (lf 7969849215037097885734) (lf 112711552835717)) (node (lf 1387137825643986964) (lf 9150422824656682041388) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002017000365523092) (lf 9150666036628746534988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3490073) (lf 101164196741128) (lf 3490073) (lf 3490073))) (node (node (lf 5838659603) (lf 1026906483658752028) (lf 5838659603) (lf 5838659603)) (node (lf 175926223028256) (lf 963875879145439284) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025162959) (lf 8855473108646722584676) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440987) (lf 7969687071156861091852) (lf 3440987) (lf 3440987))) (node (node (lf 10805829787) (lf 1026906484061798428) (lf 10805829787) (lf 10805829787)) (node (lf 1630345) (lf 105565330604086) (lf 1630345) (lf 1630345)) (node (lf 15503777959) (lf 2056214) (lf 15503777959) (lf 15503777959)) (node (lf 9060122664) (lf 8781397857995132813332) (lf 9060122664) (lf 9060122664)))) (node (node (node (lf 4630585349) (lf 102260621656075) (lf 7674584212968361459744) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 126450683035688) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448525) (lf 117660629778496) (lf 14027448525) (lf 14027448525)) (node (lf 16577650871) (lf 138003206307928) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302663) (lf 125351439925259) (lf 15973417070) (lf 1302663)) (node (lf 1107989974220161190) (lf 9150539918246993887276) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108004270019068102) (lf 123159530176596) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3244331) (lf 8781370829800298774536) (lf 3244331) (lf 3244331))) (node (node (lf 1261056276323024916) (lf 8855256896282189807644) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 14161600707) (lf 13690830900) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212121) (lf 1130491476527284232) (lf 123710025212121) (lf 123710025212121)) (node (lf 3539301) (lf 122055186694156) (lf 3539301) (lf 3539301))) (node (node (lf 106113677893777) (lf 1080958476085461032) (lf 106113677893777) (lf 106113677893777)) (node (lf 58829979639883) (lf 9150548930943806783542) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177957) (lf 1130514567479771162) (lf 16175177957) (lf 16175177957)) (node (lf 131950455947304) (lf 8781623037976501747732) (lf 131950455947304) (lf 131950455947304)))) (node (node (node (lf 1105927) (lf 105560230330379) (lf 936849888300892192) (lf 1105927)) (node (lf 130303739125901) (lf 837764092583641132) (lf 130303739125901) (lf 130303739125901)) (node (lf 8855446076609906966672) (lf 126456722931776) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007261) (lf 1130517869235929162) (lf 2007261) (lf 2007261))) (node (node (lf 14026940557) (lf 85765396955164) (lf 1071967774337515594) (lf 14026940557)) (node (lf 1126002723126591642) (lf 9150611975841031946284) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564384981) (lf 9150593984532266614870) (lf 14564384981) (lf 14564384981)) (node (lf 3178821) (lf 108860778528776) (lf 3178821) (lf 3178821))) (node (node (lf 837756402579759242) (lf 8412580074508629049372) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 14295802051) (lf 126450683035700) (lf 14295802051) (lf 14295802051)) (node (lf 7181475939) (lf 137998104707084) (lf 7181475939) (lf 7181475939)) (node (lf 3359091) (lf 6051225691885624573972) (lf 3359091) (lf 3359091))) (node (node (lf 15235063971) (lf 918834384642424872) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920104516) (lf 131953610063926) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1080995317645164718) (lf 1130514568150859812) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 100064886702132) (lf 909817289648668694) (lf 100064886702132) (lf 100064886702132)))) (node (node (node (lf 352267) (lf 1026937269984591883) (lf 7969876235535350530084) (lf 352267)) (node (lf 16040452267) (lf 7822239236948668891180) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 9150548943038434689100) (lf 1744981) (lf 1744981)) (node (lf 3211529) (lf 7453115184498247565320) (lf 3211529) (lf 3211529))) (node (node (lf 46731190509587) (lf 7895981168451274506268) (lf 46731190509587) (lf 46731190509587)) (node (lf 11732417495893935505438) (lf 100062672109620) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305045) (lf 126450951569498) (lf 15101305045) (lf 15101305045)) (node (lf 3211601) (lf 81373255860236) (lf 3211601) (lf 3211601))) (node (node (lf 121506840682645) (lf 9150539909450900865052) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 868404) (lf 1630279) (lf 1630279)) (node (lf 195719848296484) (lf 134700106694676) (lf 195719848296484) (lf 195719848296484)) (node (lf 9060024331) (lf 90169885884436) (lf 9060024331) (lf 9060024331))) (node (node (lf 88255274378863047984037892) (lf 963875879145439272) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707854107422429315212) (lf 9150539925943575281722) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1666396739890462770) (lf 16443064362) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 123154631229492) (lf 13288128534) (lf 123154631229492) (lf 123154631229492))))) (node (node (node (node (lf 1597575) (lf 100061598367755) (lf 7305631313796454940698) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 1026937269984591912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972615) (lf 8265096213702441074752) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 16846028880) (lf 2023543) (lf 2023543))) (node (node (lf 7527046280383705464964) (lf 7114276875) (lf 7969930279830390702118) (lf 7527046280383705464964)) (node (lf 11437512784544503578646) (lf 864785692495446060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232775720983) (lf 8412679184486756958292) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277083) (lf 999873890375352328) (lf 3277083) (lf 3277083))) (node (node (lf 84023517546408279781031942) (lf 1116978477548339228) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115624272032) (lf 1035933474257109044) (lf 106115624272032) (lf 106115624272032)) (node (lf 123160269340830) (lf 136354743648356) (lf 123160269340830) (lf 123160269340830)) (node (lf 3277151) (lf 7231844329804901122060) (lf 3277151) (lf 3277151))) (node (node (lf 14966579355) (lf 126454307012636) (lf 14966579355) (lf 14966579355)) (node (lf 1613961) (lf 8855355989767643299894) (lf 1613961) (lf 1613961)) (node (lf 1892581) (lf 134703328296982) (lf 1892581) (lf 1892581)) (node (lf 102263909990440) (lf 891813891221798932) (lf 102263909990440) (lf 102263909990440)))) (node (node (node (lf 4630814725) (lf 102261695397899) (lf 7231871362397781671968) (lf 4630814725)) (node (lf 102815948431523) (lf 123152416636968) (lf 102815948431523) (lf 102815948431523)) (node (lf 16174948559) (lf 1116998268757950528) (lf 16174948559) (lf 16174948559)) (node (lf 25233924214) (lf 1130512370872401982) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695903) (lf 15301640203) (lf 122059347443786) (lf 1695903)) (node (lf 136352328261814) (lf 8486466138791496826924) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287348821) (lf 1035944469642133588) (lf 53332287348821) (lf 53332287348821)) (node (lf 3506485) (lf 7010501413119470108680) (lf 3506485) (lf 3506485))) (node (node (lf 50029725442067) (lf 7822257242551085383708) (lf 50029725442067) (lf 50029725442067)) (node (lf 8338874188302428700867) (lf 1035944469373550644) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179297) (lf 1130496974085505032) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457383) (lf 972878683977744396) (lf 3457383) (lf 3457383))) (node (node (lf 864779649745649808) (lf 105557411659816) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 113813212455107) (lf 8412724203990356328502) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676909) (lf 16442982432) (lf 15906676909) (lf 15906676909)) (node (lf 94567328546860) (lf 10737680406) (lf 94567328546860) (lf 94567328546860)))) (node (node (node (lf 581639) (lf 954875280248963148) (lf 8191327234213792120864) (lf 581639)) (node (lf 129753983303820) (lf 963864884029063212) (lf 129753983303820) (lf 129753983303820)) (node (lf 5704933443) (lf 131954281152576) (lf 5704933443) (lf 5704933443)) (node (lf 3187075) (lf 1130534361910591562) (lf 3187075) (lf 3187075))) (node (node (lf 936836693155217544) (lf 963856087935942684) (lf 1071975470918910040) (lf 936836693155217544)) (node (lf 483357) (lf 11543593004) (lf 483357) (lf 483357)) (node (lf 16711885015) (lf 125358687682646) (lf 16711885015) (lf 16711885015)) (node (lf 3162439) (lf 972878683709308936) (lf 3162439) (lf 3162439))) (node (node (lf 18143888236565) (lf 9150449837458353291292) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182403) (lf 1026943867054456884) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181459523) (lf 1130493675819008012) (lf 7181459523) (lf 7181459523)) (node (lf 3252619) (lf 7305604288900155785236) (lf 3252619) (lf 3252619))) (node (node (lf 12013887651) (lf 12214255656) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082885) (lf 8265006138411358617658) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 1130525563267301412) (lf 1974385) (lf 1974385)) (node (lf 112159246352436) (lf 11140382742) (lf 112159246352436) (lf 112159246352436)))) (node (node (node (lf 1400971) (lf 1080980467862077524) (lf 7969930278730879074340) (lf 1400971)) (node (lf 1071961176664260774) (lf 8486322023603420708908) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544182333624451366932) (lf 1117004865827717196) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3178765) (lf 6051198663690790535176) (lf 3178765) (lf 3178765))) (node (node (lf 3556941829) (lf 8486276978811053899804) (lf 3556941829) (lf 3556941829)) (node (lf 106115691405471) (lf 918836583665713204) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832803997) (lf 16643981402) (lf 14832803997) (lf 14832803997)) (node (lf 3391829) (lf 7674512144379207122956) (lf 3391829) (lf 3391829))) (node (node (lf 990879889489084564) (lf 8412679153700431380508) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736550504854511622) (lf 7084387493895012302902) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15369543845) (lf 1130493676355878932) (lf 15369543845) (lf 15369543845)) (node (lf 85770967089180) (lf 7453223277486374420500) (lf 85770967089180) (lf 85770967089180))) (node (node (lf 125355869642914) (lf 1035933474257109032) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465223) (lf 9150548933142830039098) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 1130514568553513002) (lf 2007251) (lf 2007251)) (node (lf 126452897726516) (lf 104465953177622) (lf 126452897726516) (lf 126452897726516)))))) (node (node (node (node (node (lf 548883) (lf 136348502523956) (lf 118759604551702) (lf 548883)) (node (lf 1368103) (lf 963882476215304232) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 9150593969139103825978) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 2007224) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017446539126980612) (lf 117653784674315) (lf 8781415882289246978086) (lf 81000834017446539126980612)) (node (lf 3691405331) (lf 7896044227642150830124) (lf 3691405331) (lf 3691405331)) (node (lf 117112149942421) (lf 123158993305676) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211535) (lf 8191020976244990836744) (lf 3211535) (lf 3211535))) (node (node (lf 85771907383428) (lf 819740897712701468) (lf 85771907383428) (lf 85771907383428)) (node (lf 864796144299327662) (lf 1035930175722176564) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332690034767) (lf 1035951066711900256) (lf 53332690034767) (lf 53332690034767)) (node (lf 3359063) (lf 909804095509020684) (lf 3359063) (lf 3359063))) (node (node (lf 2214846491) (lf 1080949679992815644) (lf 2214846491) (lf 2214846491)) (node (lf 8486466157489704943750) (lf 7822284278442500816950) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400242012121219142) (lf 1103500665894404116) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 954848891969896476) (lf 91269397528596) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1597587) (lf 1080963975187660854) (lf 7305658335394219212826) (lf 1597587)) (node (lf 1035927981531652230) (lf 117653784674344) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192783) (lf 9150539929242110165056) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986798647) (lf 16443621486) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187975) (lf 1026943869403299936) (lf 114360618450986) (lf 1187975)) (node (lf 135802505339063) (lf 9150449846254446313516) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 1117009263874228308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162407) (lf 6125039683181291503624) (lf 3162407) (lf 3162407))) (node (node (lf 5972959255) (lf 7822239228152575868956) (lf 5972959255) (lf 5972959255)) (node (lf 5033730115) (lf 954875276826345524) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 136355548954736) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490145) (lf 6272631652368769122316) (lf 3490145) (lf 3490145))) (node (node (lf 4362346525) (lf 94561490010152) (lf 4362346525) (lf 4362346525)) (node (lf 972891882010476680) (lf 954863183674900534) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2040049) (lf 138003608223766) (lf 2040049) (lf 2040049)) (node (lf 116557292929064) (lf 7453367392674450538516) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 10000375941) (lf 963875882433953856) (lf 107762877497376) (lf 10000375941)) (node (lf 837765199679471754) (lf 126450951569448) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 132506252353741) (lf 123158187999296) (lf 132506252353741) (lf 132506252353741)) (node (lf 136905775325369) (lf 1130525565012131902) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214731789) (lf 1106026) (lf 909834889216999492) (lf 2214731789)) (node (lf 4228341787) (lf 11543461932) (lf 4228341787) (lf 4228341787)) (node (lf 8120901719) (lf 14227947604) (lf 8120901719) (lf 8120901719)) (node (lf 3522871) (lf 828753600028393480) (lf 3522871) (lf 3522871))) (node (node (lf 85232590957989897477251082) (lf 837755299711893532) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042086981) (lf 117653784674356) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714764496) (lf 1130507969201946632) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506539) (lf 765693303332192276) (lf 3506539) (lf 3506539))) (node (node (lf 1335331) (lf 125351036878888) (lf 1335331) (lf 1335331)) (node (lf 112163810721930) (lf 123157516910646) (lf 112163810721930) (lf 112163810721930)) (node (lf 62129856929871) (lf 1130522264463933472) (lf 62129856929871) (lf 62129856929871)) (node (lf 1026915282100977708) (lf 1071944679626637334) (lf 1026915282100977708) (lf 1026915282100977708)))) (node (node (node (lf 2751537157) (lf 112157300195339) (lf 12349374500) (lf 2751537157)) (node (lf 4228243499) (lf 94565113954348) (lf 4228243499) (lf 4228243499)) (node (lf 6107586579) (lf 8486457149184428113996) (lf 6107586579) (lf 6107586579)) (node (lf 3318163) (lf 1130534362850115672) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 1080949679992406044) (lf 12013707411) (lf 12013707411)) (node (lf 434205) (lf 918834384642424884) (lf 434205) (lf 434205)) (node (lf 1117015867454570708) (lf 14362165334) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195211) (lf 8191246156226359771144) (lf 3195211) (lf 3195211))) (node (node (lf 2214830101) (lf 112160655638556) (lf 2214830101) (lf 2214830101)) (node (lf 14295801989) (lf 1035953265466703924) (lf 14295801989) (lf 14295801989)) (node (lf 15504007363) (lf 134702523580428) (lf 15504007363) (lf 15504007363)) (node (lf 3473785) (lf 87970862596116) (lf 3473785) (lf 3473785))) (node (node (lf 55528894275619) (lf 1008908577555300392) (lf 55528894275619) (lf 55528894275619)) (node (lf 121509793849485) (lf 9150449853951027707962) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507124990160) (lf 1130507971215212582) (lf 132507124990160) (lf 132507124990160)) (node (lf 117656804573236) (lf 972868784883023894) (lf 117656804573236) (lf 117656804573236))))) (node (node (node (node (lf 1138821) (lf 837769595577647158) (lf 936859778536783894) (lf 1138821)) (node (lf 56628003282983) (lf 1035940071326973992) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027448523) (lf 126456320278586) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 16443277380) (lf 1859795) (lf 1859795))) (node (node (lf 112711552868493) (lf 117654858416139) (lf 972878685722574886) (lf 112711552868493)) (node (lf 12550824099) (lf 8486340038001930223660) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406084) (lf 8855473095452583051340) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326223) (lf 747672307484508168) (lf 3326223) (lf 3326223))) (node (node (lf 954848892909928580) (lf 954848888547082268) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 860289795624386718) (lf 12482723892) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 105784551419033653416149022) (lf 15033253984) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178841) (lf 7305604284502109274124) (lf 3178841) (lf 3178841))) (node (node (lf 6375596059) (lf 1008892085552283676) (lf 6375596059) (lf 6375596059)) (node (lf 14564335815) (lf 8486367065097252634678) (lf 14564335815) (lf 14564335815)) (node (lf 15504007335) (lf 137999849668630) (lf 15504007335) (lf 15504007335)) (node (lf 85769020735499) (lf 7674593213570546450452) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 872488965) (lf 918836587893719098) (lf 828752502127362080) (lf 872488965)) (node (lf 1333088032240467976) (lf 1117010363385823272) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12396716465226540220432) (lf 8486466149786613104704) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16712130743) (lf 138002266783818) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302667) (lf 15033491552) (lf 13557497930) (lf 1302667)) (node (lf 1107989974287311026) (lf 112161729380396) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9076798002144061571270) (lf 1008922871877861460) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3408169) (lf 7453205256490795139080) (lf 3408169) (lf 3408169))) (node (node (lf 5972860937) (lf 8412535038512355262492) (lf 5972860937) (lf 5972860937)) (node (lf 14161584323) (lf 1035940071326974004) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 137997836271624) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424613) (lf 7969741114352389636108) (lf 3424613) (lf 3424613))) (node (node (lf 106113677910173) (lf 963864884028997672) (lf 106113677910173) (lf 106113677910173)) (node (lf 50032947060803) (lf 8412679167994082541622) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630363545429098538) (lf 1130496975293464602) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 125353386082344) (lf 7969903248337021779988) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 13221666949) (lf 1026926274868150283) (lf 882806692772347936) (lf 13221666949)) (node (lf 3020201997) (lf 16107044904) (lf 3020201997) (lf 3020201997)) (node (lf 15101206673) (lf 9150611986836148224064) (lf 15101206673) (lf 15101206673)) (node (lf 2056429) (lf 1130517868967493702) (lf 2056429) (lf 2056429))) (node (node (lf 5436088337) (lf 16644104312) (lf 1071965575314260038) (lf 5436088337)) (node (lf 1126004372998078634) (lf 8486529189186280128556) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8120967257) (lf 1117010363385856086) (lf 8120967257) (lf 8120967257)) (node (lf 3350935) (lf 93467615510536) (lf 3350935) (lf 3350935))) (node (node (lf 102815008776339) (lf 7822284264148849655836) (lf 102815008776339) (lf 102815008776339)) (node (lf 11953940561512599404548) (lf 1080981565829988404) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1013430876934635680) (lf 1130522262853320712) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3441009) (lf 972858889278242836) (lf 3441009) (lf 3441009))) (node (node (lf 11208532131) (lf 136347495333928) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 9150620988537844842550) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503521126143398363182) (lf 134702523777060) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 11543085063) (lf 101166075904022) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 1138699) (lf 963886874261880843) (lf 909828290805055524) (lf 1138699)) (node (lf 7449600047) (lf 6863008545114027376684) (lf 7449600047) (lf 7449600047)) (node (lf 14430134467) (lf 963882476483821644) (lf 14430134467) (lf 14430134467)) (node (lf 3514795) (lf 76974940848136) (lf 3514795) (lf 3514795))) (node (node (lf 1220629) (lf 6862963500321660567580) (lf 1220629) (lf 1220629)) (node (lf 35738356244535) (lf 1008906378532012084) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224275482) (lf 123152416637018) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457357) (lf 8191327221019652587528) (lf 3457357) (lf 3457357))) (node (node (lf 86322065875085) (lf 8486457122796149047324) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311429) (lf 1080990361923141684) (lf 125907840311429) (lf 125907840311429)) (node (lf 195719848542276) (lf 1130514566540247052) (lf 195719848542276) (lf 195719848542276)) (node (lf 3219847) (lf 7674566191972782178324) (lf 3219847) (lf 3219847))) (node (node (lf 55528894341157) (lf 12482723880) (lf 55528894341157) (lf 55528894341157)) (node (lf 8117504253868195217548) (lf 918836585679126586) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811091) (lf 1130522264866586662) (lf 811091) (lf 811091)) (node (lf 6040223755) (lf 972870983906312214) (lf 6040223755) (lf 6040223755))))) (node (node (node (node (lf 1138823) (lf 954863182198259723) (lf 1071975465952673814) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 963886874261880872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198023) (lf 8486421113790339317824) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 16443326538) (lf 2040053) (lf 2040053))) (node (node (lf 112711552966797) (lf 14362435670) (lf 8781505954281794551846) (lf 112711552966797)) (node (lf 1499191) (lf 102266124582956) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 131955086458956) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3522841) (lf 882780298318888968) (lf 3522841) (lf 3522841))) (node (node (lf 3691241495) (lf 1035913683047710748) (lf 3691241495) (lf 3691241495)) (node (lf 106115691389089) (lf 105559156588596) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025162911) (lf 126459138850916) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473755) (lf 6125039685380314759180) (lf 3473755) (lf 3473755))) (node (node (lf 12819112095) (lf 125354795368476) (lf 12819112095) (lf 12819112095)) (node (lf 1712325) (lf 8265060179407863906358) (lf 1712325) (lf 1712325)) (node (lf 131407143297191) (lf 16443179030) (lf 131407143297191) (lf 131407143297191)) (node (lf 9328558120) (lf 7969759133148945661972) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 1409392645) (lf 102263910252602) (lf 7969732118148251156512) (lf 1409392645)) (node (lf 90068884532267570048622602) (lf 737320) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 123709085573325) (lf 1026926274868363328) (lf 123709085573325) (lf 123709085573325)) (node (lf 1117028512710705334) (lf 134705074077790) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1433735) (lf 1080989263955099748) (lf 122058944790596) (lf 1433735)) (node (lf 136902151184567) (lf 116559775957036) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568621101254) (lf 8855464092651374805076) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3375413) (lf 6125057697579801018376) (lf 3375413) (lf 3375413))) (node (node (lf 1261056275651919880) (lf 100066027552796) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 15235342531) (lf 963886874261880884) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212113) (lf 1103472077786349576) (lf 123710025212113) (lf 123710025212113)) (node (lf 3359079) (lf 882806691430170636) (lf 3359079) (lf 3359079))) (node (node (lf 123705863938193) (lf 1116987273641295912) (lf 123705863938193) (lf 123705863938193)) (node (lf 58829979607107) (lf 117659958689846) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177933) (lf 1130534358689366042) (lf 16175177933) (lf 16175177933)) (node (lf 1105960) (lf 747682203089190934) (lf 1105960) (lf 1105960)))) (node (node (node (lf 73735) (lf 12886007872) (lf 972878685319921696) (lf 73735)) (node (lf 130303739076749) (lf 864785690750517292) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 1116998268758081600) (lf 1728595) (lf 1728595)) (node (lf 1941725) (lf 1103500669518282826) (lf 1941725) (lf 1941725))) (node (node (lf 10805715081) (lf 837755296490520604) (lf 972891881070067792) (lf 10805715081)) (node (lf 532539) (lf 125355869110316) (lf 532539) (lf 532539)) (node (lf 136903762043093) (lf 123159664394326) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195205) (lf 118756383326216) (lf 3195205) (lf 3195205))) (node (node (lf 837755303000948874) (lf 8486367050803601473564) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 15369543875) (lf 131948912263220) (lf 15369543875) (lf 15369543875)) (node (lf 6778806339) (lf 1130488178260787212) (lf 6778806339) (lf 6778806339)) (node (lf 3391859) (lf 6125012668180596998164) (lf 3391859) (lf 3391859))) (node (node (lf 11476983971) (lf 963870381587218472) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920104460) (lf 136351656640566) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131957436039342) (lf 1103496268921569316) (lf 131957436039342) (lf 131957436039342)) (node (lf 102263641554996) (lf 936838887815544854) (lf 102263641554996) (lf 102263641554996)))) (node (node (node (lf 614411) (lf 1035944471588290644) (lf 8191237164420267802660) (lf 614411)) (node (lf 12819226791) (lf 7896026213243641315372) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 117661435084876) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 7674476113383164837896) (lf 3227913) (lf 3227913))) (node (node (lf 46732801122323) (lf 774704903854850076) (lf 46732801122323) (lf 46732801122323)) (node (lf 11732412989545260630046) (lf 1080963973643681844) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101305037) (lf 15435874394) (lf 15101305037) (lf 15101305037)) (node (lf 3244369) (lf 7231790286609372577804) (lf 3244369) (lf 3244369))) (node (node (lf 121506840682637) (lf 116558702215196) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630687948871) (lf 1117024657037197364) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369789605) (lf 1130488178797658132) (lf 15369789605) (lf 15369789605)) (node (lf 100064618266635) (lf 7010501419716539875348) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 125905692565667) (lf 105559156588584) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854109071898083468) (lf 116560715481146) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023669) (lf 16845717546) (lf 2023669) (lf 2023669)) (node (lf 125353386082356) (lf 13959299094) (lf 125353386082356) (lf 125353386082356))))) (node (node (node (node (lf 1204363) (lf 1008906381149601846) (lf 7674566195271317061658) (lf 1204363)) (node (lf 127005875298467) (lf 1035944469373550632) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714439) (lf 8412670166292385923136) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 16443441240) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046286980976582794) (lf 136348502523994) (lf 8191327237512327004198) (lf 7527046286980976582794)) (node (lf 11437512780695877238806) (lf 8265006130714777223212) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106488855) (lf 8486466160781729382484) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293467) (lf 1071931485487022088) (lf 3293467) (lf 3293467))) (node (node (lf 2214780949) (lf 10469408796) (lf 2214780949) (lf 2214780949)) (node (lf 12953567392) (lf 105560230330420) (lf 12953567392) (lf 12953567392)) (node (lf 123160269275294) (lf 15435907174) (lf 123160269275294) (lf 123160269275294)) (node (lf 3318163) (lf 7305631306099873546252) (lf 3318163) (lf 3318163))) (node (node (lf 14966841503) (lf 1080949679992946716) (lf 14966841503) (lf 14966841503)) (node (lf 1777873) (lf 9150503894947532996662) (lf 1777873) (lf 1777873)) (node (lf 1974503) (lf 138002265882646) (lf 1974503) (lf 1974503)) (node (lf 105557411561479) (lf 909828289731313684) (lf 105557411561479) (lf 105557411561479)))) (node (node (node (lf 9463472261) (lf 102263910383674) (lf 7453232291282698944544) (lf 9463472261)) (node (lf 102816082649251) (lf 15033172008) (lf 102816082649251) (lf 102816082649251)) (node (lf 132506252353743) (lf 12885639232) (lf 132506252353743) (lf 132506252353743)) (node (lf 206716307161176) (lf 1130514569895690302) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695919) (lf 1080990363466727526) (lf 122059750096976) (lf 1695919)) (node (lf 16644513974) (lf 9150548925446248644652) (lf 16644513974) (lf 16644513974)) (node (lf 66526426882133) (lf 8855473099850629562452) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522869) (lf 7453223270889304653832) (lf 3522869) (lf 3522869))) (node (node (lf 50031738724379) (lf 7896044218846057807900) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 116555346772020) (lf 1613893) (lf 1613893)) (node (lf 123710025113761) (lf 16442785800) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359083) (lf 7969903243938975268876) (lf 3359083) (lf 3359083))) (node (node (lf 1008894837821505680) (lf 112155286732840) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 113263389532354) (lf 8486511180285328752694) (lf 113263389532354) (lf 113263389532354)) (node (lf 15906480301) (lf 16845635616) (lf 15906480301) (lf 15906480301)) (node (lf 819749699241558060) (lf 101165807435798) (lf 819749699241558060) (lf 819749699241558060)))) (node (node (node (lf 1122439) (lf 954875276826345483) (lf 8781623044573571514400) (lf 1122439)) (node (lf 1062944631225090188) (lf 94564040212524) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933395) (lf 136352327729216) (lf 5704933395) (lf 5704933395)) (node (lf 3195139) (lf 1130522267685158992) (lf 3195139) (lf 3195139))) (node (node (lf 1543675923) (lf 1008892084880736284) (lf 7969930296323065118788) (lf 1543675923)) (node (lf 532533) (lf 131952938975276) (lf 532533) (lf 532533)) (node (lf 15101272277) (lf 1035945569153761366) (lf 15101272277) (lf 15101272277)) (node (lf 3211591) (lf 999900281473581064) (lf 3211591) (lf 3211591))) (node (node (lf 18143888236557) (lf 105563585773596) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295867589) (lf 1035951066443415604) (lf 14295867589) (lf 14295867589)) (node (lf 7181459491) (lf 1130494775330652172) (lf 7181459491) (lf 7181459491)) (node (lf 3375481) (lf 7674539170375017906196) (lf 3375481) (lf 3375481))) (node (node (lf 15235113123) (lf 864793387331960872) (lf 15235113123) (lf 15235113123)) (node (lf 121510062301387) (lf 8412580091001303466042) (lf 121510062301387) (lf 121510062301387)) (node (lf 202317723713616) (lf 1130534359360454692) (lf 202317723713616) (lf 202317723713616)) (node (lf 112159514787892) (lf 101166210138134) (lf 112159514787892) (lf 112159514787892)))) (node (node (node (lf 1663115) (lf 1117009264881107028) (lf 8191291207615796346916) (lf 1663115)) (node (lf 1466419) (lf 8855256905078282829868) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 13690945612) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195149) (lf 6124985639985762959368) (lf 3195149) (lf 3195149))) (node (node (lf 5704687637) (lf 774704904928591900) (lf 5704687637) (lf 5704687637)) (node (lf 106115691372719) (lf 954865381221548084) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832738461) (lf 8486529217773582450784) (lf 14832738461) (lf 14832738461)) (node (lf 3424597) (lf 7969660049559096819724) (lf 3424597) (lf 3424597))) (node (node (lf 990879889489084556) (lf 8486466129995403804700) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821735768159698950) (lf 7527109351664846848054) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074083391570215076) (lf 1103473178103300116) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 85771235524636) (lf 7674584206371291693076) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 1026915284114751620) (lf 105560230330408) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 117660227125306) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 1130517867088445482) (lf 2007219) (lf 2007219)) (node (lf 126453166161972) (lf 107764488110102) (lf 126453166161972) (lf 126453166161972)))))) (node (node (node (node (node (lf 548899) (lf 425991) (lf 122058139484182) (lf 548899)) (node (lf 30239321546787) (lf 112156226453544) (lf 30239321546787) (lf 30239321546787)) (node (lf 6375989319) (lf 123157785346106) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 2056376) (lf 2056419) (lf 2056419))) (node (node (lf 81000834017453136398098442) (lf 1008923970718318603) (lf 12349390886) (lf 81000834017453136398098442)) (node (lf 12550856883) (lf 837764094731173932) (lf 12550856883) (lf 12550856883)) (node (lf 121510599237781) (lf 8486529206778466173004) (lf 121510599237781) (lf 121510599237781)) (node (lf 3244303) (lf 8781316786604770230280) (lf 3244303) (lf 3244303))) (node (node (lf 954848892909928580) (lf 837755296490618908) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864796144299327646) (lf 102261695397940) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332690034719) (lf 8855473106447699329120) (lf 53332690034719) (lf 53332690034719)) (node (lf 3408215) (lf 936825693675896844) (lf 3408215) (lf 3408215))) (node (node (lf 6375612447) (lf 10469720092) (lf 6375612447) (lf 6375612447)) (node (lf 14027382981) (lf 7896071254737473241142) (lf 14027382981) (lf 14027382981)) (node (lf 13208400242012121219110) (lf 134700912082966) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 963856091224653852) (lf 828753600833699860) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 1597603) (lf 1116992772206690358) (lf 7969741122048971030554) (lf 1597603)) (node (lf 8486322024707295297670) (lf 1026938369496236072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192781) (lf 116561118134336) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 16846274670) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302673) (lf 1026943867054456843) (lf 118758665027626) (lf 1302673)) (node (lf 135802102669479) (lf 105564659515436) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511405016791359471638) (lf 14227816532) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211559) (lf 87970057289736) (lf 3211559) (lf 3211559))) (node (node (lf 5972877321) (lf 7896026204447548293148) (lf 5972877321) (lf 5972877321)) (node (lf 5033746499) (lf 963882476215304244) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018337) (lf 1103463281693196296) (lf 53332690018337) (lf 53332690018337)) (node (lf 3514795) (lf 828752500785184780) (lf 3514795) (lf 3514795))) (node (node (lf 6509830173) (lf 837764092583575592) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 8855392018564662329398) (lf 1663051) (lf 1663051)) (node (lf 136355549855972) (lf 138004682096662) (lf 136355549855972) (lf 136355549855972)) (node (lf 117656804573224) (lf 7674728321559367811092) (lf 117656804573224) (lf 117656804573224)))) (node (node (node (lf 11074117765) (lf 105562176700480) (lf 108862389141536) (lf 11074117765)) (node (lf 1417261) (lf 15435874344) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 8486529200181396406336) (lf 123709085556881) (lf 123709085556881)) (node (lf 16711884985) (lf 1130534361105285182) (lf 16711884985) (lf 16711884985))) (node (node (lf 5435957261) (lf 868363) (lf 936856486981271620) (lf 5435957261)) (node (lf 3959775259) (lf 8412724198492798189612) (lf 3959775259) (lf 3959775259)) (node (lf 66526963769429) (lf 131955623329876) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309885) (lf 7969741112153366380552) (lf 3309885) (lf 3309885))) (node (node (lf 85232590957989897410068490) (lf 8855274910680699322396) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412128261) (lf 1008923970718318644) (lf 46734412128261) (lf 46734412128261)) (node (lf 1013431976714764448) (lf 1103489669972656136) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3285391) (lf 9932292116) (lf 3285391) (lf 3285391))) (node (node (lf 2617548835) (lf 126450682724392) (lf 2617548835) (lf 2617548835)) (node (lf 113263322349706) (lf 8855464076158700388406) (lf 113263322349706) (lf 113263322349706)) (node (lf 62129856929839) (lf 1130525562998865952) (lf 62129856929839) (lf 62129856929839)) (node (lf 1026915279751708683) (lf 747687700647411734) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 2751602697) (lf 1117004866834595916) (lf 104464611000356) (lf 2751602697)) (node (lf 7449468971) (lf 1080958476085526572) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 954875278302806092) (lf 14430150867) (lf 14430150867)) (node (lf 3326211) (lf 1130534363252768862) (lf 3326211) (lf 3326211))) (node (node (lf 14161191059) (lf 10469310492) (lf 14161191059) (lf 14161191059)) (node (lf 368669) (lf 954863182198259764) (lf 368669) (lf 368669)) (node (lf 52232909840411) (lf 131955757547606) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244363) (lf 7674755336560062316552) (lf 3244363) (lf 3244363))) (node (node (lf 88521223397525) (lf 7896161312436369653788) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369543813) (lf 1080989262411497524) (lf 15369543813) (lf 15369543813)) (node (lf 15504007331) (lf 1130507969470382092) (lf 15504007331) (lf 15504007331)) (node (lf 3506553) (lf 828750302298767380) (lf 3506553) (lf 3506553))) (node (node (lf 29140078370853) (lf 1035930175722176552) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306155323589) (lf 105565599039546) (lf 130306155323589) (lf 130306155323589)) (node (lf 974947) (lf 1130512369261789222) (lf 974947) (lf 974947)) (node (lf 117653515960331) (lf 999890383049900054) (lf 117653515960331) (lf 117653515960331))))) (node (node (node (node (lf 1204357) (lf 864791193073483830) (lf 972888576092618774) (lf 1204357)) (node (lf 56628540153895) (lf 112157300195368) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448519) (lf 12483117114) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 16845930564) (lf 1859763) (lf 1859763))) (node (node (lf 95118293049477) (lf 117657073172566) (lf 1071957877524906022) (lf 95118293049477)) (node (lf 12550824083) (lf 837764095804915756) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406036) (lf 126457528238156) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227927) (lf 765686706262425608) (lf 3227927) (lf 3227927))) (node (node (lf 116558702747780) (lf 963856087936040988) (lf 116558702747780) (lf 116558702747780)) (node (lf 1581121) (lf 918839882200645684) (lf 1581121) (lf 1581121)) (node (lf 12913153249393756454942) (lf 131956428636256) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359067) (lf 7453178237092054122508) (lf 3359067) (lf 3359067))) (node (node (lf 4228112407) (lf 123155772080156) (lf 4228112407) (lf 4228112407)) (node (lf 1712327) (lf 864791191127326774) (lf 1712327) (lf 1712327)) (node (lf 16040911047) (lf 138000118136854) (lf 16040911047) (lf 16040911047)) (node (lf 10469212171) (lf 7969741118750436147220) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1409359877) (lf 954865384644313146) (lf 7231862355198526914592) (lf 1409359877)) (node (lf 1400875) (lf 14362001448) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298487312) (lf 963875880487796800) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577781975) (lf 134704134553680) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433739) (lf 15033171979) (lf 13960151120) (lf 1433739)) (node (lf 1107986675685277862) (lf 8412670155297269645356) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 999917878962176198) (lf 8855446078252865290324) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3522857) (lf 7674566185375712411656) (lf 3522857) (lf 3522857))) (node (node (lf 5972959241) (lf 8486322014807327686684) (lf 5972959241) (lf 5972959241)) (node (lf 15235326147) (lf 1080976068271767604) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315872) (lf 1130488177992351752) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457381) (lf 111060070252556) (lf 3457381) (lf 3457381))) (node (node (lf 123705863954589) (lf 1008900880973791272) (lf 123705863954589) (lf 123705863954589)) (node (lf 58829040083011) (lf 8486466144289054965814) (lf 58829040083011) (lf 58829040083011)) (node (lf 1630363545428901930) (lf 16845586458) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 125351036780555) (lf 7969930269934786052116) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 13221798021) (lf 1035933476472012864) (lf 891813892027105312) (lf 13221798021)) (node (lf 95119232770189) (lf 16643981352) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948497) (lf 125357211287616) (lf 16174948497) (lf 16174948497)) (node (lf 2056413) (lf 1130525565549002822) (lf 2056413) (lf 2056413))) (node (node (lf 9731940489) (lf 16643981323) (lf 936859785516154954) (lf 9731940489)) (node (lf 1126004372998078618) (lf 1026915280154820652) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12691900407449987498068) (lf 14362034262) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3522881) (lf 7969759126551875895304) (lf 3522881) (lf 3522881))) (node (node (lf 6862900449933387776138) (lf 7896071240443822080028) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11953940565910645915652) (lf 1117010363385823284) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1859683) (lf 1130525561388253192) (lf 1859683) (lf 1859683)) (node (lf 3457393) (lf 999880487445118996) (lf 3457393) (lf 3457393))) (node (node (lf 11476967587) (lf 426024) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 126456051843126) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957436235982) (lf 1103489671851704356) (lf 131957436235982) (lf 131957436235982)) (node (lf 11543085067) (lf 882795691481792534) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 106507) (lf 116554273030155) (lf 972878685588357156) (lf 106507)) (node (lf 11745452199) (lf 7084369473998944649260) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 8265105227498765598796) (lf 14430134419) (lf 14430134419)) (node (lf 3547567) (lf 828739306377019400) (lf 3547567) (lf 3547567))) (node (node (lf 3556941843) (lf 7084324429206577840156) (lf 3556941843) (lf 3556941843)) (node (lf 35738356211743) (lf 1026920777309929524) (lf 35738356211743) (lf 35738356211743)) (node (lf 1558297154224209946) (lf 15033172058) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3490125) (lf 8781623031379431981064) (lf 3490125) (lf 3490125))) (node (node (lf 121506572230805) (lf 954848890023739420) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377182341) (lf 15435874356) (lf 125908377182341) (lf 125908377182341)) (node (lf 195719848542244) (lf 1130525561656688652) (lf 195719848542244) (lf 195719848542244)) (node (lf 3416479) (lf 7969714097152671875092) (lf 3416479) (lf 3416479))) (node (node (lf 55528894275589) (lf 918839882200645672) (lf 55528894275589) (lf 55528894275589)) (node (lf 8707800064226900869260) (lf 112162668904506) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811059) (lf 1130525563401519142) (lf 811059) (lf 811059)) (node (lf 9328869428) (lf 1507350) (lf 9328869428) (lf 9328869428))))) (node (node (node (node (lf 1204359) (lf 963870384875814966) (lf 6125039693076896153626) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 116554273030184) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966972619) (lf 9150503900445091135552) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 16845979722) (lf 2007269) (lf 2007269))) (node (node (lf 6346382602072256233604) (lf 125351037190155) (lf 7969876236634862157862) (lf 6346382602072256233604)) (node (lf 34638307581975) (lf 7822284272944942678060) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 136353133035596) (lf 1761367) (lf 1761367)) (node (lf 3195163) (lf 909801896485765128) (lf 3195163) (lf 3195163))) (node (node (lf 5838725143) (lf 85769020932124) (lf 5838725143) (lf 5838725143)) (node (lf 106115624272032) (lf 1008911876090232884) (lf 106115624272032) (lf 106115624272032)) (node (lf 123160269340878) (lf 15301689444) (lf 123160269340878) (lf 123160269340878)) (node (lf 3490139) (lf 87970325725196) (lf 3490139) (lf 3490139))) (node (node (lf 14966595743) (lf 1035913683316555804) (lf 14966595743) (lf 14966595743)) (node (lf 14027366537) (lf 8412634131997808754742) (lf 14027366537) (lf 14027366537)) (node (lf 9076870067985174806694) (lf 16845832214) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 100064618266664) (lf 118757188632596) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 4630618117) (lf 1026922976333217803) (lf 8191093047033168429088) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 1026943867054456872) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132505178595533) (lf 105560230543424) (lf 132505178595533) (lf 132505178595533)) (node (lf 2039929) (lf 138003608961118) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 1080989262411497483) (lf 118760544075846) (lf 1695879)) (node (lf 12886417590) (lf 8265105209906579554348) (lf 12886417590) (lf 12886417590)) (node (lf 1108007568553951430) (lf 9150611997831264501844) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3391797) (lf 90169080578056) (lf 3391797) (lf 3391797))) (node (node (lf 1261056276323008520) (lf 7084387479601361141788) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 14161633475) (lf 1008922871206674484) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212065) (lf 1130493675550572552) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408231) (lf 909828289194442764) (lf 3408231) (lf 3408231))) (node (node (lf 123708011454621) (lf 11543085096) (lf 123708011454621) (lf 123708011454621)) (node (lf 99739700883462732043010058) (lf 1008906378532306998) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177901) (lf 1130494776672829472) (lf 16175177901) (lf 16175177901)) (node (lf 327691) (lf 738678302235164694) (lf 327691) (lf 327691)))) (node (node (node (lf 188423) (lf 12885426187) (lf 999900283084193824) (lf 188423)) (node (lf 95119165653132) (lf 918828887084269612) (lf 95119165653132) (lf 95119165653132)) (node (lf 5839167571) (lf 12885770304) (lf 5839167571) (lf 5839167571)) (node (lf 137455329968348) (lf 1130522267282505802) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 14026940553) (lf 864776894657396764) (lf 999913478834339920) (lf 14026940553)) (node (lf 483381) (lf 126455380754476) (lf 483381) (lf 483381)) (node (lf 15101272279) (lf 8486529212276024311894) (lf 15101272279) (lf 15101272279)) (node (lf 3227973) (lf 855785093397463048) (lf 3227973) (lf 3227973))) (node (node (lf 837756402512576650) (lf 864776897476165660) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111747289283) (lf 136347495645236) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806307) (lf 1130491476795719692) (lf 6778806307) (lf 6778806307)) (node (lf 3424627) (lf 828747003763834900) (lf 3424627) (lf 3424627))) (node (node (lf 12013854883) (lf 1008906378532012072) (lf 12013854883) (lf 12013854883)) (node (lf 1495237412451287052) (lf 7527136375461634375738) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1080995317645164718) (lf 1103500666968145956) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 102263909990452) (lf 972867685371379734) (lf 102263909990452) (lf 102263909990452)))) (node (node (node (lf 1155211) (lf 116557293109332) (lf 7969885242734605287460) (lf 1155211)) (node (lf 16040452263) (lf 8264961094718503436332) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522516036) (lf 1035940071327088716) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293449) (lf 666607513118081032) (lf 3293449) (lf 3293449))) (node (node (lf 3557007381) (lf 8264916049926136627228) (lf 3557007381) (lf 3557007381)) (node (lf 106115691405495) (lf 12214255668) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101304989) (lf 868442) (lf 15101304989) (lf 15101304989)) (node (lf 3342673) (lf 7305577262904345001996) (lf 3342673) (lf 3342673))) (node (node (lf 121506572181645) (lf 963856088204754972) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027664488512300269574) (lf 16107044916) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906676933) (lf 1130491477332590612) (lf 15906676933) (lf 15906676933)) (node (lf 102263909990407) (lf 7231862348601457147924) (lf 102263909990407) (lf 102263909990407))) (node (node (lf 125905692565637) (lf 1008911876090232872) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 8265105217603160948794) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 1130507971483648042) (lf 2056437) (lf 2056437)) (node (lf 125351036878859) (lf 14496235542) (lf 125351036878859) (lf 125351036878859))))) (node (node (node (node (lf 1335435) (lf 1026920779659116598) (lf 7969714100451206758426) (lf 1335435)) (node (lf 819750800901554310) (lf 116555346772008) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040845519) (lf 8486457142587358347328) (lf 16040845519) (lf 16040845519)) (node (lf 8121147479) (lf 16846094424) (lf 8121147479) (lf 8121147479))) (node (node (lf 647215) (lf 1106010) (lf 8781623047872106397734) (lf 647215)) (node (lf 105015777091763) (lf 8412580083304722071596) (lf 105015777091763) (lf 105015777091763)) (node (lf 65427317907527) (lf 9150548947436481200212) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326235) (lf 5903651732698609958920) (lf 3326235) (lf 3326235))) (node (node (lf 1543675913) (lf 6863008536317934354460) (lf 1543675913) (lf 1543675913)) (node (lf 12953518240) (lf 1080969471201902644) (lf 12953518240) (lf 12953518240)) (node (lf 1008928926440472734) (lf 136354877866086) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375457) (lf 7453205258689818394636) (lf 3375457) (lf 3375457))) (node (node (lf 999903581619609754) (lf 10469851164) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 14564335753) (lf 112162400469046) (lf 14564335753) (lf 14564335753)) (node (lf 2040039) (lf 138002668584982) (lf 2040039) (lf 2040039)) (node (lf 105557411561483) (lf 936849887495585812) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 10000343173) (lf 12483354682) (lf 7969741125347505913888) (lf 10000343173)) (node (lf 783720904639398026) (lf 1035953265466703912) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101206733) (lf 8412724209487914467392) (lf 15101206733) (lf 15101206733)) (node (lf 25233924184) (lf 1130517868430622782) (lf 25233924184) (lf 25233924184))) (node (node (lf 7600842271574581133446) (lf 15436144742) (lf 122060286967896) (lf 7600842271574581133446)) (node (lf 136352328261814) (lf 117659287601196) (lf 136352328261814) (lf 136352328261814)) (node (lf 5973401685) (lf 126458065109076) (lf 5973401685) (lf 5973401685)) (node (lf 3359031) (lf 7674584199774221926408) (lf 3359031) (lf 3359031))) (node (node (lf 50031738740763) (lf 837755298638151708) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412128323) (lf 1080980466318344244) (lf 46734412128323) (lf 46734412128323)) (node (lf 123709890961569) (lf 16845438984) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391851) (lf 720657306387398676) (lf 3391851) (lf 3391851))) (node (node (lf 1008911880453079196) (lf 116553870114856) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 927853687049044106) (lf 1008906379203444790) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1080994217999302828) (lf 134702523744288) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 837764098019508268) (lf 882793492458504214) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 1368199) (lf 112156226453515) (lf 6272640672762163413028) (lf 1368199)) (node (lf 129753983254668) (lf 1008900880973856812) (lf 129753983254668) (lf 129753983254668)) (node (lf 6107619411) (lf 7896161338824648720460) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 1130525566220091472) (lf 3227907) (lf 3227907))) (node (node (lf 1812111379) (lf 1026906483658653724) (lf 7969930297422576746566) (lf 1812111379)) (node (lf 532525) (lf 136350985551916) (lf 532525) (lf 532525)) (node (lf 136904298930389) (lf 9150621006130030886998) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227975) (lf 7453367386077380771848) (lf 3227975) (lf 3227975))) (node (node (lf 15944730714125) (lf 8412634117704157593628) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369609413) (lf 1080987063388209204) (lf 15369609413) (lf 15369609413)) (node (lf 15504023779) (lf 1130496974353940492) (lf 15504023779) (lf 15504023779)) (node (lf 3408249) (lf 7969687075554907602964) (lf 3408249) (lf 3408249))) (node (node (lf 8338730055520019054755) (lf 918836583665713192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 8486367067296275890234) (lf 114912724082829) (lf 114912724082829)) (node (lf 24696987758) (lf 1130496976098770982) (lf 24696987758) (lf 24696987758)) (node (lf 116557292929076) (lf 855775192826560534) (lf 116557292929076) (lf 116557292929076)))) (node (node (node (lf 1155085) (lf 14227767303) (lf 8191327236412815376420) (lf 1155085)) (node (lf 3691421747) (lf 100067101294636) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522401300) (lf 8412724216084984234060) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244301) (lf 81372987424776) (lf 3244301) (lf 3244301))) (node (node (lf 46732801187861) (lf 8855211860285916020764) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691372703) (lf 963872580610506804) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008927826794610844) (lf 8855464099248444571744) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3473749) (lf 9395421196) (lf 3473749) (lf 3473749))) (node (node (lf 990878240020267148) (lf 117658213859356) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14430036163) (lf 837769592289312822) (lf 14430036163) (lf 14430036163)) (node (lf 1892455) (lf 16442884116) (lf 1892455) (lf 1892455)) (node (lf 819740903148535836) (lf 7969732111551181389844) (lf 819740903148535836) (lf 819740903148535836))) (node (node (lf 125355399856260) (lf 1080969471201902632) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449747535) (lf 1035930175722438714) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 1130522265135022122) (lf 2056439) (lf 2056439)) (node (lf 7113965579) (lf 108863999754262) (lf 7113965579) (lf 7113965579)))))))
set_option maxRecDepth 524288 in
private def p28785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12dc2a48dfd0a52221a903c2651c1548162ca85d8a40709b470152018246370a8ffc4a117f947f605d80b923f716442ec5165a2ca364a8fcc0c91b7945960c981231b79102e2059164a3df382c14b8d929c0f47bc70351f7a20e2f828bfc009014245fc32e51058c96372c6fa807b220947be31b91ef23eb36f40918d92a3df47bc7058315058147be17591ee8daf1d6c36b51f383fe47c60e7825a8dc71b3437151ef8c1617fc15982bca2df45bc05051ed808e093c0e781f8a3d71a1405044b5814210ac25a8682a3d337d41648e0a9b4701ec8e64d339a66368a8f3c2d717f9479622f850309d9478e2818d02a3c3116423b51df80e608ca8eed15f01c606028edc2d7181d4766326825ea3af192c8eac2d705ba2f828e6c64b2399474e02e803f22c5474636f8378a39f0b5c4a251cd83aa09bc12251cba3962cf407c8916a39703dc07e896e9b8b003c01e818102a934ce6998d89025e34b2699c127024a34ca6d1cda31b8a048c6a65197814e02cc8cb51c9864e0dda8e3c4590996454a336c66d0e014496892852e8e231dbc38851c585ae2dca8e1c52f224a18f23b0c7630ec11bee3b786fa939327a416b89c8a20f0c3c8838bd105da315a8e0c1b7063946fe71e84051c8d46f60cc830ca317064c8c5516781a2459a8ddc279082636a62f185d49aef0c9c0044d75819e1aaa6abc0e322ed355616b88ec9aa3355c6ba8d5102b635526bac16302ba35d26abcd771b52057c6ab51b98bb216742ea51b785ae29aa8dacdfb222e37e2347c1cb0b06086a33ac75b0ce9046e02b80a10d1e046a1efc07d222e0f0c6b483df1c9946ce24d8ccaa363192c30585ff032a45ec157830ca35f37a42c18e4a8cfb1db433e51738be645cc39451ad8eda1ac28d5c1b7063d467e02c919ea35306140ae80a1010645be341876b0cf51aae03b803d012d1a963258c0c8d1b193c01e803f02fd19a6206916e8ccb10142048e4a8cb71b8c05086690d19000635286ab0cb6199433886e10001198633086870141469e05086830d0e196c33086710dbe00060008068a34b02841bc868723471d6c36f51a18d561c74370519f8396085a8b7c07722dd45a602c864b042a45a40e28df504e209128cec64b052a0c1418a8e06a337101420491999c2e463688b8e129af701ac01f80411af523d68c688f51c0d465e01f806aa2e3103405f48f5a30e45c413a805f0c9e192c151917b061a087c05680bb033a066401381cd02fa0f1c6de8daf1ac6372c6fa8e231c2e0574273824b11e91a3e347875b0d0d46560c4818d1b4900060008378a32301c40398daca31b09d432591912319464e6d781891b25459e03b817122cd46460ca80a71b7a364c0918d3f007a017c035518f84ea017c151821e8d371d1c34d518d861a0a8c7035175a2ea1a928c5c16922f946263b586a4a30f1934325825b04be01ec1389104a30b097c882c1cf048939261e4911707c60f7c7288e491cc2016c1fd83232302399c20b851d0a42148c24b9104a3071dac36d518187f6016c0c680a10d061a1c32d86610de21b7c215850306ed45fe3b68684a2fb192c0a9c07902a545ee3258195062a0c228bcc0cf00d545de0cc915ea2eb1dac33851738ee21d4a8b8c64b040701ec101516f87be0f0a7d4c07d1f5145b633286aa8e7f1dbc39f516b8d560284332868a840709c412041fb83f600441015169839608528b3c045012d459620384031ca2445c72d474f80be09d40e682208cd719ac3a751618026009c0fc45f78c9e18242fb9160a2c70354035516186c612328afc64b22bb01e40ab430788361482182c30701720c12362c61906ba13e4246466f8cde1b128adc61909aa19228acc1d703b2184a898c4fd2261455e08c9155841e3f928a9c47922a31c0431e866d8cda1d9a045c08b07e9453e3af86b78ede1ada8a6c62d0c2a0ad4324514ba21e00a28a4c52f08ae1c8c37e8478a28f073c02381fc8d7f1dc435f51458df61dbc390514385ba29828a0c45908f144fe08c829a8eaf1d5c2f946fd8ec61bf2349c66d0d2544f637c870f8ee21c3a89dc1b70a9944e637c87058ee21c1289bc64b059e0b44146823ea26b184c899c023004a15a2898c1b3011605f2897c62709860464252512d8c0e17e487b512b84de08fa894c4f90b720da41f546d386960024369876b0cb1449e31c852d224b1d843b18722a247115c23b512183a2073c169511f859e0b4c03d81cf04e208fa88dc4f32235447627a911b837e06f40ca8318a233039408243bf86620efa88bc07d082a0cc41e35115820a008c0ff42d38c960b4a889c0ab017606f2888c0b1016e00a2887c1d103a6184a7d4c417078d3d3e7d88f4f093a3ea228cc1970a3110be1fc842ea21b0354885c05d00d5070e27a83f4837f070c05381bea21316f432b51078c96303a882c3770856440e36d84b58ed61bc21dfc07d082a0efa257c4b50c0612ba2a0c5410cad14d629a8656a203065c0de85370cad146e1c384ae8a2f146c05d85168a7b065c29e90ff8822147287ec621099a18f287dc5bd21f318242fd90f789fa195a2d7c3b10b5d43d631d856f21e71d7c395c76f0e5543c630485fb0b7a43be27a8656a1db0ec427850eb8872113405f50e98c3e131431e50e781d20542872c6210c79438e234846b0051089e0ea826f044d4386281845f09d5) (ReplayFast.packedGroup 6 0x32c60086691c3537be0a085ff0cc2445c303859700fa0f1c19583c30c9618247138d69058a303c60685c3182211146038503241935a6327864d0c960fd42f280951ad204f46078c0d0b8630426d4c1411b52380a043c6611b4a021c6eecda31be9369603e81830c96030406180cb2452091400c80bf081a386a043c14105d637942ff8661222e181c2cb807d0816063403880550c9a192c05086830ed619ec6d28da90482091401381cf078e0f142068087027a303c60685c30bca30426edc02d0109021e1e4824700aa0284341876b0cf617fc30385970c9a021c6ad80950bca35a64d0899f0b86266a6adcd5d1ad2356c6e9c5831b8f08a48d34da9828217fc33091170c0e165c325921b1bbe160c1628c0c9b4b01f403881830c96380c1208245048e009c0e783c51bba0f247248031010a35c2330c4e71c2d0ed603e8419078e006c1da85d488270fe402a832706f10f7e02a83788283388c1ef814104c202f405784e7031a01c470b9117078619a41e38321180211042e7857f1c2601542038661082530060618d62882701548e843df8282098405e80af09ce385c88b83c3078e0f241908e1b1802384a0a0d1b90282139c20e841923fa392a1c6c64b00f6091400c838c876b01f41ef83c2871b1934325807b0482091405f81cf1b51050609f8141071a0ed405a8279082639121dacda5076a39140918dc722f638da1dac64b0592104c7008019002a09121c6c38d076a35de13c8e0a876b391c1c684e7244238f413c81231b8645ec716438d89ce192c164838d0032005400d80b5016e09141da441380e2060c326864b0592380403d91cd04e609046b382451bde39640e281cf04d2376c11480311aee397c2098dd29aef015406583f922d602842bf86850bb21db420e865d1aee393a723c419237137a62ce85d887bf112405f438d89ce04fc03881830c9a192c164838d243601ec8e68273048209140e281cf1ace392c1ef840f1ba702fc6d4c0d304bd359e32583fd80f609cc122802708320f1a1efc0551c96394c6f48dd3083a032c1fe8269045217642bf916a871b0b24273813d027e01c40c18055080e0e341ef842301b2104c6658dfb245201f41e180c3005a02fc1e4808304c245ba1efc40709ce01c40c1864f0c9a067c03e841907860f1c1e4802706420cac1fa83df01a2300405f82731bf9067e02a864b1bf6394c03d91cd04e6032c0cf438d871a37d4665c41304e636a21c6c40709ce01c4327864d0c960e3403e841907860f1c1e4802706420cac1fa807f07be300491482730489300603880cb23010f7e3258261048a37d21c6c0550c96370c6fd80c900f64734139819f848a37a40e782691ba6028411480312361060e8b28daf0306032c061819f017602e432591f9032a065c66583df1ace35bc908838d1c8a396473382c918010e366b3864b1806484405c80bb033e060c0658ccb1ade359c06183df23f2065c0ca85ff0c120b246cc8e471c7a16a41c684b12366390a1c6d1f9032a060c0658ccb24220b2471f838d1c7548460cf81830196332c6b391f9032e368c6fc8d8f1c0237f49088ccf0936489a908c19f0306032c6658da323f2065c6fe8df90bfe18241c684b09adf48147094d678306030c06580bb19960f7c8fc8197032a067c6d185ff0c96182490e921b24560b246b38e591ade12c472b849b17f935be66580bb0306030c06583df1ace394c1c68e4a9acf332c8fc81970306030c065922b09ce393c6b381271cc5359e0c180cb032e0e3472f4ccba3f2065c0ca81830196030c0cf8da30c9648446b79213244618242ff8373096e39146cc8e471c7e359c25086692432332a909c6090bfe0dcc25b92169adf18248fc81970bfe0dcc25b81950306032c061819f1b4648a49159213059235bc91691ff89ce388a6b7d1ff1ade19a472f51ff8c9647fa916d1fd1cb1484e7228e3f1ace139c909522ba442354c3348d9ea45338046af8dfd09ce19a46fd51f9a3f2060a913c38d1bfd489632592238592300a910cda509ce367290fcda7080a367290ece3b1c8a445c2738e3ca43746d42738e00a43316a471e52179b1e38042508ccea42b0f242155203802208828fec6090a0217fc1b984b70c96300c5fe84e7094236728fac5a9077146461329202876b0f1c6fd41838306382c0ca91f48307067c0c1919b23fa389a0c1c19f1b4637d413291651b5e0b248c88183017602e402a80a10d0a1db434b86b1242a384c88b8e17240a389c001c5a9046e08d400182e70285001e13282c9000a001c0a383b5046d48568b28daf033e368c6fa82c923ea0dcc2ff864b0c12065c6c984b723fe388a8d3c055234d19963328e510802396a909c6691c7948468fe819ea413163c7094de5a41209ac1368de4a41337c41348e46a3631a0c3b5867100d130062d48c00a2d745ac10b45058b520b1c600419f9b26067c2828e0a8eab1dbc3aa85f28a0b048c05c91b11b79067e6f181230c1617fc17582b3033e388c0cb8dbc833f0a5c134920905d64594280819f1772060c2ff860900e203842739211027a24d40d78bc50a0614145da811b096212dc0659117071a394a908c64b1705483e3258bb905da300a906c4b717f90bc616482f0a417125c2918516a41345946d748878c9e17fc304807300de01d46dc8d5f1bf646d488b86690942)) (q (ReplayFast.packedGroup 6 0x12a42a680710272464c6c980e1233a046a11bc37d027e001c0c2c27924121762003c13f010e060c1be8521000e38ec2548d99024e390a09fc08703060df428e8007027e061447a86a5025e0ef20c2c13f06fa021c038805504c2389c20486f11ab61b7c3ad86870142061411b426186fa04fc130867b0802021c0c1851d000e1b2c05782791c7e38f45f0c43f0785098613086cb8baa178c70d46a59c7e14e4721467b827e021c0c1837d0a42125c03880550cf60284343875b0dbe0ddc1908327078e385a33dc007010e06148dc8279077b38fc29e8dc0827f001c36583fb010e060c1be851d0a46148424b800700e201543418e271ab61a9409f80a10cf60ef2352c5ff06e6181c2cb86a48d0701546bb83fb0baa17642ed857f0d051bc620483730306148424b80550de20c8419383c7235e0dea1e3c07d078d1bc62048dec8d070dec8818430877b10241b986830d0e1dac3ad86f10dbe10ac1bb837b07920c841de91ae86fb021c20d8e13010e104470d80070d96021c20f8e2706fa099c20b83f700e201543258e170b5219ec050813f181d19ee343875b0dbe19ec209437d800e35a4043841f1c4e105c20d83f70c0e17fc2cb837d027e1a9633d86a486fb356c1be4007810e001c202c0c9019608de6de853d1c35000e34b86b10005001e003918d046e021c00383fb04cb01f420b81830a3a0f0c21f8e1a846f021c0c18007082e148424b807d078e0c8488b8de504ca062c03880551bfd001e0438183000e0fdc2908237080a392c2548d711b3910be13b9204880b021c6f28007046e060c1fb851d0592192c20283f907520ecc5f68be1085e09dc6c64be183060fdc29082eb0c1617fc3258e1309520acc8838be1063a14f46cf81271cb936362ea85d9088a163c726423783060fdc28e840107f6394c29e85391b8604bc72b40079bca09940c5808700e2060c02a80a10d0a1db434b86b1000e08dc0018e4b0836367429084a91ae3049c72b4237800e37941328087030635c42908497085e08d46c6823702823672217c1831ae214847288da70952049c7324237810e060c6b8851d0a46148424b8de504ca01c40c5805501421a143b686b10d061dac37882c91b1a072c11b83b10282369c90485cf0bb610bc2258d9e8283062c03881409ae3106c20f8e50800f379413280710316015405086850eda1a5c35880071c2e000e1648265031601c40014007810e35c40038e5b083e08d613b91fa800f379413280710316015405086870eb61b7c342876d0d621a5c0438183000e391c11a4d719be2385a11ac05f1bca0994038818b00aa0284343875b0dbe1a143b686b10d2e1a0c3b586f10592021c0c1864b000e37e42098de706ee15fc1e483b1079a125c901883d046a148412380ab083e026c6b84df19bca0994038818b00aa0284343875b0dbe1a143b686b10d2e1a0c3b586f10592021c0038df9030601546f383770762125c11b85210396107c6f84df9830601546fc8411083e39826f3c05506ee482c2154de58316021c0388de7222e37946f78d671c2610247134def80fa105c0c1851d07860e9c8da83fb087e37f26f2c183082e148424b807d078e0c8488b82eb00aa37bc8e68d671bca37fe05086870eb61b7c709805506ed37be0c184170a3a148c03e83c706420f0c1e483a700aa46d46f686db0dbe1dac3ad86f10d0e10ac0508dfd04c20ed48c84de7810e0bd46ff8de707fe1014729921f0a7a48026f3cddd1bcd37b60c180551bf1379e6ff80871bde392472780869b1b060c6f3841b1b1a148425481271bd9393e0c18e4f017a14847098e598952387c0938d929c9f01ec0c1864f0c9a192c12082450032073c12f8e130836148428e80bf071a12a4068854c9c9309b40c5837d9c2e01c41be8de29c8f02f46fcc521092e0dda1bec32700aa0284343875b0dbe060c2c1841306fa125c29084111c3537be13680710316015405086870eb61b7c0c18dfb1bbe391c6fc841b1bde363a723c18300aa0c9c2c1837d0826125c6fe8e03882214826ffc08705ea389a6f7c52101c20a5c24b811a85eb37740c1841f0a42300417a8ddb095219846ff81271b1d376e6d28e4b1bf20fe46658e4c9b4b10041fd8dfb1996394a600c2691bc50bd60c1818b00e2015405086870eb61b7c17a8e13083e148424b818b00e219846ef81411b1d1986139858f0bb10bd60c1841f0a42125c02a91c9058f37ec665819e8283038414b811a810f388c04381410cc20b1c17a86cb91ea382a17ac18d00e20b24600807d1b4a02f41e38321004e099488b840b00aa028434386890eb61d1c36f86cb05ea376c1ef8e129bb70a5402f857f044536966d2864b00ce27b26d2c26500be01f4205818300aa028434186870ed61d6c37886df1c4e369470d840d078636a622180be9b4b192c607911700fa102c02a864d0846179460885c31c260f7c1bd83210a0648541e2467b8b06378a163c087028217fc33091170c0e165c7098e270c96378c2c182c71819021e043867b1ad3368c47a8df68cf7021c6fa867b04e2382a33dcdf50282389c3308da50cf6356e1358de28cf701f43258245004e0f141e483c7081a073c12082470bfe445c303859708160634038805501421a0c3b5867b1bb6356c1f18d68810f3774330807d010e02f41e380270c9636a46f782429803) (ReplayFast.packedGroup 6 0xa5417886c90eda385c0018e268623017c15e859f0445046e11b80a100be051406a806b002209dc08d42f5839a09dc02f811a846b37740504183846a38b20a2ce0b1c2e028411b81451bba0b2417a8182858f07340ff418380be0b1a0a2c0a1046e368c6fa82c905ea060c02f806b0c9e029c0558144830737d40c18e2285eb193c326864b007e00f434680431aa20fcc49f8945076224e2163c0d700d50b161c184b284cb107421740a19b5e0284705424384e617620a3c4b30a2d02860a38243014108d632582c90469090e03d80010c9634fc06a82150482004401e91d904850906000910b1a7d051e18e8dbd0c1617fc1598de323de0c4432582c516f5031603d864d0c96461412040a18142192c0a391e9181d028632680a100f609cc3258241048a073c12f8019002200048bc8d3e8143028405d80b92371028670b80a1018a37d416480d90a7a0004326864b0c1234fc71184e7106a085412c8dcb150e092c6b1803d0136459c1cb839f0d8a36047078e1f08ea2fc2062cde30142300406282338002098469f40c58c9e193412d817d1bea0b2402c80710002192c69f8dbd1ac6017406b80c502ba23b44a2893f04960ec41d991a9006a35ea050cde3046e02841198265083e14742918c011c36358c1fc8059031601c406383cd096908ce1198265807a4432130c03d00ba45e2119c64f0c9a0fc46fa82c91ac6386c32583cd23fe2faa10ac0412219028611b8c010c9e0854050841f028b147429080cd89ae1532050c0cf00b2062c0388df50592072c05086850eda1a5c3588233048e1aac0ac81450286038491040a19c360fe405080cd1b79085630585ff0566085211bc0011a7d08d62d491f6842b193c326864b07e205f411b82c9042a098414b8deb1b6e08d46ae42618c9636246cf82351aa508de6fe8db91bbe357c6c783cd02ba0a5c491423582ba0f3449c42158c962e045bf83b116f9067e2508c6c831b112c2a64185874215320c1c2c90c96139c60140018002192c03c818302ae038c6c9811f1b01051e70b8df50b52389a08dc5910441021e9038df4800300046d74007a30619c2002c05500ea196c2094001800e00040338a34800300140a38087000e192c08d9223000a06142058001237e389c7229117081209820c2c00507ee00040c18e1b030a09dc6b783b50802385a0c2ce0b0002386c00280070c1617fc0c291990806388c29e831d0566483c61e4185800a000420084071c2e0994711411b800a046c0a3d19b1c4d046e002811b1bee051c8da83a708060bd47004147880e36946f78e0082370fdc6b386611bb5001600080070306192c70d80050236389c0a38e132332103c0c285051be90616138838c828f23d46f18e270c0e17fc326864b06e6160c2cb8cf317fe28cc1148147045e16a41188e17158219a412d41479bea09c4882411b800a021e00091bb1c3500160008e1b000a0e3c70940059c16062c04380070236368c00240879c16062c0008e1b199600160a38df4800300041fd83f9233100060008005010e23d47138e13077201c409c80551bc606148c980a0830b060c02a864b0d0a1a1c3b6875b0dca1aa40c28df500f609c4122830d220a071414a82290429061688b8e17000e01c48fa83250716383a043c4230c9a00142f28001000e382c7098e27031a445c03d91cd1c2e061411a8e23010e067a11ac1831cb214820cfc18b00e2015413680a10d161c743a486890e8e1c6c342876d0dca001c28884970a1e17342138237076d061603d91cd1bc608bc136818b000e01c402a864b017a091488281c5045245ac043ccf70b8633e2002c001000a384c20e8184800b0004003864b1c26107433080868003001c30385ff06e600040cf88f50009067e003819f1b4606320cfc001000e046e1b985ff0c0e00162cb8de30236389a000c001000a09e48dc4005800208d40c1800503160c84290851d092e148c3414005800a051e0388055240e0284342876d0d2e08bc00391e9028e03846c940059c1637d46b3827305ea00147114001800e00046d188f5031b192c043d1e9180500061b980070c0e17fc0cf859707720b1c0c5818d1c4e382c6f18e230002160c20b8cf30b52385a000c0bd00aa378c88280870b0608a400042c7833e0ee405e80710306015432580a106fa1a1c3ad86a9058e0c3471382950d1e378a163c19f07720b1c1be43b99ab6389a1bec0bd033e01c46f191051ba6389a0cfc41f232a107c711837d033e098c6f1419f883201c402a80a10d0e1d6c36f80551c2e0c9c0cf437d883202f402a8de31c2e44141938031045201a4338876b0db6067e1bb84a11b25021e0c180bd0c960c3414a80b11bc644141149168800b1704211800700e20154600819f01420c9c3428005010e1db42bf849f09321b942e883b90ab216b439e87710b4a1d7431c8cfa858f0b1c70543218316063472242c7800e4892002c6870eb61b7c342876d0d2e104c1ef80051c7909861fb81830a3a1994726807d17c108de0308321070a167c7038cfa827f01f41e1411b8b0633d2043c0550d0a1a1c3b6875b0d2e1b7c1bb80058316001c0388005064e051c16482c6800f021c2028007010e060c1be851d00c6386c29e85391a65001e08d88f5000d046e211813f010e060c1be851d0a42125c32782371c4e0ffc0038d5b1c26))) (q (q (ReplayFast.packedGroup 6 0x1ec00f8615043e1df40bc8315036e000c3c18de50fae1e540ab81f90f76374c0f487f9100208c43f9865709fa1f743f783b121451fce3f980b1014601ec2dc85b30fba114c40184272149374e03d8dd282af0c5403d8deb02ad379603e8179062a000c30a8de509f6195c1718deb05ae1efa6f5c00d003e372c2dd81fe9bcf0ec42d54dd39ba6379c16490669bcf418c7e4829720bd379603b801d001a01ec03c810b02fe195412d82d705c61efa6f1c3b109d536de26491408f071f4c406477d9b6e1df43c14db785b636da6efc627227d377622b84bf08f1376e3138119097e03e4252913908f11aa61d885b082f301dc00e800d00f21aa40bc4dd380f240826e5c07700f6095a6e2c65502f9370e2db825a9b83003400f81fe8cdf188414d863d0cde1da23bec2d70ef91f4e16b87d29b7b18ac1d94db982c6056c7884db785ca1f5a6d7c15f1e45369e13781d50441076e0ed81dd0c25369630981dd05a5367e87084c10a061c44390852e83e308a40e381f09b3b065405f4d998aa643d26c9c45909d93636879863a9b13154c2b84d81879a0f2c77a4d7b8ee216b26bbc5df1ae319ac3b247098e1235c408f812d202a16a47f64d719ae2049c7a285a91ea135c67ca85a91f6535be31584d91ad30adc1d94d6380c212ba003c3fb000e0dea0c4c04b021503860c480e10285357603d8271017d356e13a821e9aa73a742d48e969aa3013c2bd81fe864315940c1c6310c2505d62de808d04b5055e12c825b042a05d40b486cb03060c8416481569a9f0bdc14382cc9a9b13f404a81809a932c341718a9486370bac18d4d45897645226a1c5510add34fe22b84bb08f134ee2888728821f13cc1dc4109821e003c0844d3986ba0f0a69bc271061534be2b68d2d8d061d02694c0d3013533ce37d872b0ada17b423b4ccb8c2e195a636c633096d300631982ac97ff0d8c5f8c46707792fb61b183c297d71bf423b4be188ce100a5c0c36907fd2dfe390852c96fb09c418446f389521bca560c75f0c791c8e39087230df61d8423c85e90c792a1e08183b49467158c2b08028928b131c23c847701da0cf40c083f50342108c298493f836a06bc05f493989ba1512476c07500de1dba443c07500e61d6241ac6390ee31d843a0476f884e0f523b6c1a106391dae8f287638eb61c4a18dc1a106351d6e3b0863c8eb3154c2d8475788b213c23a9c271059646f23a8c07701a202fa3a4c00f03f11d1e02480988e8704fc1e3832b03851cf602581fe8cfb19f436e4007800e015239dc61703fd1ce627b81808e6b13d40a8800f01311cbe01e80988e5b16f41f94727818e00dc1e880848e4b14fc32b471d8062015238dc5690c251c5e27c870b8c32195a384c709023e04b480747099e96049c7d6470189f6195a37bc4fd01350cd60ca81ba86670cd419986128de31a2438984ea8ddf106c03546ed8b6a195a374c30906161b9614382d28dbf0bec05f46db89a6119c36246d986460dda36ac3d101051b4627c84028d9f163c03546cd8c2a195a365c2550cad1b1e27c86568d7b19d402a46b18082442a357c32306f1196e32d8494865f05d432b432d865e0cb430946ab807e442a354c10b056313ec0be42a98552181415846a5a3420de2002c40100091a8e065842a8d431404443414184d2050234bc4fd22391a5627d911a8d1f012c88a43df8c96447a034c3fb07bd015602a8068828701c40a1408580de02121bcc05b06f10dde02d837686f7016c1bd421980b2086210dc0590435085e02c8216876f01d41db408380de020a345c42707a51a263b187568d0f1d8c39c46858ec61c22341c7630e5919ee3b786e8891f1d6c247442f8ed610ba333c6d10d9d199636886bc8cc71b4435746618da21a5232fc7270e49197639387168cb71c9c38546598e4e1c02324c7270ddd17ce3a887428b9b1d4439d457d8ea21bb229ec7510e5d124e3b884928a731dc439e45118ee21cd2287c6cd0ded141636686d885d31c7417444b58e3a1a8a246c76d091912a63b686d4893f1db435044958eb217ca249c7530be50ba636382e88013199c00444918cc60022247c65f0011123632e8008885f196400444138c56456a205c07b225510160259118813701dc04d421f80be087a1e0c07d07810f1603e83c48447017c111422180be0882112c05f0449091603d8244847f01ec11f42cf8c960b3a201c619091d026603b8098812f01dc04b409d80ee02721ffc6170af90f0e30c8494877b186424843b98c3212321dac61909250ece30a864885a3192c16842cd8c960b321c6c07921cd054603c8150829f01e40a7415580f20552113c05f044d00060008d4e870b00046a6437d80023522190c0011a750c460008d3885e3000469b4235800234b20c5c0011a51060e0008d2e82af00046a2411b8b7a0962050c5bd07d501ae03083848007000c03c864b00d6064c0ab8017001e458c11b406b800608dc0c1811b00ba193c0359179014e02820c1c0e3232e457a0a2c0011a85046e01f80790c9e192c6e240a1830245f2043c1eb21e9000e6d78e0b046a0514050805f0c1617fc11b8003010e0ab408d81831c71046e13b805f0c1617fc15685910449021e06a864f00d61a340df81bb0582138c0cb83a10a89000e0a2823701aa08d40508da3010e062c02f830f063201ac008811b0622) (ReplayFast.packedGroup 6 0x1e4c25c805301961ea42d2859f1e461e9422b8ee50fe200cc40e87730f2e1eb43d88055225e0d0c10886710e0e10bc37d80f11a7d20763d984571f8608a440e88210c46350c394872b0e0a1d2c25185830bbd20767278fb48f6722f43d947a590ea1e923f8c45708ee1bfc37c853d0e0a44bc4108797103e08a46a147a989b61e4a3d3c7930c8e1e9c02f801700163f7408f810b1f0d1e9e02f805d1d891e860ff85bb0cad1e4e2d187930fe21e9c02f800b003207fc845822920d51e4e3d3888b0846018402e87a9074a16942d1859f067a1ecc3d687b10f26109c2a887a10ada0d7439887a50cb203f423f47f18f4e017476a47a78fe21ea42618e5f0c561e9a407c05f024e04bc7dc47f18fe2203c3218f10901f453440e88a90b3e3e444278f228fe3222c0058019101e18b43f885a510c2168c0ff8fc68fe31fc426184c90fca3b243ef48618846018402e83a50b46229445a842710c20d7426488709f8f07ac02e8eb71cb3049c7e5480f9cb2167c40748bd904a083c45e4e59856e3962427c62b1d91203e7da880f05ba213a407c20f05ba203a7e1c81f041e22c27dac7d1041e1fea7d9c2291da93eb60968f729cbf1ea472f84c31d921e9a7cace91024239fa40ec01700162074764810b1e8b017c02e8f451d1a04b47a14f4580be017409381211cf9222613f81eb0aa2350c3129172903b168c444800b003207fc02f84c3103a1ea43f888a5023207ac7e34889801600640ff805f00ba1e9c3f2888903d63ad40938fc69d93018474dc467096522a62cf8e5f1152132443ac875041e204a454c81d041e22a272fc7a909921e92445c88b016e02cc28e488b9e8a397c030805f00160064257888b1d363b24809909d1f2a0ad472d82291e9641fa7cace5f1d92404c4458e9b016602940e0812320b53b2672f888b1d923e5474d80b3014a07040978fc29f2b017c7648fe711163d1415a859f1f23130c772c81d1152083c3d44ec99116397c0938e9b80c201747768e9b093a3b92445ce5f1e8a3b2403084af1f220ad440bc7a7102e083c2cf888a9f23397c03084af108a3d4616e87e49d93017c02e909d1d92049c7f34f4b8b4607fa7a2ce5f1e213c8e4458817041e1e9a788c0b701663c447a281271e46401a7a2c0b701664364791cdbd0a3d3c4605b80b300ba36f428f8edc9e0f3b6c0928e929deb3a5c77a8e8100ba3c0e08e8e929deb3a5c02e8ea89d2f3a5c09181291e913a5e7b38e67823e3ef2732c12320ad397e05b80b309b6147c72f4e6180be017400b800b1d923f9c08f810b1f21397e323839d21ad397642a8e5185ba2022697ce51225d1f1669787b903ce07ac3e2482f905e03f43ea4e5b8f4e04643cb4e5980be421a72bc22920c91a5e34b831e9ca701848554e518e0a1c7a363c5b50d8d393e22b8e4d227244ba726c0fd1a7d392e306861103bd39261228287059d391e0e38e4584d6085a721c10b020a38fe27d83b8813f0de404f82168d7b1af437a46e78026006c010802721c60ef21dbc3f907960edc1a586d70dcd38f605d80ab038138ee05580a90bb138e619583c09c5b0c541664e2788da0ce43094e238022041210dc2630435387e16e8b089c37135c2a28d6321d5385e0dc84470a91384e2f9871492d7384c07b80fd12d5384e48980f916711e16709877b01fa1e12709c0f901ee1f7a697cd2f0f5a079c3fa4d2f83da07a43c948c99ef23dfc24e8f40912b1d7c395856c911f192c32b483d8c3a18e241cc4670c66184a416c4e10d8917be2f78292901b154c2b6480389ee15223fec7fd0a7a15bc2f385ef0c76453c14947fd8d721d9414985eb0c751f760ca8d5c8faf389c13c85d08fa707ac14986b90d7614f432c856f0bda11e23ddc6490e611e6e31984ac8f07154c69785aa8ba7154c39485390b550ebe2e185590b550eae2de809504b50b261aa8367005100b616483af00590b2616487d300590b2601682c905ae1ff2164c20f02ae1eec1d580af003e087c3c187bb0fe602c405785d302ae00b41d58803003e087c056802100f618ac035830d0c821e6c46482c90b8642123cdcfdf212a424484985c3093a223a164c0790592423444a8fb5093a40923c1c7f3016202bc2e9820f00fa01ec1d984db215a420c7ee908f0b521e0a3cac07700f6096a1d5c7bb0fe601dc03d83ab0b4d1dde341874c875f0b5c3ca402d805a1eec03b800d00f6007c0ff83ab8b76096a016c777101a1eec0ab80af014601f403b806d001a01ec00f825d0b7a16ec10f879b221620b441e8839005a07ac3eb402da0da41847938fcd1d720ebc1d5820b040e045408880c3005a45fa3dfc0ed05251eee3dd87dd0f7d383e07c8ddc9c1707a42b94e0781da11e26ffc4db1b7937f66fe8f0707963c0a6fec3cd079e402a5f5c33d17d537e626c8dbc8f770b643dd4df7887e15326fac345092a37c632c84769bdf01dc00e800d00f2042c0bf4ded8cb212526f5c3b121c10fc627e83f09bcb0f441e58f3682af055c15e47bb85ae1eea6e9c077001a01ec00f81ff04b9200e3f982d71005370e03b807b04b6095c2dd8dc0900313741dc47f98a7a1ae23f9c07700f6370a3f7c65504b508c603b807904611f7617187d6858b18bc16243ad89e613445f043a987520eb48bf47838232223a3bec5530add08c627b81b702f9055e057807d001a)) (q (ReplayFast.packedGroup 6 0x192c30a865707c20f9411d91171b4e3474084805100820e94323869680a301441d1914d01fd347688b807d005207fc8738109051e347415780fe9a3b18b407fc99f198a292c68e910317a203fc1078f709e4b1854325865707ca435a6d8cdb11e49256617282dd12b144560ff825ea20f2dcc882c2e5133d440e52581eb1a2d439e323910b0749435e12f83c7002608ec7a550a585ca25d2851c029051e42562378612a12706ec2a4509188b21d5c89e8476a11f33cc3af5089809e07fa842c3dd12bb25747ef508385ca254a490c2e5124141a62a980868e3f1c3c38f5067802607fa4aec2e50b330b744ae43dd847201f421b83c700360094009832b20ce41a412f906d07ba08ec2cc81fea0db192c32b83f50bfa112436f82cea0d310dc325807d011a0f9405f865705f617f41675067859605440c9831c886f10dc831c4190bc941868a8847ea0bf07ac3fe505b803202d4122502781720702812c2d51619407e2e18cbea03718e430f8b5091db36cc476500f816a00a2805c43f09c615127f6c35f07fd3f9e48c82e1163d3f7e48e82e116453f761b68fc983ee0ffa426c84d0e813f1e7e382e505ba25427e3c91105c22c5a7e1c2e512dd24de2f685b091bf24dc46f4f2f96320b84489494d9e5e0b9416e894c9e5f24341708b109e4b245c1708b1c9ccf075413782449bb72c2416d89188b33179413985990bb136d60e781fe9b670b948e7493785ba0b9416b89369b630b7417289569b5b09cc6f44dab8c422bda6d1cb0305b6244a46fcb0711bd359e26384bb169d2c1e17082d5120d0ae615c8e3091db2c1c16d891691bf242416d8af891971e6432b43b7864a0eda003c0cb000d00160658004914f183c16746f383261bca446c1291ccd20e630c883883e300c40f846d5818e1b52427c4571bb51cd627b8734900313cc40042a183ae0a82425c19b11bd083627e820c908701c403a8db3222e36c40398dad1b4636ac6b38db50c0e17fc42141558c960554012815301760f1c0cc80028f97135442747c783360e323d7c5b70b6a1ebc05587c68f5f16d409f47918f5e229c04d478b90961e2c03780751e5d1e2e405878b111a1e443e547a386560ed23c8c5b310161e2c446884b0f460f2403780730f2204fc05e823f004e0f123c8c1fb0f223c92453c011002608fc05e83c09097202c42588a705c61f3a453c07500e6094c851484b90161e2c3d183c9109602ac09f484b8f460f2444687c79096026a3c8c79103d6079c3e3488d8b6e232a425c0130789212632a89388f5f02a4055823f004e0f023c8c7af03da1e42421c5830b2e23023e0c4270a591eae03a888d21c2226a3c5c80b0f16231a3c6c2e50f1919b678e866d21d11e3e3e485bb11651e2e3d1807500de0b8c17282dd0f9e16ec3e087450c9223b41eb83d508461eac3c583450f1e1954425893910851eae17182dd0f9e16ec3e087450cba01c403a85010f5613bc42447c1910e22ea3d5c7a305c60b943e785bb00ea01bc3a087450d06192447683d707aa108c3d5478f8f1e22ba3d5c78f114e154c78987aa8f1f19543e0878f068a06dc44184dd0a9921363b0863a8f171e2c42688a71f6b06dc40147c18f9e16ec45d47a38f4616ec2dc87c08f471e8c43185bd05c61f1a3e5c2e30f951f0617187c08f470b8c7da85bd10ca221c2a987410d063c4c3d14fb58f92221c2a987410d063c4c3c84f91850e0aaa78ec0fd1bb93c4e0f5856e9e2319541dc860307651d8e3b190e09e1b134c1dc4ef58bce16c2773c1e91dcb08b46a1872b0d593b16011800f03fd0a8615082229d0b07341114d718bc235c431f4e758c220aba730c0d30139086e0ce851c8397072c10d410d8096043272fc3451b1136be17282e714d121d643a8daf203d391627984029917188c30f8d1e8e5f350c2b7855319150c1e2558306819f033c3974cb18ace00a2186c2d30619102e0ea840a905f20bc84448df882e14723d3c7a711be23a40f588f891bf079c0f489128f4f234446f81ed11a51bce0b581508ba313dc3d345cf8b9e02f42e8442b87a200dc06383fb06461bcc36c86dd234612a437a834b099210aa379c3d1006e031c25f84c306961bcc21548bd897e130c2628cb0912b18742a888950c751dce3b9863a916b160c72246f7814a002c37b8096915313f40c048a589f20ed2445c1f907fd21d60b1815b1e2521c630882b290c306dc3c2482f845241a2376c4f50dd9207630683b48013143c00447f189f2119c1da47b38eca18fa3d8c61f0c791eb68bd80028f53409c0ae8f2c84c7098c8cf47a78b6e195a3ccc05d046d1e5e00b800b0c32042a3c9cee7079e39d23bac6390ee7124c3ae442f8c1a180425944258c5e3b221a4cffd02464132108c2112036057c78e421182c6056c786420d8b7a02541fa4209816602940e0811281e31e4c32380f10166029400b800b0382044c270810a822f15442b640f18f26136c078411380ba3bd2078c0f102261e4c323805f05520bdc05b80b30a3e168c7308809001600640ff80170216017416b8799105e395c742411389c21e4a078c79309c21e9c078888b0b461e4c32384db0b4a167c1cc8f230f4a1ecc7728429084a08447e1842f0eea2084106820900ba014c7498ed9022e044c1a4834322fd10be02e81191d25084602e8e5b1d2503c644587a70b46) (ReplayFast.packedGroup 6 0xb4c167822f08160bec6ae875908321d048c2876123d1489e1a291cfa39e1bfc23b522580a24872552c2e31549488e16e82e31535488616f8a68a43f2c5416f8a5ca43b485c90cc2dd2431486e3749136a4330b8c553521794d6485616f8b2280a3418c028813e987b0eac11c8c3c80a3467c02883aaa427111409f521194fe046455f4f839ee23e0c2c18f78a41f0b94907519589ea4652907c159241a467c8e3520da0c604fa905c1e71435243652c82e7121948261178758a36b46d43985207850e353c17b862d056a102c155520583d626da1ebc34507ad480e173890492270b9c48952018a221d728ffc5510c3a43d28fec27f0c4a124a8fdc1e9137d47e631882aea3ef2b641718b70a3eb0b8c54f51ef85be2c728f4c83d16dd23be17188eea3a323a416f8908a39f14f440651cd8b821792480c2e31201472625e84c719a1222e01380131115471e1738a6aa3770b848dd4a9785c623c23a2c2dd05c62a5a1ebc7410e8a1a0c3248e5f049a0f5a47cc2e311f146fe14382f7059d46f61738a6495430b8c55051bb85ce2952445c3390656222a8dcc0470131034e0698098a36b196423f4fc39f862cf28d9cb3b23630b944b65063881a418a8d7c2e512bd46a620683c0a34f07ac46b4d019a0212ec66c5123868a448a8d0c193032a0b428cfc05107cb192c12c825b086e0f9436583c70bfa0094169919d859a06640a847ffa20a1ffa8cdc59b118103a619b80e922220f1a1edc4f907b610341dc8469078d46163178596a2e313e48b7c619111d3f9e03e90e30772100c19581010051256e4ad8fe6a1fb43f457b511f878e10341fa47a380fa00a408287a2a10b069c4a94e17804a0f1a5f3c0e302090eee27c835d020a0ed2028c05109fa02541dd8bdb17ca45745f3817e97c70b5c5f14be78312097a5f2c023004a091405e83c697b702e405d908496ff066418449458e222dfa49bc2d717b5231616b8be491330b5c5f3465d85ae300a1ddc05122e20eec32e91690cba23148b8822f22de226232ed185118a45c411c822f074e197449b8cc71c2e1d043b0863b0c3a251270bc3af128b166c65f4937845e32e42a987590e821a0c7898a228cbb02548bd8e17074e251449b865d223e0ebc2d885e72336131c2cd8d08a337025427e917ca23f343c07e911e926f02541d38cef098e24dc31f4945874e251432e85b10bce464a4a2c09509fa33c46778553098e16c43a087450ec21bf432f86390bd225128c2d1850c9613f43668cc891330e9c44c8876a3330b746275185918a192c27e822f0d9a461467d865d074e34941d7859b1a3d461632584fd0d9a0e9c8c2865d0b62154c68d51858c9613f43668cfaa2f309fc14948c5a2e246148368239198a025467b88c508b245e28bdc01b22f523164628e171a1941b616e8c56889311b401443bb80a245c411c822f22de0eec61e906d089146562228544a2fb11648be519381fa471a836d06d22d30b74613506d874e226632e82dd0b62154c62744498472112444c4c3d889241b421b801b078d226644f906d10ef0b7461e43bb80a208e42249171113245a443b906d077545a627e916908b246148c8c0951a1a45e626391790c7d461627e864b0d9a348a44cc239089245c444c906d05ba30da8b8d16f22e124de3af91790e7e24da8b8c22f074e2dcc5ac91710cba2d0a8b8c5b10aa62daa32ec459012a13f41d387410e8a1bf432e8757027205fc076847d067a083420691849c2f13f403e81b71c2e05f4401814922e1463619e880c8893192c04a84fd00fa10641e3801b0656083422480bf0cae05242fe817d032a0b3a8c2c3c702fe46060128013021545f631e875f0df61c4423c875701da04e40bf517b816e0f1a8bcc4fd0ebe1d9c37d865f128945be27e916b8c96332a8b4c44522cb08348b1c3990a8941b604a84fd00fa179421b83db089241b40a480be80a301444a5d16305ae0b944a55163a236247289fc4f50d99446e16d8b0c8ee7156430e8772a23311f4873c6590e61429670984f0a10b091401383c680a30e9c84280512232439c8528b42a1cf185c325912b227e446c88290ef05ca439c41a915b8b36266a41ac61d106a0eba88dc64b0c2e44fc5b990ef16b224745b184c722360ebc8a8c59b16dd44fe89f8b78a25744ac5bb514f8b362662873c4c721cd447e22c84c708f219643b3863ea23b17c423c511b88b21d043a286fd0cba446a88cc051074e44624adc2e505ba256a7f3c91b05c22c824acc9591fcd44661179119223a441485282e5223e261c22c89950aa616c43a086fd229303f423c511f89ea447a89fc2e5134544e61728970a23b44645b98b43123a2de427a8b6b223a447e25c843f0a89446688f9105214a439c17289a3098e44644ca512b85ca268288fcb7316862d8c5bc84c716d6247488ec5530b621d043a287610dfa197431c8b590bd2446e3ab816108f144662a985b10e821d8431f4f258ebe18fa713ce27078d0146028895c87770b7461040519e4a10341dd80ab016e42142d18050a2070b944cd50e785ca263a1f0c73f0e96177207fc2e5130d014632586150cae0f941d3805101fe167c1f050d785ca265268ec5531e251a5e0f58d4287c30b944ca89a11336154c1d787410d063c4c47340ff8b3e2ddc5b58b6f075e1d043418d4303c2097a028c59f16e6)))) (q (q (q (ReplayFast.packedGroup 6 0x3d45ac80f516f246f407a8b6316e6124426385a116660ec45bb883522a116ce09c91c6892316cc5a1434781fa36da07ad18501ea44b20e4c1c9091e1acc8ef40f5a37a05648dd90f905c6131c22c82c324323bd4926919f07621f3453f827f0c421d6c31e875f0df61d5423b84790ab615743e78713068e03d4248924f09d61a6c2838142a49f0b8c22c90ed15b53bd617184c708b246fc6a78139045e2b6c55683b121da1c4c38a875b0be63bd28ddc5b3237549361718aaca48f116487641838c2e157c0c14d7b9af618ea2cccaa50b3147465528b408e8b1d14923436da3a22d02048c4fd0b72004c048836d1e19492e2668cb2a4930a34166524794b20b7c5885137815a44da00ac079002a48da922d11f059908f600c81df047a02fa921c079003e0f92920c6210c3a2f3a2d9c3630b6548fe16f8a50a47b15642e185ac8e3f14b438f84ee8b67168c2d9523b96b2140c5a845b389f648cc2d9501b884e2cca2d9c5b3237a2de480d9239899a13145a3501b96f22d8c80d875f0e222dcc5ac8b331bd737ac5a84e2d9c5a060291bc2cf05a201ec88f4abd89862af291ac07900f60b42051c0a3015a07040bc516b82960f9288fc28d051e00a2786d11f07e50cee19d8028928b119c27d8f0c8b6743e41b1916b246e44b427d85b309720ee423382e309862afa2d9c4fb0b660b8c56d8adf15ba2ab491484270762251455f45b389f6192c2d99234a46f45ac27d864b0b7248d617186cd15bd45ae1b1919f09f613348b591bd05c62b745628aad084e0ec44a29233157d2516281894521c148ce2338f0ca4630bdc917c287056548b609c90eca453119c26a83b8a2d713ec2d9916aa26f02e40ce9136a4430b8c16e8a9ca43704e427852158c5a0a1c166840b0565471e0d0817aa37b185c325917b8b7243da342c7130d0a44ba87ec32b07893f9e3428712954304e48df4051954201445b94aa1a4522a8409f8419081a4642550c051233d245e16e8aa091fb23f48de89169fbf192c90a49af85ca2642028c5a500a11e8e0f681eb135d01460288b79245204fc20c840d232201448c24599a4422c8219cc1ed03d626d2028d229078a0cdc0098025004e04fc20c840d017a0ce48bd8051074e16648c887a3047e353c7ef84fb1fce2d645b190fd0ebe1c4487091c69fbf04fc20c840d2322367e53582e71239166691483c506560cdc013813f081a02ec05e80510c32192c03e8599067248a41e28013004e45ec02883a71fbe13ec6cf8fe6a41f06ac8e14d9f96462d645b181ab1b3e471e2698b50a263102c166506d8c1a180c90743e585a60b3c138823e867301441f283388f4713cc7da87a287cb48941e28027027e02f42068419232208fc6a783e5232244c42a982e32322471a445c2e305ca240a2ccc4f30a9241b41da81670cae16dc11f921a867348a41e28339066e014430c85990aa60b74325888b0c36188430982871725222e0438a008b3348a41e282e500a218642cc84fb05ba222c915c5b7111d222e44591f4a4530144912c5b522e148561438838a41f08742cb506d817613cc8364daf9b5e246a480c2e5120148360f489cea3df43cc31c51c794fe188404389b69093112c424517d8c5e184a849c1e7146d41b6055840d2125222e2d9888a987b185432582870c5a184a1f2c5b3241901468be91c700a241b21eec0bf047e0bec166405187ba01448dd43dd8b6a30f41ee83e4987b16d461e51c780a2471c09f51d185c62aca8e3cb43081a10648c891bb85c62ad28c8c5b70bc945f60288c2705ba41b26e6c1eb1b9936366c6880c8ec713043b1506d80a22d0a532d1ef14c937c66f88730954f13dc0a882d291f3115c66648ef91de23e24d4c1ed03d626a247cd1bb23a123be16e82e511dd1ebe17288f8811713f404543d7868a4242028c0510b6a04fc20687af0b6e0f5c55348fd85c60b9447e4aa7954e0b948364aa7a37a46421ebc0510b6e16d432a87af0b6604fc206854509720e9c1eb82e305ba0b945538fb512050f5e5998b6b14d62d641a283d68f5f169402885b7242e01442db87af0b6616d432a83a7241e04fc05e83c5004e08fc8e3921d1a9e44b487c9185242a131c1718a7f0c4245f2907cb7916662dac5b18a6b16b20d1426383d788b211dc1eb86ff0eb214f41248e5ea38f0b948e340518b4a01428c8c91714ca3ed48f74051a41e01448c8921320db2dcc4cf8fb520d946460289191242f2dcc8cfc2e315b52b661718ad8a3230144906919f19ee348c22c9190a2cb41b45b944458c9643da028c5a500a2484c9079165242e1112909c40d24252a9616e8aa4a42f485440181b7243148561718902888b4594028920f242e13d4222854914d624740db9214a42f4594028920f027e103448e8fb5242d4596028920d09ea11148b2919e80a31684028476185ba3062028d20f00a21d84912522785c62b0a3bac27f0ee947a61a28cf29abb07a487a47619aba44b43b0918585c62b7a3b0c459222e0e9c8c2876121f30b8c5654761898e0b8c48190f909fa223c2fa91e90e261d8441e859d15ad47a687084b7157d461689882e315962ab42639226a2630b8c56a512d85c62b126aec91d16d62d645bc8b6308b2131c9138b33225a13f444785fd1aba1c4c3b0883d0b3a2dba6aec4c716b245ec88b83a70eae438409c8b512262) (ReplayFast.packedGroup 6 0x6d455983ad2452059c1f3854c956703d406684f70c961b344d585bf0c3206d440181490a4210d4559854c95e70e9c2d841b581ea13dc32586b3226e06bc0da4ad985820aba561c1670319200e27b880302ce151a559c1671a712aae2a985aa935703d406684df0b3122a61d88c7290070f0c1f38544819b485c2a980cd156609f42fe8287100626ac903927724ce0b8c22c855315ee22a459949ab850e154c9408a5914e618844d548038c9603d427b921d156617f432b82870aa603342df8aab240e499c17183c910062bda559d21d0aa6033452e8aab250a297455580f524ce2acc1718af6956742441718803836e13dc599843f10063ed45a885011c0d2aae2a99281240d297607a89f5836e245e17b831c915318846fa4791823240121b6c2dd15e508f616e8b76836b1e440be40cd819a17f40da88a924ee0db45bc8ad9244e245c19c823c922f0d1464b48a9819a06d42fe80f509ee192c1ef80f509ee3f9c2cc81b71007135c6fb479189ee195c1f48802836b06d49284715967a3082223c1b7088d06d607a84f7252206d2223c4f7251d06d607a82870c0a138c6b440cd836a49448fb81b524a20334561909115560b8c59843df8b7e195a066c3df036a494407a84f70c962acc6618c69194a0ec406684d7089610e42df813f1caa195a066c4f7184a06dc06641b587be06d42cc80f5087e03d41eec1b709ee033211ecd8923c106d68b5924301ea13dc32586cd09b206d40db85470a9a144c22383e91152042c008800b07ba0be418e41b58e8a1c5453280f51bf207ec31584d90c2a10fc07a84f70c9615342a281b5035e144c713823d02ce05a41f6833d101a1cc432c91e114ba27d458a80fd1efd08f692182cf07ca0b4c15181dd04791c566b780f487bf2fac92883df1a4633ec8488c9687bf2fac9288917193e330c634855307be04e46529289076243b438987150be61d641178d4f175249a45a043df98d22acc64f80f5036e13dc1ef83e505a646fc0be8011004e2ea43c88d2906e2046451081e91f9e3f541e58fd2922f47445b8927f2122245a93fcaab05be305a938c2e3166547ee8fd8a58a4a349c407a4beb97d63f9a89ec149226d3f9e2cc80f5036e13dc6748cc919f6115c21f8fb50a02381c5ea91bf16f204e489e8f1c9c0f115c31381191fce129409c870702f61bec7034b3d85ba2cf25f5c0f509ee4a445f551438a4210d42a64beb97d6299289ed13d09d92fae07a91430e8a4944316845909ee10fc805928f0a02065c3598521027205a420b84ed07da2fac389525181ea450c3a284590c2a49440a484f7087e402c947852102d2105c93f91cea28703d427b9143252306dc947c4e31bed4a368b98d42a4e313dc32592710d994a2622c845f193d09262e18248a1f313ec2014cd1898a3342709ce1321d903d687c80f524d9326e2608c9a9357021c4d55207a50a2ad2277c5ab1c2613ba8cfc6db0b7d32c631786130acb159465850f9a40e467c87c5207a33e2d8a902c3570769467e90384cd240a467c9445205a512481c1719204a513481c2668b73251229aa945c40302ce3692944c553240e273c0f487b29abb07a493c4b578aa635723d9c7b30add2b0e5ab8ac28a531304294528789a62f82902d20521e54a16562845914d61dd453f5283939e0b8c4db528185c62d0a903d20715be481c1718b78984b0b7c612468b87621a2a5abc2e316ad49fe19e83eca4fb439c8f04b71954a2d5a48bc91716e11ece29e87b2a4f747a43af42498bbe1d2c395873f0efa092492d50f3a1e618fa3bac6210ee949e631c90f3a1e61df293bc5b5088944c6382875c9fcf189c08c8fe6892b189c13f84949fcf3f9c2764d89a1ce36227c8c28722623e42903d20724eb2b2c939c2e316c545ae011916aa443488458b469b8d36343a938c5a50b7d49be0f69204a4d309fc3138688a40f03d493680f5243a49a490b8553240e185493782e314fe09fc93885a505c6485c2a985bf111e49cc27d80fd156949c617184fd24e249ce171920d136e0a4c3fc8f12a4e303b407e8ab509aa2f82937d217240e2bdc90689cf0efa1ccc331822b041e167c5b7526981ea49a4936cad505c62daa934d2690a2e487407a926d240e49bc0fd8fd9241b4814171920ca40b4814535526fa4220b8c5a8811915ed49b6281923b05c62afa935c4bb224549a6562926785c62d62932c4fb2451498e08f8ff6a4c333e48f28ce6a4bf313c92ec2dd16d5496e2a985aca4b3170c5b74da58c9636941f24ee7841e3b9a92bc5590c4a170c92ac20f0b0d3f9e7f384a49b5310cc6d452239c2616aa90fc02708e1482623e90e710190f4e1d883d29bff37fc8fad1f51631297616f82dd14b92c7648b8b1ca1230ec41a291e121221bfc09c85f324120b4a8a1d223243d299648b8a649bff0b7c8a14a9b856e37fa342c45f0d0927d654d81e913e9494632583e505a6008c92846858a061a148f25253866601aa928c02708e2076a927d0e70ae5471e25884b308361472697c17b02fa1dae022810a8a53187c3b543d58a520f52426c61d109a0eba296cd2f0a5943867f390e0a377105c09f518588da184a77ac3a7067a0faa6dbc45f0a0644ba69bd1e518ea491c650483588161f3615182cc8eb70ec41d746b385a634dc16740f58b4603d234dc5c31a11124620b83c081eb)) (q (ReplayFast.packedGroup 6 0x394082470ba21e1cf2320c4f30e1508062bd8200823b190408e8e7e9ea30e5c2a645058a0a1a02137c1d504de087a791c03f0215105620a833100d5015e02b8059053939962db825884ef09dc1124e518df63c726b1c3f9085908060278200912713cc22589388eef17743bb856c90ab0f2c2ee484989f20fd2423d0e30771211623784b28be7154c29e85f3228615ba1f0c3e10b55200e39586fb0ae61916148847c8803456411142a7854201ac9298027054e088a193c401064e0dda320c12902463d1a294c1231fad0a3e40482090a52224c14786370b0f017c160858705790a3e05b80b30a3e0a3c08c8849200d0a3e147805f1052161e91888028a53233442480f0841322b429482090b0e18ac42a84c31ea1161e4568209099a2332104c2090b0e233431588928b0f161c10488cc8b0f14a442a862d115a20a405980a5038206ac08c8fbd0c8a3f02104c529002e002c31b86410a0239442c388450c66358c26982bb021608222c3c5291ca219044568503108d084e1098586907f401c7328edc8c8314a4456861b241e2152294c8ad230a1904404883f1126227c22f90e90a521d7409c8705225e20a48df8802917f0b8c17287788f030b5c1728780907f4614424480385ae20fa320c8091fc223348c288ad01e2190431688290c52017c00b800b100621ac791810b099203f47c7480380be467c40188bf22aa1ed27f0d18500c2017c46680f10c5a18a441484e11126467c45f87b5041e3f847f2519f80c2017c250849b117e1ed41079098a31b0a5415e5185a30a02dc05984d30a3a358a8c2c62b119a2024440861b2326227a764c4d31d9145de02f860f0c020aba8b5c4db1ac53f8624c8fe0a287496c0f0913d845e096240ec5bb103a0ffa2cbc6310b2d44de09f85b524261d0a49bc595126d402e27a900a860f02541834fdd89ea4a3a652c5bd1fb92e062dc8b80960f0b7458348b58c9632921d4c07507510fbe1148fac87db0fbc32a83ec8d4b160c35288b4a22301048a550a78e5615ca5c7c4dd0a8d0db61b68b8e95673e8476d811f20091ba6044825e87e701dc03e83f2815f27b4559401580f201ec05680af0dd20052807c0af201d0476094811d1d211ce60db8738a12b116423e509188d64572814c0a9204d40960c9915c9fcf06040be80e303112b165628c5c9fab04fc0014fd38052052c91b4c8b8c6646120dacc8b03693c0e2668c6095930b545294abd957a2b2274bce971d523c0c7404fcf8c96037279dc2d717dd3cc60ca830903813b4603c807b05a537de03e8df69d6306741674e57a14e3cc4125906a9cab195c8ee817c9c4f0b7491f46d5806e1b52703c19922b91d260118748999b0bdc15e48a9999a22a46714d578f3205f40c08079194a038c6ab804d000637de19580289beb0f142b0832b07fd2a261718a889b4b0b648db4d899ade3dbc74181231e9935be6b48e9902523f026b4c11d023e3ac2661d1bf057909c61388244994b009c011915d22ee02ec5f5c3c700052f6619b83c087cf0f9c16e90248ec31d845994ba984ea088259ec2790bb12b1660982ed17a923e694488f919492b0e31889ed0c252afe58882d717b10c2605480a706112ace319909493db0a244f64a8985ae2a22532cacb158a140c55f49ed851600a24d5c2dd16a124de13b822088ef17a423b48c5926e2c5a44ccc85076233ba424c8ad113e140c4494803910212ec449472d89f6438c014810108051b7e16b89ec8d670b7459943e987d22fd234fc09507e110f68438e571da110c6026810a87ef0fdc16e82d516150fde4628b2087d30b5c5a143e791322c8a072c0e501ce184a1efc19506110c1e27e872c851f0b7442a41c58c8e431a0dac61d19c106be11e8c5a82d30be436f40dd89ee195a066c00b003601740308371074900d607a84f7001212e490e81b71bed002632580f509ee033430c80090cae00d42df84dd01ea06dc27b818c806b03d426e864b01ea13dc30c8657036e15342a383e707d244f41dc817d08ce200a004c0cd036a002407a84f70c222cf41dc84030c6e0a1c15d828d02060d7414781590c960b0c1a991110782434401a85db0896063486a816702e20fe48148f3b200a038406383cd0d3e143c21640358c3213dc1ef4009967a033430c80f51752192c27b8657036a0024561843d035e21242258521083618fc3af872b14ca2acc1e14009967a033407a8ba9036a13dc5f580f50c3249dc32584f70cae176c8b586370a4610f40d789ab05761acc72283c31f422124225900502d211a4183836501ba148486a80571e760f1488890c907ee01bc063803521a207141938009086130965c78119185d2b0e30c80f509ee0eb42338633158529968c68a6497d70eb44d5818c9753033430c80f509ee192c1ef8b3d019a03d45b8c4f706ba10fc36283c308d213dc2a6854502e23ea41f64b3d819a137407a4af3845e2bca561cac31b4906d62cc85a5036910f607a84f70a8e153489e843d0a4106d60da8598900713dc8a18802935706bc0b386b2836b26ac0da8605050e35a20dac0f509ee192c36685bf135603340da8ba9242a0c0c5b880f509ee192c36685bf242a0c0c3168619167a4a2a5d4c0f509ee192c8cf86cc96e3450c2a34b3d86ba402c21f83c3060e2ace8e983a4836b03d427b864b0d9a16fc4d580cd0c32) (ReplayFast.packedGroup 6 0x43a891c3452246439c2b652c19a3e34942e18d22a57f18bc25952bd8896139295dc4cb19414ae627c83b88a37146c2a2517d8abe45f2934c22504ea0b32709c2ad055e09d49344a938762384c2d5474d85ae2a4a343c74d0d0e46da95bc665052514161b984b2885b0fec2164083806e0d2c2828082a56b03f455752b3898249e2958c4c10f614abe0fd81ff0b6e47c28a9c2d713d50cee08184890675402622b861f22a53b8620f8b3c9c4732642b491331c4509de2c88276953b0b9c1708a9c9dbf3b841e68ede9fd737f4804424b84963faa91fd23f01f203dc59d409d81a202728d4c3bf23520e92956c04b008e05fa904c345241111260738448a557038c0a840d3808a034a954c0e3254f064c0a852a581a244260228098a07317d42ff9108a05740ac753822920714a8e21385dc8bdf1cac35b85ef0add4a866a782f71b4e0aca94fc3450ad94a761b588a4a53307ac51a505f99de2d6430e8cf50c422ee430f8ccf146a4a742658ca7075a03b494c905f19e14a662af9298a53b28d430e8cf50c422ee430f8ccf0bce18fc3af872b0df63c4c678855f2532329c07e929b8bd211e294ccfdf0cb9334e2de825e993f102c8524c99804a004c082497192e203e407e891892e325c407b8b3e917b22f464f84cb099a3262655c4cb1955327e45e8c9f19a5070e21f81c2993f22f42648c9ea52f140c673529583264552949c19b22b92ace55992931e9204b47495293824e04847405291a226147a947c6030c220ab2945c62d05591dde2a887769df33c1c77c528586ba3d5293fc5bb07fd45d616f8ab69f5712f48914a7794ee0b8c5764b0185b22c026cec19d0a3d1b8e32587008d3f16f434f427984f2367235ec1091d2d067e273819e8cef445c1f644b580661af20f9c229038e00c47d581f3096a19da10cc219006245d233cc6af00661b8c33c8faaa4d3456411052678086442a357c3fb0d5d4956166915ca2eb45d402a50dd83b609127d5c0cb00a914ae20b90dc8a4b14ac29290369f4f2a0416c82df15f13cfe6298c0d05da2f3a77dcbc9189e0bb46044ef9a0aa3aa40938fbc9db3049c096812f1e7d092e7e5824b1dfd296631984b091e3296447880fd11d1296607b80f914b12a0616e82e305ae2a021a4c3491db136066c08fa6926f24dc7d583cf1df524de1e883cb1df11af606586bd1ac5165620e8594858f185c1634595926e1654013806a87c7013c1b8432b8092185c30c832b07c5358e1e58d62a4a3271c16b89e68573185415c4e359c56128471a4c0185823002921c2d303320b3291fc96d01fa2452913c0fd01f22472911d2230356069c46b522393ee069446e520f97fa2ed41768c32a3f726ec4d489f8a3df119c8be4dd38b6e374a8eec4270a613bf622b84bd08f121d62dc91dc856321d477e407980ee01e4158418d89ba06328eec4f906d20fca87bc36324652fb627984dd17d93bde26e8e4489d70ec491184ea9d9b18447684eb78b7a43da747c15f1e2908461088ef69cdb3b34736824b1d6d1b9603d80790dc9354e6a98e8ea127119c26884b29a73138469c4fc992123c4c46b4dd5a3de2032665c5bb199537362dd836f1f91361e30b8d598b76223a6a0c345101934c60658e188433071c11482189a57350459c4ac7932a07ac4734a1985c2243a4b9c9c316b607a452f47bb8f46424c56343d987b21eec2b94475824204ac6c3847509961334096812b01da185c30c865112e6098410a8d2b143234c44b5825f0c2e18643d380f723f535060f48a589a63098430a81b7244e0b046b283a1072638bc2158e2a9433185c30c8ca9143207ac59b4d2b81aa35646ea4973825a04846954475825a04ac09080ed0c2e185430c897308ea47745108b41196e07ac6a08d31036637346ea8d471a6a07ec02781ff004e073c1d583709bab442c10a80431b9d34c63298d310301373630c86151682185c65b8a2103d634f46acc261042a35641d083931baa10ac6e84d418c2a0b046ca447581da185c30a8619247e489c16084751b7e35045108b41196e08546e64973a41e25ca913c615247e0b04913523f836e1ce4698c2611a61489e714839b1a81485e1c78544a42b0a448ff5213836e151a8b9d1730ad9483e30a84cb01fa03e448d426b84d63892903c08d04bd0f8e1f18370a3ef06742a351dd8c2a132407e8b609c37144c70d4cab899a32aa4b9c6150c322d0407b8972a3a325cc07e891aa14b18c415944ef89de0ec42d785ed214913be1d884eea36f189492a4d7b8ab2170c6bd48558b8621541d747018c321c0286ec337078d07160e290dc99e733cc560519f84760b4a8c2c16b122d455606a81bca28713e41b483b8815f02bc0144eb183363ac2897c61f0a06449a80cc4f702a1211e27d88469edf2fac19580029ed701341dc4f6988be378a7afc6210c753c2627d83b482c7058c0ad8f089eb709cc1224f5589f20f0a785cf0b02be056c78d4f0b9e16058c80c4ef79eaa3bda778c9cd1de13bf677e8f5f02ba3dba7accf5902ba3da27aacf6b02ba3d6a4e6cf5502ba3d8a352c409038e0c8c35249b5948227340f689b4a1d3079c0f48b689fc33f8457781e714f13f860f581e914a13c1e783812f02464012760cec1025e048c7fb4ec19fc23a42294cec1025e14a27f0c1251da93b0676081251d153f0601181048e7b))) (q (q (ReplayFast.packedGroup 6 0x16843e28f730f0a13745f08521127102d62258e5d016e02d400b800b036e0634085904b0ca237a42f2414f830e053c2cb8425054a116c3bc82e30ef5116e0768e5d036e116a152c00b1cba005c3bf81b7054a1e1c085845a8f0f397405b80b300c2137484987868f2f06dc3d0477f8032002c0fc80170ef204143bd81e71ee5165e72e80b3002e406427b91bf0efd10960c38e5d0b2e1e6402f805d0baa109432b85fd0bea1e5c15983150f4340ac02e811c8f030e542a6477f8f021dea212c5bb1cba061c2ea80b3002e169c3bf81b7063a0bdc212915d1a5d109672e80b70166137421287878a42484a3bfc5bb00be169c31885bd1cba0294005809904ae48c482d45d58f32002c00c873b0f41165e0c387990baa1dfc3c386570b76165a3c3c77f09ee1ee4989477f80be0174005801903f210f22eac05f0bfa17d41574597a2ee02dc05a806100be17542cb85a6830f061c413814f0efe1e1c40f8e5d036e1e6402e87bd057a044c77c87970972137475b863f102649ec40847bd8f7a0b8c3e84787904a208c993859b1041053e0c3814f0f0d14ee26580f92369053e29d87d510d6002c00b8159020a1f940a78f728fcb05643c280f709ba13cc5f091a5100a1fd43f2833d0c3e20fe6c68b72829f002c00b8159020a1e64052805f00ba20fc0a780990b7a195c69382291af9053e72e801702b202cc02f8891029e0a1c17b90a50b4d224672e80b5003246fc1228256907f0564052800b0caa20fa435c00b02b21e6405286170b76195c41fc4f50132097a3eac00b1cba005c29d87990166006439d81ff0b76195c80c91bf05b60b943ea47b98032002c39d879900ba005c08281ff1d2e2acc2dd87248f0f0b943e8453b82b222fc17387b888b7017c02e800b003207e408e902a880f3e1473f82291ee5061e8c68e6d09ae137422d8187080e224222dc017001614ec0858112830f12e487284dd09ae061c203c1191fdd061e3b386930ebe1bec435845b030e101c7294187822a401c0c3813288b7397402e80ed01f23a5c0db8786880f148c72e805d002e002c2038fa31fca20fa203c40708b539b672e800b00ba2acc00b8e6d1df1412e72e8799014a002c39c85d10dda026a7f2c1b7020d203e3d2886b101e204a7edc05f1e8a3e3a407ce5d00be005c00581191fca3d14736805f00ba04644078e8c9cdb06dc0824e57a4c63e5a38cc12d024e3d1a36ccec1205514367538fbb024e412a23dc2291fb5092e7368e57024e092a1bbc3fb06ed116e8a0850d0e32468c36c837708b611ea995c5bb0e014ca61cc83fea64f187499153258b862dca991c5c31aed4c8604a8cd2a63f12847fb40cd8b42033298ec4e520a94c6e030805f1cea31b2244c48908614c6631483b2a62f136c271828ea62b18846bb531380be017421e531188961792987c4f30a894ace2e185dc922702dc0598520831b13cc0c647af8f5e244c53048ff91fe0b945334f6d89f60f0a2d5c5c30b5617724b9c0f91df91eee30c80e5090a452a0afc7bb12e5056e0ad815f02ba3db20adcef302b63c82856c5a9215948ee91d8b6291eb23d45f54f0f80de01d4787437b88120dea057c633096610bc3048611015d0f5e1d883d6a34b137485cc4f30785403687183b480b70c8c02d40af991602ba7f5c49d093642e202dc05b08124692782c61f256537f66fe8feb1e0a0f4480641c38b7a070a986cc2305ba2cfa855d0ab093a3fba985c41f0a414c262a681970a8913ae2ac85c309d54a6e37d929a9af718746bd505d808e07fa48dc2db05ae246a81fc12720b9342e093903e907b1a6c685467da5c219f439345ab879616aa3b8c83d0ee248f26aac2e505c63552983c1e903d629aa479c2e511e54c1666484c91a2146d61a291b5253d0a9618f82a506394c0e0cd84171c2e457a980c0950b7a3c3297fc46b0209450e8a1860d17014bf61d083f4a5f7109c2f052f9898e450297bc4d302110fe62ac91b682830fe40a04e77824a39da97acda704ad489e913897501ee2d0a979c01d02094bc694782751ce94bbe07b80f915f94bb6233810ea3a3474407c80f716814bae3078e129e07132c78152e998960b745b34ddb8c0a17f4305861121b9251e6ed82d705ca251a898d13115fe0b6c487513185ca0b5c49e44a38c3e117c28186392262128a363c6190d8d4b9e3138bd4a5cb0b745b952e38c3e333a950c28b254147be30c91ee9aaf192c6ab40358ad600d2004c56b00112dc626e8b70a58b13cc962503989ea40e2970c3fb0db1451e12791469f4f091c7d3520589f2481269cc4f91a712ffe2698bfe802b008400a41b58c6e06d2954c5b704bd4a960b892a4a223059c9544d6980ba4442465c797119516d60908d68802b003400a44378b6a10da96fc1fb03fe073c3f752dd81a21d1a8a5c04b229505be0cd80e302de054273ac6031ce94b6e27984df0a894b6608181010ac94b5e1d0839b041949ae13a822499e70d142638cf2a11f423c31f50e78aa249ac873929ea5ab16dc38052c785da4b1a969c0f5088b16f422252d1a1ba095a892c56b0b4d1ec689287b0a59f073c7ad52cd8b6e4abc12f52cb892e145a948c19725214b263e384b2843b08740ef52c78502377a962c4df080535de6bb863aa27713dc89d521389ee484a49cc4f312714b0e2de888e8f2313143c8451b8a36) (ReplayFast.packedGroup 6 0x369607a8a809a9336946a44ae195c20b6416b8a5095c329b41718ae08c5f18bc1c184d31d352c0e23684b295932f142638baa951706742574a6195162c0c16c8a6095032a047d38ac914a939763e384ae97ef13145fb4e5b85ce0b6c5294e5385c6480a6fcc61f0c422eba44ec89d04b137de6588d289be3034412d4d7d8b7a1c5a584ca6705b22c2228dc5150a351c8e30c872291ff23fc6be82e71231235e4dd82e511ad2a2e16b82e3151537a60db80f49bcb369c12c4da9808e012c0c04c8b805219bc6454d7d85c623fa6b7c5bb1f9d34a653182d905ce2c1407a891499630b8c16b82e5151a03d447d4caf899613346574a9185c60b5c47f80f51521327e8e9854d089a1aaa64dc63d0ebe1bec35b8c6fa23a0a4a4f0c2d713c12df6073843095ff0bdc1604ad796fa0962561d15313952b061668846950f0b944724a33815202f422949ed82023c22466c4d3119a12c24d3c4c7097a31ba49fc9f705ba270a489cad705c62dba466c19d238d232e58982d515fd22fe0548098916332cc2608ca0915b10541f6489f85ca238244ed1b904b522463198467104522061b7866e90fb44cc072487b85aa0b74581487189a64152435c35309b1219e56b82d918192186711873c90b70bf418e4847908e0b5c17189a6908f26e416c89a490530b5c4e74827850e0bdc64f8d4e904b0b944e748238c32184c3278402904310ec22780be903f326c654481986020c0c05f481781263c32409c26104b920464e7880f85ba2802396c4fb0c1a1cb42014809850e0ab2402c25920ba096a3fdc2dd139d1fd67b584028fd7131495d47e5898a133466a47df86a600a23eec8e505b627aa3edc28705ee0ab23eac4fb0c22116c1b28a868fa32dac3e5c2d718111f1617f80be8f870b945b947bd81da3c2228dc46709e6146a3ddc33d0f731344976451b89a2146a3dac2bd23551ec604a84fd02f9033627e80cc8de3117c37847a5a5aa03d23d0c4c103f91e6621390028f2f1ca429c925a8e47119c39147938caa097a3c3c5290f0e40d40938fb68f0f14a475147858f0a0f363c383cd07963cd23c3d0c507a23cda00bc0170f260f2c1e88e728f0b3ce486783cf218d0196032817e8f0734a42a6477fa21e42223bdc09707d9002e00587ba8ef3002c80640af801602ba3a8c00b22951cb600592d88677002c19d4449801611222b2c00b0ac91c8e0058cb084f3002c13c46f780162b0a337c00b1465175600590a28b2f002c4234587801649122c1c00b1fa514ce0058df682d3002c0b444d980161cb222dc00b13d910960058da88753002c88f4357801648da164c00b05910a9600587dc8547002c3a8428f801624fa05fc00b017d082e00590ea8053002c01442098016438a103c73f0e6d07f628187b0837706ac8ee4187a58600d20a9c5510c464a3208ac5ed253d044e2de86cc82230d1467985e70bd237c42b640f1a3d22b02052c4cb0149033604a830702fe0e9c90d40b78b7a025412e40b587621e0a059c023243d02968f48f2480cb40940c040618326059c0dd405f854609ba02ec3572571006e9528171020a042407386c480330b2c0a940179dbe39c2005c7b5014a0194030800b1cba006c00b87cb0216017c6fc82b509b2006402e859f0b461e943fd88b101fa07ac73d8f41024e3dfa052c06500c2006c02f8e5d1bf20ad4107882880cb01840058e5d0036005c3e5810b00be136402e8fdb1e8a21846b7406180c2017c72e800b002e019408289132425019602f806509e601841e1801b016e02cc1ca852125b5019603080651cba006c15a805f002e002c08580a51e8a02d425f859f101d02d640b801a814b002c72e801b00ca005c0858061056a017c00c805d1b1206dc3c28f4d030e396a032c0611cda017a030d3170035017e00d80f10a0245ac14740198036002c00c8f4a8037006c3da4053a19242342c190da8037202405a82090b0e02d410480cd0ca619544568799016e02cc052805f00ba014c00d801700160a3c764810b022606f40b5832f09fa0f041528061104e201443e8867113a03f47408f871e923e7403380650416081c08881150751018605b801b0782002c00b8ec90216044c0d080610fbe1f443ed81fd0fd5018605b801b0782017400580171d92042c55984b902260684030842521ca1d7c3b386fb0cbe0b8c2978501096e11548a4885b0f86477443d85a12599109602e8ab30972044c0d08813103203f43918f9d1eae139c29742a5816e02cc28e931a83fb131c872875f0ece1bec32f91e11bca14c20a7c4c1225d041e83f8eed04524272066c0cd016a0824764828e819b033400b800b020e1e140a78186819b02d406682a5016e02cc28e81fd10510a9646686211102227c8c9880883fb3974030805f051e4c6c3198c6d062a21c20cfc115032219ba066c0170016033408582bd0225053e00580190baa07e2066c0171a5e39740598017063a0bdc8ae40b59cba1e6402f805d029e02d42db8641019a175446581870f2e1e12066c5a1014a002c27b84f501324b3205ac14f0b42005c05a814f089613d427980cd09ae14cc27b86f701664064005801b06e200640fe8017020e02dc1e080610f0a1f147a08f791eee3df47bd8f531de63e041e8819e816b02d40a7418780be017420340b58016005c05a8105003207e422580b70166)) (q (ReplayFast.packedGroup 6 0x3d5c0fe8d7124ae177c21185c70a6606ec802839907220e8c7fe8fff1d2600cc35783230dba46b4254834b069e0f2c3be81e323be1d620cfc0570112188431c87670cbe1d7c39f82dd1b4a24fc4e589c5035637548ee89bc80af02240cf86210c721d7c39583750e7e015c0d18dd508c5068e61a8c1c80af022402b86210c721d7c39581a31a3a0dda0cfc6370b4e15fc317819f189d14ce1ae820c83df30fc68e8b1680af188431c875f0e560dd43b2866b0e7e1d744ff879f13f226ec2a9877d101a37540f7846313de16ac02b40519f5201421e6c103020219ba044c5a101110ae610685330d3d06a616e8f2e826f0b943d3408981122dac16e8136811304dc31b82bf035202241e686370c420b742ad82e1160e253432580f11216135c15c86ec8ab70afc0df891120850f3631086390ebe1cac406833d0f720b740df891110e1022679b81370ab60b740d48637057e190431086390ebe1cfc6ea82d5079a02243c8cb3701e22ca2044c6210c721d7c395873f1baa20343b3865f0356470c298850101110f3657e80f115f502260288b33067a0f2c1e6875920a2022411791a10381156e0d486210c721d7c395880d067a25120d4c1370352156c31082dd05c21e4408c890e8f2318dc15f879105c22c1c4a68d950c9603c4376890a8f2306fc488931c8ab7186416e845d09e62c1c91588ee88bb18dc15f81bf122228640f2c1191f7906a609b86210c721d7435f875f03520b7422e83770ab600240f2455b8c721d9431b82bf0b6e156c95e866da39a17ca1bbc6210c721d7c22e863709ca0dda22ec8cb16690dde31b82bf0f2107969638a531aba26e20d4c13705ba18dc15f8af316a204646cb92d4826f188431c875f0e7e1bec3958637057e04dc7a588870efa20340d4803b092e0794084866d137624243ec8b1103c603e41a184791f4211741ce8391091a3e7c7cd86dd06ed079631086390ebe1cac1ba8f4b0efa16dc7c381bf0cda242458b81a710e106a631086390ebe04dc4a786fb0e561df40d481e5121225cc58841a98c4218e43af872b101a0cf41ba85b70352188409b894f0c721d7c395877d0cda366458b87a1162919b617291a6826f188431c875f0e560dd409b8637057e313c31086390ebe1cac1ba873f0aa61df440681e1067a02dc231864189ae156e15c8e330ba1118e406833d0aa618844a28461010e2c5c5878cf3162111864f880f113dd0dd68fa877d042726a48fd81e914a904de2db86210c721d7435f8137042630ac58c81a3023209fc3718efb0535084e2db86390ebe1cfc37d872b0efa20346ea833d035207945898b0f1f562c420f2c1eb052227c477e89f2835319043048800834719b461541378b3a04da0cfc6210c721d743af873f0e56221c3be880d00762c8c02bc5530d7e188413f8775010e015c2ad89f2826f04dc4fd8c2d188e2c6c62081eb1e0904de31086390ece197c2ac8b2304fe06a40d191c30a62067c62786210c721d9c34981e5242a032c09b41a993ee021c61f41a38c4206a40d18c4f03cb1d7c395877d101a00ec39f88870eca173410985590eba07ac8fe81e50f3a27cc231846106ea45fa3b8cb8d172244f43b84f9d85c20b744824f878c8213447194f8585c2265a7b5c5cf21b530e68c98c3895f30a0457c4c358c4218e43af86fb163203f48a08c349ed3170c9514f578c4218e43af872b09f648cc7a6c33d05ba20345b54f4ba1062c626ead2790aa637547a2c1e1067a02da465c73f24f2154c6ea91e903c20cf459380b70012232a336cc1d0cda2c624aacb1b05ca255279cc4dd100211a41e282dd21a22c9c1d88b44929f2c4c172894e8b972d242e4c2e512f50dd62ac85c906ea1612109c5590b96084a4a9c2090476392a0d2c953034a421461f4f0f89f6361a6d2cda511dd053600e814c8223131c088418789fa061a5bec61f25cd128e26084a2833312145be4019833200626abc64f1aad2d1e0388f0e8d1b11a4902403d8d1a003c0aa864f0c9600f401f80648677120419d42b5856a4a2a2eac64b0ba9086611482188b0f48d42c341bb82322d3459381bb168d3cde5798dfe94df0b8c5374af380122a0205bc0b715e60c1a4a9c953035626226ccc9111212069c58b491185c206ac4884a9d9b322dca4a8ca9d12a124f6262893c9e6b16dc3204f258026024c0268f0c86e301341b8455b88c6156a778c4b90a9a22f270fc215063d33460b491c0961313743c84a9181ea2a42066c33d01992a465488b0896ab03d453041fd85ba2d7c5a681ab03fa2d525f1ccd117c62c7a668c2d51c3d2f7661f82dd16b521ee43d8bdd05ae2c62353c4cd19a1156e35f81191bbe0a740e38269042e1a9c246855b08c2124a618c791186122de4618887116d396e673845f19f1077e11d81de91d3396c47482d9120d3b7e17288d8952f0b9454b4ed79ed22d62729c4c7097a2d1a475c2e51ca623aa499c2e512653b26172892c9d1f0b844964e819ff6049c76b47a58c961e9273fc4d317e139ee1ae83f49ce7041401483530ef139c616b82dd17bd22c626588b0829b0094007858706ae08e40a680be871312c41c484b682c73bc40b18e8f202d207e8e4881e9bf318746fc49ed8c1a27b43374de388b2378a736c4cb197d307e2658c1e91a30b9417188d0934b269446882e311a5269617282e71349) (ReplayFast.packedGroup 6 0x19c621862f09e61ee462890f7067a06420d2c06700ae132c38a808900ce2dcc16e8057097213ec23383b9067a019c31790f718a2064644a8c488113015c262806725ca30ba033c06700ae132c0448191170a0b8449241918112015c26684c500ce06a40f78191037606920f7cb87171206ee27990f68353022402b84cd00ce2e4c0c881a50f720cf431792411b1a3a3a0d2c2e11255064626282e1124d022602b8067098a132c0d1808881c30cf40768f6c81132e1c5c2862f128a490419e83631b1a2e2a033c0570996019c044874480cf022402b84c5099a019c070819109e643dc02b8089098a038416e82df14b506468ba8363128a0b8416f88f681c3019c02b84cd098a02240c884f321ee03820c8c1fd09f62542033c621032218ec3af872b035207bc02b81a9098a06440d281590c6e0aec5b88066835302246d2419180ae133426280892442188431d875f0e5603843dc833d101a37fa070cb1305c62a62044c08900ae132c4a680e100ae1314044862109e6064431d87650b9a06a487b859b0b420b744e08b4b24ae2d320d4c6210c761d7c39581a50f720cf440681a8834b0b7450c419181c2015c2628089032213cc87b894e8323038402b84c5011218844a781911e95038602b84cd1f8e022602b808901c2132c16e8b4281c3015c2628089097213ec07081a509f643dc0dd82dd0fd106ee1b18bed1002040c306859703ea49fa0d2d0f70349038627d8057098a1884044863b0ebe1cac31b82bb02b206ec5b881ef00cf188416e80e116920a0403341ef9e9a1ee2070c6210c761d7c38882dd16922c9c3f187e70aa6019c6c690f50be20a14141833d00760d04400848f08d22d1434c83c5076243b4070900083771334310863b0ebe1cac25c81a508ce0ee419e82dd101a2d6a0d2c2dd2471022602b84cb03762afc0dd8057099a131431b82bb0c4213ec04481fd047a18ec3b285cd21ee06944f9408983760bbc310808903dd0bbe13f8af8847b2dc430c85d111260c148dd800283df06ec02b84cd118906ee02b84cd0996188432581ef03762c4460d863b0eca17348348c1d0c2e166c2e88c1f24ae308a0ddc1ef0c96015c26684c50c6e0aec310861909f606ec31d87650b9a07f42e881a5a1ee166c0d29257185907f687b8c28837718840dd8621162e41a461f41ef80ae132c4f88057099a131431084fb13ee26ec4f9827f21ee02220ddc08904fe2c6458981918f763632044cc4f00cf18ec3af85531b1a1d5419e806680af015c1b681910112015c3e189568323015c972408980ae2dcc16e805701122c7207dc2e316e5022602b808918922dcc31091d7265630848c98c368113015c5b9805710a621444fe86210c721d7438286bf0ebe1bec35b872b04fe3c4c0f582d7214e17b42aa855722f20cf48a480ed01f603bc610848d1e121b242338c25185e0a7414d84a504d2064417940578112015c7138a6f15c502260dd808900ae3e720ddc08900ae2484571408980ae02240d1c2dd15ed022602b8ae3034602245c585bb0c7e1d7c0dd8b8501fa4a6c64d81e10b361dc20ddcae305ae3c3c5bd41a380ae02242d08b8a81132744571855303d61eca02bc0570376022202bc0890346015c31086390eca173446b92570b3625520f2c55f23dd069627984dd21ee30c2044c08912b2068e0d181a50377015c31086390eca17343fd925705ba45420d2c1bb03472c8c04480570346188431c87650b9a069450092570b36314a0f1c6171add06963108c391845068e310863900ae068c0d281e305ba1d942e6925722a1078e0d181bb811208f20d2c7fb0347022402b81a50c4218e43b285cd1402495c0f2805709f618dc15f81a305c606ec87b8b09153106ee0448057034a188431c87650b9a280492b81bb1e1e015a0d2cb1f05c62a8c2dd86e317c5068e0d180570c4218e43b285cd034a495c0f181e58b362c6a0f1cda50c4218e43b285cd034a495c78781bb8b3639c20d2c9bb1b4a0b5c78789dc8347022458f8be300ae02241718f0f1545015e4ae81a324ba188431c875f03461cfc16e805715e637543108b4301e22cca02bc0570c4218e43af873f1baa2bca02bc6210c7218dc15f805703461d7c395880d067a1ee45848f388347015c04486210c721d942e681a5189627e492b8c47034618dc15f862f161230aa0d2c0570c4218e43af872b101a0cf43be81e10aa613dc39f8637057e0dd405b81a503d62c3c8f48b1124662c2458941a58c4218e43af872b101a0cf42a989bb08c21dd4033c4551001015e31b82bf0112015c0f181bf0c4218e43af872b037604240f28067034a25ac7b340678212188431c87690cce1d94335875f0e7e1cac31b880d110e0b7448890551ece169c1d1839112e215fc754904f00ce177c18985c705de016a0f2c109037e3d2c0f785531f9234740d38b1101f23d9a0ddc057037618dc15f81bf05ba2444438845c83c706fc91190550b4e0e8c1ce8399072215fc7549053209a19e482741bb837e18dc31086390ebe1cac15f8f4b11ae154c7e481ef034e415426981e5129d067e63184271951015e0cf80570c6e022431082bf05ba36940dd81e31ae22dac31c875f0e7e375480d879083c7188431c875f0e7e4c3497480f11baa2cba0ddc2df05aa0b7431086390ece197c3b2866b0b9a1d7c39f872b08e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16be27d927f079a20722d6c2e301ea0b5c54a447f88fe16843b989290b76185c2d6893d01ba166c310863b0eca19ac3af873f0e8a177446b8259112a08bc63285af194511fe265847e8b5b11fc49485bb0ee6168430b85ad24fe181c06e8cae8b5b168423f84b90ee6015c657854f872a44ea23fc92908fe49fc2af854f0c4218e43b285cd0ebe1cfc2dd85a10d3644f42d6469b8c4218e43af88c504fe24a423f927f0a9e1d542af86170b761dcc49e893101ba116434d897318f2225463b49738c4225be31c876512d319ac97d469b99da2254675447f92621dcc49485bb0c2e2314310893d01ba168423f859b0e8a35da23fc33d0c721d7c37d91e118fa0cf431c875f0df6478423f82910b36173c1ca8399210241ec213869a926324a446285a10c4218e43af827f12620cf493f854f0eaa33e422c8cc69263188431c875f0df624c249ec60724fe24ce1cd8236926333e48f08cc6925335243b980f512331dcc02b88cb8c6e1ed2462c5a116e6166c5bb889516dd213607a8d488fcf295c16c8afa8f3b2c0452f47738b4221343f3879d109a1dcc89c8b3e8ee721345bb884d05ca267448c827f130a11643b9914e909b231446582e515ca2dcc1728aeb0762166c4268af0919724c449189290762166c426892e918b2314172879d126618844654933918a0b9447388c50c420b944999193130524ce46286210c760b943b285cd24ae456a465c63b0eca17344b7859b119523165b989cf113f22548a847e792662bd23cec59b0b421e743f3889f118a133449548c595da2bd45728af116e62314575489f913e0d8c3f384b90bee166c2d0879d0c2e18dc49e896924fe18343008401057a0b9440184b3072610f24b4c8fd11fe2254658493d8b3616845b984cd1279227e3f3879d099a259a3f3c3630b36185c31b87e724fe18343038601080225cc44f493d96be22545ae489f8b42166c3ce863f12ce1d9433588eb0fce16ec12c822f150e24f46bd889e927b0b9447148eb937a272c5b98f69138d1f9e3ce83630b4223ac4d289770caa166c02b863712d21f9c1dc84550eea32c42ac88fc8fcf1f9c49e48eb91d6480c52849778b36185c1b183ff0c1a181c30084010c6e26944b9c93d057a42c249ec3a3127925a65b988ff112a34a24b3c8dd138524ae172892a927b0af421e48dd85ca2372453c2bd063d1e7627988a706c62fb487b88010c1a1844235927f020a00443ce88e905ca0b5c49e48a78c6e0af426e90b08e6b16ec30b888f25ba06c40dc831524fe1cd4453495796e635ec91f8b3b22822d4a4a1c2d705ca36cc6bd894292ab132c486ca971219215617382e516e62154531495185ca29aa4a7c6330965253612c9109015209122d6c7450b5a2e9465d91b7143d1a6e34d8cec926f132c49b493fa4260e747da49379cda33146bd8cc68f9b369c3e6453b8a76132c2f380f09243132c4ba432d865a1c6a2c5c42507e910be2c5842e922309841d083ec8043007c01085688fd31fa455e490984c2096a04ec09d1cc21532021c043221a3d4247bc38d096120be4178ed28f2f1e5c3be471ba21e1c6a25dcc0517e612ec5fd465b8c4e196a46bccad084e319a1f0c5c307c123162ac88c487c30ec41f048cb91b225b492b8924918b170c1d8842707c1081e1d8820690a321444b3845f12d10ebe2668bf6840f0ebc1039256912b3d7c9009256912727ac4f289e913ce3da44ef4803899a200a438c20b0a991f8e3f18c8290a7340465b485188b2115c4bb48498df21afc14e465b8cb636da401c4c512f11fee3fd8bb30c462f323fdc6250c4e337a3f4c4cd098a2ada3f3c22504ea1f623f1c4bb18e51f66254831c8faf13f498047c396fe0f7c0be47bb9e163d647794449889212c2364d10901a602ac364411d823a3d94753811f1f751e7e1cd83b887d7187c30e8cd6832306441f5479d87ca08fc955479186ba212211fc0b9047e490a3b8c34522324a7a185c2cd24860c2a3aed2611a1d15be2a885851a7615ba176cc07188a0bb45e24759815202ac2eb4745998e407c66246418c823422396c69b1a191c5674090c28e0b14842a546dd8ae6350c1a28c8c8d9301ac1d2469fa3c633c2343ca330749199e28b86668cf34b043eb46678c0a4362320ccf50a063382302cd1119f6140c67445d38c0a184425bc4b1072212da2e8d2410c750cce19984b28b57445c25945a9926e36047d24565a026047c7d8455b9ab60c72299d08b1f6641aa260d0a1215a42ca254c0a9017206f2252c5d30ef9118e7678eef0b523ba2230c4110a8d1176687929719f1114e06c845288534b047b5437797520aba1bac68725450db627984e308ce18ac914834f871612ca190c55123690c4e337845b10710bce43a836913d90bbe2628cda85c31cac39f880d1dea2aaa15dc3210aca1bda146c61d19550a163968fde85030f2c1e88f3c84cf17b423e425d898e14c208ac115100508f625e80f0819b45048f080ed019901ee03d807704b907f600983c683df154c6c68f450ef9072616b8bd68377221c555875904ce07220d4cc610982317a0d2ce53166a130459b4191882a0e92044c42923d5019e146823b05a6490c955405780ce015c26581a501123084170896e811306940448057099a019c0c881a90f720cf4279862f21ee3e1444a82e1132506a63e1898c8323) (ReplayFast.packedGroup 6 0x2ccc48e809b16e6446c5b5891d0a762d0c1ad84dd12310d6e31b8dab15ee0af46c6833d0f722c245a842ab91d60be48e0418d9d62147a04ec18d013a0b8c6a482e501ea240a04ec18d013a0aac17182d713ea2a52155c88b031b29ac0c68d4905ce03d448e418d86b60aac6cf81b708fe1cac3a584dd031a44ec5bb84230bc111fe4e7930706cf1df45b942ab86ce49341b3926f05c62ad41a282ab0ae511de172896486cf273c5a18a6b16660d1470582ab8e621964265828f868a11dc078409da506026c04e828f24da4c1c1b382e31b560aaa205c88f16190d9e5658a7f155a29ac31082e50c763524481875f0ece1e942f790a70cbe2b74076833d1eda12e42698a650f810d560f58a668613288c51e811114250a3e04e809b24da0a3c9409271022249ca147cacb155a044455a409d813a4a0a08ac345022902761aa863706b60af43da930709e60c2426e809d1e4e0b8c147435b813649b21aac8cb013649b4184835525020d14173896486ab026c9368309260e15cc29e87650c760b8c6d5430992a2240a181c38309ae4afa180c1eb05930d142b942ab96ae2dca147c91d01022cca146c2bd0631078e4ca82e516d5077e11282750631028e00882228137166c2c1828d0136078c0ef8363014616ba0efc1e3051a11fc30b86370a9e078c146847f06ce0d540ef8dcb08b60a3c25c809b0c6e0aac45841df83c60a3423f86170c6e153c0f1847f0dca160c14784b90136077c01185dd060622c4319846f238d0a3e0f1847f0c6e0a3430b854f0cde078e04d828d1b49026e2c184f7051a11fc31b81e306c613745f6880102060b04301860d0c220abc93f840b051e4a3c978830901361f0a147c4f7002a3e4492182d30602059c43841e38b0613dc146847f0c6e0b2425c828f1bde078c3f586170fce49fc160835a8fcf0d541b3845b055718cc2dd838b1bca0b041558a8b15ad078e2c181e3051f0a3454082c90972160c146847f0c6e00543f5863309ee0b047c883030602082c2a685450a260a3a164c28d08fe185c31b82c90fce153e93f86010a9d1f9e164866f851a18dc2dd82470ad60e641cd8395058241bc76d90d503e6379484642c98fce160c27b828d0c2e356490e41df8b760a1c1b382c90cde37940ef446188c215323f3c28d15011f6616a8b0e8b070a344ae454f858221521adc63310a90a362cd828d06b60d8c2a785bb00f616ba2a7c35b051a11fc3ec82fd05fe2134272c4fb036e08c426e8870879b18341e68f0886b70a34494847f06b6168417b85bb04be09644728261045e369c1cc854f126e18fc29987650cd61f9a1adc28d125216ec12c8dc304be023c2c18637238216846d3822f04c211fc47081b509ca22f431c853306b5238631988e124fe0d5422d82b291c318cc47045838476160c2ee856124fd24a63ec847f05ee3522475c23104160f723ecc28d238221321adc75f13921cfc928923d15850a362cd828d06c611fc1ad82f711ca224a146c28d0fb123962dd893104b12156306860725d51f6623f835b0b420bdc31f875f0e7e224c2dd825f04b2033c11782711cce158c42a8533128e23b491e92508e4b1804159435b8e4a166c23f835b11ca23121adc72506c60d6c30b88930b76096493f860d0c0e18043ec90dc91cb0d8c2cd8287237e1f3415986030c020ffc32a831d22220ed2392c59b0e4a0a362d0835b12aa0a3431d875f0e7e16ec6578cab04b208bc91e91068e4b166c39248c59a9e369c1544725863211fc1ad85a1118a16ec12c8da70c6e1c94272863310aa238630782b2918b18fc3af873f1126353c47f88fd045e48f46fb472586b6168431f87650cd61d7c39f87250b76097c12c80cf045e369c299896711d60b9447288e3247a2382392c35b08fe224c14391bf0f9a2694299929506390d6e23f872509720d6c17e82ff118a0d8c2798bed1002166c301861108d624a21adc35b118b166c39285a1118a16ec12c822f126d23164aa872588fe1c941b184f309ba2fb4400859b0c06184423588c505fa0bfc494c105002200345d48871062a0aba462c72506b70d8c400860d24fe180c2cd835b08fd21561cc927e8fbb440c5b7473593360b6c606472588fe185c3ee88550b761cd412c8df50e4a09c42b193288e4b0c74001872490ab16843ee84d708fe23140da88ff121a23f4449863f1a9e1d7c3b2822f1af61bec39f866b247e3774830897d10aa31c23eec5a108fe24a42dd873504b2097c2cd822f1cce033c29987dc926349fc2b182708fbb18fc3af86fb0fba250c4ab49298b42166c23f88931a9e08bc08488ff11fa35ec91f8f9686b7224c8df92a1063a06c40a8431386de0d6c189491989e60bdc8df831d03620e3472287f517cd1cd62dd825f05ee0c6439a831c91d313ec007810300c9235e8ed8b72918b209c449cd5511d10876144821c903b37d4001469b8eca19ac07a869b15211e0617b82708ee70e643c0447f8ee611fc40e89291e1e2bdc16b8b82903b11fc48c8ac908fe246431f875f0df62f145d58af7068e2ee22eec36706aa160a23fc81d08fe17742dd859b04b208bc5258d7b148d20a651d8427141d207623f85a114991f9e41488928d371a6c16b82e3151232c45478f6915051a6e5b9879d0fce3da469445dd88fe4a0a2d6c39522c511fe48c877308fe23142d6893d2655)) (q (ReplayFast.packedGroup 6 0x23167588520916317f416948998b723fb242ec61710b9222e26e9284910310fc73d40b38166443a438d0bf0eb33fac7fc84991fe5175e71e8759204e175a1f7c12d07de16d60938f428257362476c88690b6a04ac74448699db239dc73c482f905e3fcc7fa8eff08563fc2417c12510d111ee417849d1f9611ec748486b874a151420d925290d3412478b90450856411a1f2c26f04ad08fe11f815107c921762dc90ee90b318b41d9484d851644d23cfc3a30f3d1a5634a831e90431f9c3ed8800903308ec10e480789c245320adc15b203a056c6dc8f5c8ffb369c5d482cc8ac3185c30686070ac218cc22d8e128fcf16ec2b181f507fd1f6e3068dcd04111b9e64c86e68f9737c444e47c388a60e923dad10f0a491ece70d80be81d70a2c075478181ea153a3aac88107991d4e45a8d2e8c6313f42dc8e5486ab0bdc46286310fb507b60f68355136507b60f481ed13950ab6157874f05591d46308828905161fd4201848d02090ad614382f705691a3664c868c8e9b096c12f81cf0f011c3e269848d09b3040c1b28f0886d7017426c836b02060f0a337c91b16160b944a446498c9229a416c8b0a8c930b8c3a645eb98b20b745ba45e996c2359c5a045c7992e0d14664452583b609620a6c819029911be292907c8353269c0d442bb850e0aea109c56b042503ae23780ea8b8b11b4014408f811e23a22abc0b901761762246c86b0b2d10c636292ff25090f6e044805686c3025427e8d4d086205f2077c4cb2495022e221808a81c3385c8ae408981c20d841ae808906c20384077820d060e0a3c1ed443181c610c21b0c08901c203bc27e8def0ad60eac9908ec50aaa073c01483610fad11de2aa8750851f0e641ce820c81df1234077411181ae022a077c84d0111038604381e1011203bc25c84770222232c14785e70c761d7c2f780e1214d0a3e87a8621051e2f12088c0ef091a3c0c04381e10cde154c08844778c92021a077c08703c2123431f875f0e561df42e280ef192211dc0444555804e419a077c08703c2123431f875f0b8a17bc39585c70f6615cc2aa8557007203bc07e885d10b21b4a2e3c08703c218fc3af872b0efa04422e2c08703c217aa246c6370f6a02221a1c6cb1fcd0a0e0fd808684bb131c5df416586ba1d4a0b0c43f09ea0d7449c84dd100246942a6852b22ce0fb2044c5e9011203ce27c86190a9e4b0c4a54089a20e1f0c2f491070e1e153c2de855316c62d0c48e8dab15ee201c40590f50c76363401d875f0eca1d9c1a186fb0e221b7c32f8b770be617142e38b5908b24be43aa816101e605941418d93091a097428380888f870b9449a85530c4215ac56390f48e1f17a44a584f50c9618dc2a785bd0cae0424913870e8f3b0b9449a4753a1e220023a3c4f90b7a45ba387c2bd1b051b7e2de85f30b8211048c8468b8632167418f87f3032a12a488988210bb24642337d0f50f661884564466d899a14c22f4c5e905ca1774324c1e11b562a722f5d0f316e517a62ee81e1126a188487a8553133d17864a6825e8bbb021c4ae447d868a11f22d7c27f22e5159e4c482e516b5153e4458d9e8a77033c3a383a48a3f296c173890e89cb13946d143d989ba13cc18a819d0a9a1dcc21c92330a410cee544879c843b159c10e405d88d20172184c46711990aae080833a850b2a4447f401b808a006a0bdc17d0302038c703409d85ca0b5c46a4087813a026c0bd83d90612147c23b8a1310d2321464881eb0aa63c148ff80870f660aac63a8c8f0c4212e41428b9e88ef11dc36f82ab83d60b5c46b82ab180d11de3d2853b147a11dc526453b8f4a13ec0f5853b0aa61df43d990f50e621ccc25c85eb0c3e1924332829301da3db45f0833d25c6339c3458cd48a771e9468684771a41147e3e58c891a061e9468c8477884e13346b8430982f6027423b853b061207ac28f8c8518d6324426390f28a3f07ac08885530efa1ecc87a87290c4214e45648d4f045e16c42668898822334340888cc488ef05ec04e809b1a0632e4263863f0ebe1bec04d834719e10f660bd809d0b06026c86b81eb05ca263c4cf82ab8aa60a3e26687b282f7027423b851f0dbe11dc0bd809d0a3e153c0f582d711ae154c3fe87b301da0eb42628bfc82f70274147817b0dbd0a3e23b854f02f6284c5118a4b1a821cc432c8fab051e28bc25c92130a2a0aaa0bdc4770a9e02740f5817b18d603f43fe417b836e13dc1ec8cc50aa61df43fe90f50e5203b42f4870f02f648b465343d9868a045484785730ebe12e4399863b227619942f5842305260f64076807f0e7111de2a7809d08ee160c0f582e5133e154c3fe90f501da187c1d6897e88ef153c23b809c8b070b94473447788ee0b9405289748a9f027404d87cb013a147c04d90d68a773cec16b8c0702222fd228fc637238233348d541158e56045228dc1eb214d139616b82e512810d6e3a98dc4813b027404d8b6b1666147c1ad8b6302222d0c266863f0ebe1d9c395865f09ca2ddc3e08b73101a0cf44a2923a89cb4aa411992d486b7147c04d8b6b166613dc0db8b7306b602945a1853b0c3e2d4428d84e505fa470229dcd8d0c760cf43af87b90e222d445c785011dad0d6e6d5835b1b1a0d145a1451f81362dac599809d123a147c5b184cd034e18fc3b287670cbe47742988b7708462dcc2db866c8a3f) (ReplayFast.packedGroup 6 0x25846a089968fcb1a1498c89ae8da30d14927847c8d0b4c645b7452da6321f945b7852d0fca4c6407e8cbe8a5b16943f2931916de03b41d986030fca4c649628dbd0c821b4487c87eb0d0a03dc4c5896113022664213845f0a591fae3f283b301da180c98c8dbd16961fac64e90f910070b944be47eb9b7a4c643f280fd16951f96342914d2632077c843820f104a1fac34283b301da180c40190f90fca288a401c685263245344b388e68fd703f434287e9939e1f9610786a7a63245344b24685a29a2bdc3ce83b301da453457b860321f203f45d545f79d323bb42508ee28a3f147c17188f2875f079c55c42ef8fd61a1417786a7247212e446983630c6e0b8c17282d70fd2200c1d781f503ee13ec2468ecd07710bbe3f582ef0fca12e427985f719951f9625c88d3128213145a88363021e184417182d705ba2a644628a8485df0bbc342c7e507b613145a882e505ae0b744bf8bfd13ea1314619465b8a06261a274c685129a13a432d41fd8ff607f488547198e323e5476a47198e32395a4dacdfd024e005a1f7c3ef1f2926ce2648c64881b10347dc49a9825e049474a49a7a0b23aac0938fbe92573acc81f8fc487973c6c79083cb1e3d24462d18bbb122224aa4c2c5a3130a2eea495c92b0f4b26943d28cb3134e167c5de49a7972a0d142b987330cca154407e8771852617c43b849a58c2a4b4c4c1498596c61e963d28984922307ac4eb47a594ee2d8c0448bc313ae167c0f58bbd125618645df877d0e5214e416b8c070f4a11145e08b950b8625e45db490b905a242a296c4c30a590ae615c83c291a7450c04d40e981d203e407e88d290ab1864969401d801e00723b1c61f0ec50f9674283e490430d8c410436b89f60daa2fcc6010bf11fee1cd89108b1737e43fd44bd87e6162a236c4bd20110cce236833286131ee418445f98bf221524ced21323560f648e048c5a42644ec20888c4932b132494f834524f9264e22c8ded2129263676281509313260c5b1498585ba2e224c1c2d7180d25e62ac8de692ef154c25f9122819b1bec38880cc8e1f119c387497383d615cc3fc829292e33e7c3238fae91b313e446c4967841e25960ef908692af49642ef437785820dda4aad32516e9254648080f50c9125368708db692932e0404d494389ea4b0a4a0c36309e62fb426e804b057124e63018611055924de309845b080124b61728b3091ef4c2c70185e491b302e466548938c2e45f242ed20d14862b540f38b6a88430e2c210474383c21e5a379c4fb21ed1a6e8ee91451e3918c65cf842717a517a607c80f715cd0b4611c82f905a105b630f814f0ec6108c1d3912881c70114071816d0209150e1079086819b1164066447781ee03f44968f6d174110d65e98bcf0b862f42206cd0b1d490fc61f881fb058241921f8d20d1bfd0eae4e081e914b50dee7e68eb9024640b21b0c19311ed00b6768802c86bf187431d869b112502be10a88a6803b007401180ae8597098402b8d1f210e1e14508820f173909c61658270834b06942f4435987da02846ba43378c0a0f6c34f42b98212041407383b8849f468c1bd42419b8211da041c3d10105070e0db80950b7a13d44408361038505fe99092cf075503a646c80f7137d03864b891d1247e35ec8e540c590ba02e632785bb018a03842bd824f01720fd2070c60b0c0e17fc304835f0de503162dd825b0c0e3294046824081730e8411b407d8c2e009604a80250f62111475b8631116a02e412283aa804b025427e85bb0c2e01f40628027004a004c1ac82b9060e15042a183370c96390c03240c580fa02542dd8617018a10d42a0918717d5031604a85bb07e201f407080bd0c2e0eac062917a81c316ec3a1407d80fa38f449b84fd012a185c9698eb721f63cc41e380911ede00944a0806480fb025427e807d127207dc2bd8307041a103407481b3035a02fc1d5823901c205fc4a18025066e25024a1c9390af61f5a074c9390af60c1c0fa81f71a9a1ec407180e912830a3c721493d8c962f6c8af493989fa02542dd861723b2195a03ec07d126f0d7c18349319faa195a2b8c23904b5099e2b8865904cd24a60b5922a8ea71ccc13f92b68de7185c1ff864d0c25152e7628da906861d4c0ff4343868607ea29dcac507b63bea23dc47b0a65139e2a59195261e151427b8929127214ec084865509ce1bcc12f87cb0b4a0e4c13982a303620b0455946f38a8a465498784f71252168408485dd126d139e29d85a10212177432a85a5074a474406a80cf2216003c009825f0de60f0419c8f530b523e042738f7a8a77168408485dd015610742d2853b255224c2273c4e718f524e68ca85450a9613dc96e930f021224a42ee86550b42097c49bc5a51263474419c8f729253151427b8655261e46542a585a10aaa07ec2ce83e30f96073c0ff8041074a1074121491b80223f0248cc31d036602fa19cc3391369240e08182088673240c874833914d1240e52090e915a524064808dae91d308ec07a48e58c2e322a3e6c2870f9a48ba470c0ef26091f8e3f18c6891af1d6485b40d181a246e2216c3d1069b1a04287867f0dae468c19186af085a0d342bf85db2249084e0c0817d01c63c8a0d5c15f0356084c8fd8b1903ce2a7a46acaaf24162ce2466c04f0092097a465c2dd03d627f215dc64b0dca0aea34fc69f19b5))) (q (q (ReplayFast.packedGroup 6 0x395a2f4c5e9124a03f448245f1812e046c04c45b59ec23dfc0928f408b57086c18e45899cfa16d47c741219d8e0484746451195d203dc493449188422ba21f7cb4b01ce200a1adc8031695099e0f5834505261ae435d853d04cd039e2d2859f01cd0bae24884ae84030fbc29940e781ce0d6c2d1820105d634548a6852d03d614445d18b9901fa0d1429cc6d10be225ca288c52d197e03f413f81eb12e645e41a286b90a7a1cba282c973068a32044d987d288f32f2c6898cbd03d603f43a986dc85d718ac17583af87261fec5818fa9095d0bae30a844705d637da100c6150b3e168c5b28201030e2c1416c8a631d6e4b5c11b42018b3e14b459d85a316ca2db45968345040213245b184f7036e09dc3b98c9f1352269a100c3450a5a168c2cf820123d21c841d787e508ee47045b14477884e1db429843af87360e8489d81c5084e2d8a1adc0e70b3e3382115c1ed07562d220f6c1eb075d06ce935831c81cf16940d9810f229a039c32185a3038614b4171822b14fa2ac4568820f01fa15440f6917906b61ad2115c1b30b46039c8a681c30a5a0b8c30a822b14f211dc35c85cd24ae2b3a23bd14d0a5a168c1718aaf01fa29e442e917886b7189428891fd0b121154282422b8aa207ac78987e90e6629cc33280fd05ae1dc4536818714e1070e1718a750fd22ae20cfc25f06b6095a073c7eb0afe45340e1826107ca091c2d281b30c56168c296839b07420e4c96b913b0456039c0cf81eb0fd211e20cfc39b04c211dc5d0819f041e3e3484d81211fc511de29c820f172e2eec23b84c9084e25c229cc0fd09d73e347798f8b0cfa3e22073cf2301ce12ca115c247045632d45e38cff041e132484b909b1e5a19f484c41c38b4a06cc8a686150b461fac29681c31a3208ac175c2371d6d08ae115829983d62e9c312827f041e198a115c1eb0aa208ac5cd80fd1a861fe43b8422b841e07ac07e85ef0d5a08aa0e1c10f0fd614b42d186430b4a06cc0e187e9053214e42754299841e09fc31282eb053216ac36144eb991213ac67847a5a46a055a275ccb909d614049098d03068e1bfc2d5c5cd24ae345a275c45909d6345a29cc6151d6e43ec2d58002838745345e4857f229a154478987290a721e940e18bd117722e7c21a89788f4b07ac8a684798f4a154478987310cb22eac07e84c908f217c43e947eb8b461faa331c6631a851fae8a68bb50366336c3f4c20f04fe18942a881eb1e26198e39487330d7e198c332829d045a047c8bc45d584c21ac412f400f8046003c89985d4836716940d947e5821e0c542998ec50e13062409541b383662d42296c62b0a5906ce0d98b728d4f4a4c257456d84be010496f4277836e44ec1d0812a8367118c2bf85cf040245340d98685213d06ce0d984630afe173c100914d04ee44ec1d0856d0d0b083c57b456da08204bc765427796c6132413b452da4ca0dd61c58e9a84ef118c2ac8b7715ee2d0c1ba86db166506ce231857f0b9e08048a681ad036606dc13b90c088c7170c5bb427796c613242bf85cf08c61d14573820f1fd22b9c107857f0e8a173c090812704ee1aac7c944638c56119c8e342778afe173c3a28ae7041e3b2a100c62b229a185413b8227044649ac1128011003e008c01381d9015202f48e088f5221624dc5b18467078e042c5b987091aa6118c2d2812109921d14743410f8402043c8a68af6821f043c10087e889d3168c5b542018b4a0804087914d149a1a9c1078bd289833b140c4448b85ca236a210c2e5124d080608785a3229a4c641008967148615446de8a2f04fe160c8d58a3d09d228d2100c5a3229a2f24087855104020cf42b68dbd229a2ed4296848b08422f12245c72b0e961cc432c8d3f17560d7497d8b9e8403043c29683b30c0636f48a68201176a168c5e4855113b63c4c398865908422f1469f8bab077213ec3ce4421a3561e72100c10f263245344b38583229a4c641d9810f0b46259c30182010bfe36f471f8a430c2a10840c3843d9d6e211a210ca2f1426439c5114201821e4c648a68967147a46ac2c1410f8b46043c98c8a46821f4c648a68bcf021e1a142969319084207ac8bc86b90a7a1df46828685084207ac29691790d7214f43be820109864c646de8cdc840341bc762852d1f42012c10083b30c06390a210d3191a290dc62618cfc84030804342852d263245342d1833d05c62b3453d89b104fe25ca100c3b30bfe185410085a3084246041b88eb702111086087852d263236f421e4201a632043c29683b30bfe36f4100848b199508062d29319148e4c641b285cf04020ecc2ff8d7d1c720e6c8a681df021e1a142968dbd0916145c32084c105ae1082260d08720e208a476e4421884207fa245c48b087b145c3208fa28843073c1d986032632100c18f84c1222244846054201876617fc6be9319021e36f4210851721fa0802210c3b30bfe4b54889831e8403173c1ca8420821f0ecc2ff8603263245348d587e5258a043c279804d020a08040118ccb0f3e1a3c111843d148d080634283b30c061f9408792c5235601340828023040213cc98c914d193e088c21e88d08fcb168c8d586850a5a0ecc98c8dbd0fd61cc432c88c50fca0b94171897d11f6115c81c847d12c123168d58685263246c23f5d1ab0d0a4c648d891ab0d0a0ecc98c87e523560b9417188fb2072) (ReplayFast.packedGroup 6 0x1694526852d0b46167c04084c9143a286c5018551084e0162040c5a50b4629348a6852d0b3e02042138a0313a6282c0608a0c8103168c2cf808101fa02fc51f8a0d236a154c52240bfa29a02fc4e98a0b01831544503834708b247f437c40bf81fa0c8452140818b4a168c296859f143628742a88a4d1406016650f83e1142d00de00789ce80330e1421e400f8b3e003a00bc2e311e1003e00c914d01ce003c2d180170922083c01b8e850d1e0164331812080b300648a680e7001e168c00b8491041e00dc742868f0b1100de0f080630922083c77285ca8033003c1f74017801e039c1ad800f01ce453401b8421006e453407380190212168c00b800f00b200fc082846b0386097c32a879e80b300dc8a6800f0b46070c00b810f229a039c00c891b0446083c1888109001e168c30a86d904be0c5432a86431c46039408287f5222218441679130806f003c5a84019a29a043c073800f002e00dc2d18019062a02fc0608ae9121e2c9c5a4820f010203e459a80db075601647d6813b823e3f5a06dd14d07ca097c100865507360f0a040c90f1de6020452d83e501b60e6c1d0839309d503068a6810f01ce003c00b80370b46006418a80bf0b920b943f48926817f25f45a58baf18e2335c07b81eb1de63d047ba8081052e2aec1f28f708033039c00785a3003225f45a58cd701ee07ac2da4019801e039c05f890f002e4534574820f0b4604ac031805907ca058c12b8019063902fe8a680e7001e005c2d180bf0a2203dc3f4897a817f16d40f681eb07ca2eb41078f631f1e04947a140378b46039c01b868f03f616f405f812b008236d448440bf806e039c34782150e3102a6084803f086101665748b4b14b63b9c5a44037802e334c00780e70a3d005e073914d0b46005c11382231d0a089400880a90be1005e13080e7002e1a3c7628555008e07fc0e881d3006e03440954037821e003c0738615250a11c432192270316184a00bc26101ce005c01b9285008a10c201bc0e70212080200bc26101ce005c96e86d8802f098400780e704023264364400f81ce18ac007836d0db602fc74d8381002e4a9401b4017a29a043c315800f08ce039c05f8e9b071648a402c864f0caa1b6c64c83810782246c111838f0726168c3478615002e0c54299825f096e440406089b50276050452b81e9165505060f581e7155104ee8108e591d163af475f8eb502823aea02cc16f096d00de48d862b00ee01142d58448802f003c36d862b229a039c05f8e9b071632641c083c11236088c1c783930b461a3c1b6803700b2005c09d812f206640bc1e883ca827741ec140907280b3039c2d1800f229a0db436d862b017e3a6c1c9838b071e246c1118c9907020f0401b868f08ce40ac09d80591216248c4af87e912c104ee735812f1e5101660ae8ea1025e408a01bc46708e605a402c815b034e07f401b405996c607ac63f4037968e3aac7528e9f1d5e39a4756803700b2071c1db832502761b4a0fec229081a04bc3d44169802e08a40b4812f20763c541e7903c82d3425c140909a82b7242c0f5895e817f119c31586c2801f02fc0738109025602fc00780e702121b742d1862b229a09841cd83a107263bcc3a984b30c12056c0fd82b10619056e779824707ca13ac0ad8211041e247c16b8904817f003c07381090dba168c315914d0e6a05a4130839b07420e4c10a910d01aa12bc2598011032e088c05f851303fa2f642d4821b048e095c2758243041e3e0c57281eb172d086e084868505c613ac1078a7082d3039c08dc1090e31036e2038227044608941f2811b002222fa05fd15509520894203408da5be097a007c10f01ce042436e85a30c56185404680db02d20e2c1c7837f0702086c18a9235001e099c0a8923505a20b3c15180bf04fa19dc0dc83bf0b5231945968505190d099e0cb81930ba60b3a10dc10901b605a41c98109025505a68a6810f0542168c31586150ea60b440b4831505f6086c203826107360e8425982f90a5612ba0b4c62b02d108464b68991125e245413f826712c216f42b6811282b708443dd867d02b5036e8a6810f054204242d1862b03f6036c18a840704c20e6c1d083931de60d843a982b086c307ec186c7a70ff10be677983ed0b522584158c21105621eec215815a81b7043c2d181fb229a0a84084876c811b453408782a101ce042436e85a50c56118c046872f0c56036c0b4c4b30c22397416740db8c96168c315861507160e3c18e80db0c2212ac1b082ce81b715540f0910f0e3607fc13e8047052619dc35c83bf0a7a16a46a191ae811b039c2d186dd021e04243b8914d0542192c3158615062a0bec17c8dc30fd63b142aa821b07260e3c1c0816901b6011c8f686cb011a0ea455384fe8437192c25984af0c221f1c890830d1aa207fc1288041074a104429a821a8fd7101c130839b07420e4c4178f968ee3453408782a10b4618ac0fd8771062a101c130839b07420e4c3a98ef303f61fac3fccf7f1efa3ddc2158f788fd71e9c7f0820f13991dc608785a303f64534150876d8c561cbe39782cf080e0e4c3a9d2c9095d1cbe30884b30726101a342c1fb14d61a1442e8f708d0b083c9014463821e04248a682a116e6173c23186851f250a8611382a124d11b7607380ed0dba2fc491346dd81ce489c31583748d870d3c5f84663825a)) (q (ReplayFast.packedGroup 6 0x12a4889821f0b3e01ac23d40e7802602a2059c65b131d00061cd810f004a02cc321859f229a003c00080130c2a10041128199095204aa031c6150b26018a059c39b014f0204007838b08f5025e0128013001e453404b8043014e2d8c48881191fb212647e840a78a4e11ba04bc15f034e1e9a021d0bf1fae128483b4025801e125c28b80138026195404b85a3229a003c021826109e613dc084859f01020e4c12f8024812f010c0078497042a1ac405380ab089a1c12021c01309e613dc08d40138026168c04b80431d8a1c240098547021e0f6418e40438026167c8a681b3012e010c00780a388f6020204bc0130309010e009838f0a99004e2d18013036e453400784970b3e020464f8c9912361a3c111847b006e485a009c10f062a453400784970b3e185402184150006018c009803700d610e42a240138102004c2aa910d0401018e11280bd054d010e0dc81b7229a003c2cf80170102010c13091b90132028c23d404380c642e4021871880c7167c8a6809707ca06dc00780b300c62bdc08c92271e8d02ce8a6810f062a1e940d8800f0b3e005c2aa821507c603041d285a50d9a082c12885cf04f5018e8a683e50102003c23d8063016607ac4b58f4702323b22059c8c90bd248fc4b5820f1dc9025e0d881b7229a003c2cf808103f6025c012c1fb004a23242f4923f12d604641078ee5025a3f5a04bd14d001e125c2cf80812172010c2d68521040202f411240259fc204640898f46802f02040078497229a005c01280e709ea02cc0908277012e010c7aa85a30b3e402c21f850106b210540a087a71fc2213c6954141a44e232204bc121002e4534073812b0372020401280b3040209bc13b859f044629ac00880970495048601280e7024205840844121888e039e00784970a2e039a089c8f103d225aa073c0170153003c5b184c3092e48ec85f4025802e009407384fd09f2044c0908109001e2d8c2618497229a48ec2b280a88243039c2de814082270094965800e81cf003c00b802516c6130c24b81132476145c73140258b7a13d4073913e802f009427a80170226039e21f800f092e043c2a2854d2612148418a84170005005e8a6800f092e009404080b30b46039c2cf900b1fba10fc28081b902c2048400b84150dde004c1a8877a802f042400b88c8824307ac3d38fe1109e2352073c447004903061c28235093a0df2012c025024202ce2d181fa81533a0c74c81190bd1009600784970b3e0484073864f0c2a02a408786430166168c6a881ff008e056c01285bd02820784060815282b70e3c4564153801e125c28b83a5084604ac0d081530d3e19046a187310cb2197c78e8cb3098614c20a9d2271e9d050613085a30ad9048606080250152003c24b85170b4602040078497229a04840a081eb0d3e3e620a0c00f1efe04c625f84c31965048624b896b0bd2472c0f5862704fe154c3be82e50e52214424940e78b7a030401280a90102003c24b81130a2e02e4073812103160bc40f5896a824316f4130839b25f9039e2aa800104c20e6c786400180020e1424d82348183009430a84fd25a6168c060809500ca3b1499040c1810202a42d1800f004a185496980c101ce07ec07e8cb3098641aa073c1e703d64ad2060c1fb092e03047bf8f410936145c7c040378b3e1bba012c0a9021218540129321001e4b4c01b84c3067500de054810909fa168c30a92d3010200dc073811301810446084826123a6084a073c61520d6009608481890e92009476240a989f20204007914d0c2a168c2cf92850d8a03b4304811303f602a496980c120d62b848bc86b90d6a14f435f80e706e21df42618d0481cf09fc313820f02320a72060c1eb14c102fe13091d3232e42440be40a98b4613e4362860902264a14076859f015202fc007914d1236088c26181fb0a66020205fc5a303f6003c8a6815f130a45e435d86930a520464099800f0a52046472c81308103273c2c1800f010212fc511800f0102130c8a684fb0b46167c06080bf08063db422a833d04ee28dc4eb8b63147215442d740bf801e02042cf84c3017e267451c40bfa29a043c00781030102130c05f8315036e059c3d28b63091a009c1ab8982817f02fc8a6800f0102167c06085a3098605e40d9899d16c6039c22f8a3081cf28dc13f8551020604440739172822309fc22a815303c21e8c16b8953180d039e19e8e3e8183188c31389d8817f45344ed4081801e45347fb811913b500f6101831c806f19341c2803d07360444885400f801e006405f800f0032020401b89c10c2a061c06040db89520892040c00f0032020405fc5a3144d020600c800f140a27040408a15229a275451580bf04fe0d1407e85530c4a264c51240bf8b3e28a2040c00f003227048a689d504fe00dc2d28a4d0b3e168c5148a270c4a02045028a2b0aa2170c05f8e3f067a02d451240c185ae278a05fc4550d1228943a089788103003c00c803713821b1487d82e3135900de00780190916270200cc00f006e00642c14059a53e17b423e4019806e003c00c80590b4a4534296862b0c2a020427b81b7227609dc1d08d3301ba168c1a185bf2382067c3b5838f108902060408a09147603f451884592412168c51b40818a5a288a02cc019006e111c4d24019806e18ac00786150a4614b402c92d3075e2784264801880b3) (ReplayFast.packedGroup 6 0x30402480430c662b62033c06309a6119c03383b90fea0202033c06309a61b6c01e80430c66119c30c86550c9e20e405680670c5e0ccc2b4406389a600f4021863308ce186494380971cfe224432a864f06ca018c03d87230145030601e80430c66119c30c862f018220e40639287012e195405140c78c320304319804308ce18bc01e88390042388c38781db1cca01242d340c189a61b6c021863308ce1934303864f00f6208c1dc87f521fa020400186e905fe0bf43d991c6816318cc0758271056502b629285e0815313e4792403d808602a441c8467009218cc1b184d3100202c48e3830914b202b40cb831d007902c61b1894517fe1b6c0588043015220e42b18467112616ec02486331bca178457f922e8163010c0548467112618cc30c8e128153193c87b40a788ce0e2c4a7404988ce18cc02484d5069d02060408104814715a438d852480931354021922924ca2fc432788390b4610bc7114043808601241458289050e134c73f894501520412021c04905160a2402184f90b7a0fcc05887f100520414198830680870124021828b08ce02c43f88105014e1ec2024c04905120a2c3ef836305120a2c024804302f2041406092868093010c1448287016201340278049119a02a432a84d50302028a021c2870512010c05884d3015102c623385bd01264a74025825e8153119c3fa865509f623345f884050bc1010e054804309a213cc3a8404380860a2414580a90052182c6be82870c66155405886550e1e119c30c810509520ed496e92d081630a24143860b0c66119c30c8701100a12a486e40438152182c6be828b050e183c2dd932b06260ffc06884a9008502a605485bb0f2902a605482890162030632a81ff00f502c626980b1015a119c919851d07161e6a054c60b075a13cc665828b0c1618cc23386190482372a053c28b050e4a4c63640a38bba19ba04bc3531cfd018e1cc863300c5020e14580230c660ddc60040818c664bdc031c38b1089010e6ed825a807b157c0fb82c10ac100de1c088450b8a12ca012c1ad0639005e5be8ce8802710b4393400b8b3e002a007c1cd20b9002e0078013092e145c0058393001e020400b80130016453400081310b4a42fc2d183a1006e3fdc08c84a10c62437a005c5a30b4a000400980170102003c8a6800b006e00940988063007a2d9c57780431655018e5738b2500862cfa01ec02516de003c0128013000204c400b855122462cca012c00f010200f40318025001e004c000914d0102005c2d28037007a018c2a881eb00160a6478987310e66197c3328c6b001e004c0008131229a109c8ee8eeb175604a48bc4063a29a003c0408017002600042d28037001604c40318ba118c6010c65a40638b4a346416b8c09001e004c0008f1d0df61c848a6810f0102005c01b813105421f9423b8c88807b34548a6800f0102005c00980010b4a00dc23c800b026200f45d18c65008704642139010807b07ac22b80fd0fa61b4413f8b98806f2d8c6598457006e33f464081eb01fa1b4201bc623004a2eec78e827f0232083c42440258d2e1cc432c8f1c801716940098001002e0204007914d146608940058b63196604c478e86ff0a7a009467e83011901009634b91571775002e00b80130b4a00040058ec503120094229812a804b003c2618411001600047628189001e0e3c72b85f68017003c8a68017002616945198225071e028a000c5a50002009471f800f092e11a47b68103021e00dc886800b0102453400b80130c12167c2d1803d08f60e3c29991a90a2e02a49528455098626d44888c81111231fa01ec0630d0e089201bc59f001600040128e3f1eda040c0bc8597229a06cc725801311d2002c00080251c7e3db408181790b2e45340d98e4b0c121c0401e8253033e0c72012c001001e0e6c0128577071603043804025a29a043c01282050736190c19e800b001e125c00980810c2a167c1b2838b06a606cc1508223044a03040ab81d9017a24dc28c8199015200dc0f5869f05223d3a01bc8c9006e146c16b86ad180e08b4261813a806f125c34f8d03098641fa012c39b014e002e00084fb001600942bd83b8804b002c00086090af21c02005c1e1000213ec30a81fb0aaa002c71f86090d96005c00083c51c7e182496a8455002602040078497229a167c0128373006e0e3c021864124761a7c3118889086a15ba021c00108e642d479990bd02b2031c0418325217500962cf80011c7e115400784970026145c43880130102003c24b914d0c8248ec34f88891772140c488400b821e37042aa81fb1d8a000400784fb0c2a013c0ff81cf03a2074c321839b0716030400586cb1c5a0192000c001004a098402085a325be0e6c15c4025800200942bd868f0e3100fe0e881cf233a4482012c00f092e005c00980010dce167c2d1868f0b4a04ac889806b0f8500060008025002602048a6803f07860ef432a860d07fe010c100812b0952167c112404381ce004c007826107420e4c021825f026d010e46480f7016641f483c907f1e5610ac83a403f8002009400784971932039c08382610d5600fc8e980ab01ae0ae42cf85a300d6195412f8137012e010c8188499206d041e2d18113001e125c040802501ce1e1c08d81eb00261a7c08384c30acd046e48d914d0ab5044e48d8c99001e125c8a680130102)))) (q (q (q (ReplayFast.packedGroup 6 0x132c16d8974825303bc31f405b89962fd2028c05100b50496028848e8243403c110411b9d821432089c34503d614e2087c275062d02e62dd80b9103903fe18f8279054a16dc8c884410f9503ee26f800a81ef002c15b40eb931a46fa073c16502c103265ac80f719f603ac0288b5901ce2ee413f80f719f612e426d84e309c2333c6778ca71c9a189c08c845701fa393c72887030cb2142c28486910d821c1c3328495026604d414e8ddf094e0a4c06482690b02371a073cb5901ee039c67d40f796b244b407d8cf101ee03fc32e80fb19e2043c63e8ca70b76185c3258cf701ba33bc263863f0eca19ac2d08cf9084e4acc2cd8cf4821f03ec67888a30b3620840008cf519de333c95887650cd603dc63e85a119f23da467b40fba53221dc04480fb0ebe18fc31d905f25c6131c0108ca681f71cac3be8cf681ef01f407f40eb801621da073c2d718060ad443b409181360244179894881af22642d340d185ae12ea056cbb30a8628b2054c4f71bd208c489d846108a23342051cd851a4e049c6b94075812a1ce2039d27702fe4642038c92b024a04bc74e405181a20142036c01d0d4d014605180510c76202c051862110560b5c051861d1182014431f80711082192c143806d1176132c0f2888280e30bbc051406f85de18fa036c7b7118e07ac06b405190ae1d7c39f806d021e22dc3af8711014601c403a80ad00e602a4028808901ce225a028c07500de353c8df82f7228e07ec7628555063a01440c98d6b12520542039c75f0e221cfc051807301ee0222039c07100e6225c07588b3244a218c87685ed0d5103de05681e10e7e1cac443836701ee0b8c32591bf0f923b1448b92d5254d02b639f8711015a044c07540a98e2201c403a80a902360b5c07d411b8e2220c416b80a8815b028c03880750c9602b4443889b010e1d5c3638878815b192c051807100ea225c3ab88730d8e02b42ee410f8ebe1cfc2d0807500e6230c2d88559233503ee3ab8832815301c403a80fa80db215c036875f0236028c04488b30146022408782470ebe046c3c78b730c2e02a409080dd0f1904863af867b00ea01bc455876f0f1a01f4432411b8e7e01d403985b10bda1c44038807509e22282087c7cf05c6202a07dc7e10eae1fb2036c75f0e7e215c036888701f61d7c39f885700da221c388807100ea1f24087811b11361d5c43c89f500021eac455411b8ebe01b439f8113910e03da087c8570ebe01b439f88870ffd02d608486190e7902a605a80a880db1d7c45d88c70e22028c036807100ea01cc6bd88c110160b5c17188410f9e192c1438d4f0476060c3ed88830eae228206bc77d1a5a221a051c0a301ad041e31687cc81ef471441d40eb906e0b5c3fb40e78eae21ca06bc85701a30b7440540b580ea01bc039864b108603446af80b51ad9034642188b50c9602548c580d104e2091400180bd027d0346421807500e6363c6fd86a126063802063d2a50f05028e05188cf0183138c00540b597ca24f2054c1551085028e45788cf014602a405a82d7001601d427084db106221b415a894d102902d600584e10fc102a6405807500e21d5c38986fd068d028e00580a309b62212051c7ed01461fb4054886f0c960b943c480ad8f161c02054c00b0972185403a806f01fa3c7416b86ff0e0620cc2be8661056a0b9440d87890232393c969813307aa217a051c2d71065025e173809705c6247204bc24701ea091c6a44025804a2462006c00d25e501de17e87c480cf47cc99040438b7a02a2000c62f00ee0004021802100ce16dc79a8701057a1a2a033c00100ce0d8c2d3407ba3e2097a03bc04300ee3cd40008021057e019c26986db08e6148c24b805708524b042e784cf0e1a460c87e90d3064e0e2c866407780ce0d8c03b8dd30b6e0004010836506a6134c233807b012e43e4387810107ee0ea411d80490616038c2b840978002256c03dc02100ad01de000806706c60cf436d802100ee0b745b1807b00ae2da203dcb7700ae347c598842712aa1dda03bc02100ce0d8c000833d0db6015c62a8d1f0bd6305c6268c3b0b8602d2000c4d30042000454d406780ce39fc03b84d3128a1b6c0108c9900f6025c54d82bf0f7225140df84d31df218bc7428a9b057e1b6c165407b928a01dc269806700422a6c15f87b9037e3be406b86b080cf019c73f8077128a1a3a033c4d3092e00644a28e7f00ee10140f080ed2466008431784670f72010c36d861919320af40ef831f1c3e1a5400d91a901b21e142ba86130c3601ec33287690c76019c68f407b80f6028c17291791245028e5b184cd2161025e1df82ea80ef48cc32a89450db639fc01084d3092e097c06792a51df201dc00c82bd1df101ee496896280ef2a6c15f40679422150c5ce404980520ea48cf404389a6193c91985ff06e9008623386330086012401e80210db6134c033835300ee181c41183c500060b14319874f07120abc259841b033a1a3c1c3851d22760b0203bc0210c32010c01e80670c66119c3bf4067a46639fc4a2864f107218bc7114063804200f4021863308ce186441c832d1c46008401e80430c66119c30c83b50c9e155438d4021807a010c31984670c3218bc03180770042476430940638c5e019c4a2835308ce13640318101018201243198619005201ec6d3915905821934409814480f7) (ReplayFast.packedGroup 6 0x10446ce4013800e001432885e50b3a155c985400f800e0014328819b11ee004c0078669001e004c195800700560e9426b884a8027001c0078417000a44dc425400f80a2017c02a802f0026003a02ac00500be014401780130056178c0bf4051800a014430b91ed255e012c034839d00a901a600380050ca2179420f8dac80bf0144002859d000e19441ca85e5083e090a02ac1851c390146002859d000e0144770819b00aa17f401780130ca2096456040558bfa185c762925480a3001c0cd80050ca2179422590ff000d013e002844b000e10442fe86150c32063428c8d9d063a00c402792bd1c81013e30c86170c2a05bc0d283db01a100c630b86150a7500be017839d000a00bc2258007005617d42fd8146805f001432885e50b3a0bd46d3825900fd00ae69e838f072238740158475000a0e4430b8619005e07ec76280a3021a00c402592ae806302541df402f8056001432885e50b3a185c061813b04b22172015c38b072200c423a8d310c2e186401786f50cea00ac02a80a30982004a018c0050ca209942f2402f9a62383400285db1c32358c70a402b806600aa007c00f1c1900ae0938d9a800f001c1ce8007000a110422586170bea185430c85fb005612b470e816f02ae0e547108e0d1c220d1424c8ca080570e3c003401b8c320422003c0071b21003e00285db1c3234f425a8e14800f17d42fd84b7000a19442f285c10c2e001c0f081fb1d8a003c00d86150c2e33645a785fd0ca2338c16b84a50f2e2fec11788b12486096c0a880951151006e30b8cdb0b820f6c03686510eca17cc672400f800a19442f28617000e15540078e2109423842007c41d0d9d001e00380050ca2179430b800f0036004c2c88da70b2a096442e8dd90942374200dc6510bca170432986150c32167400d802b1442347c31185512246284452482e10e6e16142508e2080571864511859d036a18e43af86fb0ca217942e0801b0ca608f401585dd05c2383c471402b8056025c4db9321142500ae32885e50ca618542738549036e0e441608e348037185c30a86191482286c4e283eb0c7239443af400f800a167430a80070c2e18640078a27145a270450a81b505ca03c446d8a0505c64c844d6400f8ca2004c6d382591b92185c11540078ca612e42a285f50c2a18642fd84b111790016002801b02fa15fc003800f1a7a37cc6f08d3104c6462433886170c321c7402a8dc9005600bc762810b1afd003e0038005002605f400d8e191a7a37cc6f08e05006238341cc800e806315fc30a80311c221abc370916d057a0a540e540318722003e70e86170c3204b42608d7e800f006c30b8615000e07ec0e791ed048e1cec015804f0096386469e8d611c1a35fc698872707a20d34708812d07223872003cdc9000a37840e38d3d0062006c6988e190c2a004c526817d0afe186400782470e3a08640f986710ce6460c8c4849f042e391c0f8826b262a09fc2c78a211c22001c35780690c4e115c1949172802734f46e482291bc1003e0be857f0c2e1854002801b149a34f46e48de11a62086438e83390c4219c46bb91891c8d001630b86150b4e15fc00d86511c3234f42c9859101963844712800f0026358404282591c0a017c7048d9104da063c0288005023e3832042c01b1a7a164c7088e190196003c03fc15f1b91004e70c80cb001e372401886530c2e1854328807f04be0fc419c808707920fd41cc8e1d049a021433f84c5049d003e30b8615013e0b1c00781fb1c1a00ac6b082470025047e1958e14813f013c163401b873a006c20885f50bf610e420784ad0301006e70e8d3d023e06641c7839502f2006c04f86711b923784114818a813f460c8c48dc91c22378470683230452027a00dc11f003634f40b281d5231e06740978dbe833b0364152416584ea0e543288259018604bc32986170c2a19446dd819505460ce40b283f0833315fc0be401b873a047c00d8d351bae030e0938d8a803734f41c78e11072a05f470e8e0d0afe0c8c7048199045237842c88e25025e36ec0ce80c3003606120cec26d00a2063c6c84199806215fc0c58671230646241bc809f081237842c88e248317015409780c31b7604b400d8d7e813f071c04f418588ea35fa0c0c6151c3a3884177860482ff38947068e111b921a946f040c3818635820bec6170c2a169a0bcc1791a8e00ec69a411f82fa185c30c839d1d8a05fc0c4811f014505fe30b8619098235cc1ce812d1b4105f61ce8d4b0c2e186423a84c11a4d05e601980311b9d05be40f885282d309841094165897a021a0b1c3391af1057e30b885c82bb15fc4b3412982520b740e4415b89ee37ba0abc1a90fc502ce059897e82ab0b9491d41538192343468489791909050603685d0827f22747ad80998022026403d413d8f3a2bda09dc27320c6176209bc559152504d63ed81f5103104c6308827d0f7e0ed2094c7d915f501be3c08d4880db01bc31d861d00da0084489806d0252119c181412980da008493a84cd0c7d01b631f84cb168645a4094863f0c761874736859b0c76187431f8e6d01920e0c09884b9050610fc89d882712420424913805b027a07ec42e8d7900da3d4a098c63b0c3a18fc736813121e20c0a098c63f097204c448b805b05b62484909851510b623aa098c63f0c761874736859b010e06dc0d880eb00b6)) (q (ReplayFast.packedGroup 6 0x4a066cdc11b9502de26380cc800b0f6c036875f0e560d9c0f0873f16e604b42a9880d067a02dc2de891d025e13d416d8004825f01b45b9812d0ebe1cac406833d06ce078439f8553016e2d8c0218b4300da1d7c37d80c9244e4be2096d21d011201b43af872b025a48343be412da43a04b40448b7305ae23f452e8a8e825b4874044806d0ebe0b8c395847e824f040c78440d58e5a054a05cc0b90c9a08cc12f40b9846e193c3258215063a09840bd402b805601f427b8ccb0b42030406a859b013619e405c40d5805608c441084f7199606dc1198fe68057470449f80c1235600ac11883d901aa021c0968411024d03560db84f701a904b649f83dd018213dc0db91c123560f64778802b1a3623e42e38cc9239e348a093c44d00ee0af202ec5b70a6e017429f84e72321047e26d800a82232f246448621099a25ba086cb6b08e6043408f802102220ad48cc411f823e0ad45ee411f8042340c088cd1b19b63224177861f084e1a7c893410d8e8e32e2085cd191a42331c325810b26562562085c6e51042168c021810b007a353c8df822f0272032422e810d19264b04277410d80da1d7c388875c82171b94143864b026a060a079c5bd09ea00c2078c00b11dd039e00588de800b00142054073800a01ca072c00510c1038e002887c81bb00143da401d800a007206ac0050a95034600282ba8197001449840c3800a21aa05fc005109902ce0028186815b001422240a3800a1c2a050c0051d6d027e002832e812f00146b44095800a0392049c00501b9022e002927680ff00149154069800a4562033c005221d0176002854080ab00143094053a5de24ec07e89068087039c02a84e10016010c15b805509c2002c02180f310aa0c141ae86db1a72040c2d284f91e22022c2cf910b03220e3c77c87152052175c90782ed1e7e0894261805280ab1b6c064807f00aa0174034809300cd01a602a807f0cdd019e02a807f008601a4337405d80ba16f40b0405d911613e4440804509ba10c402acb71000a010c1ae84f900aa0f0c1da860900ba16e415e83a3073a3a5c197879080bf13b42d9852e80bb01fc27c835d00aa0ed4235804300ca025404b405580ba001436d851700aa007c021835d00fe13e42cd85b9079a2e042c5863501160af40e686b103a2051430984810322108c1c7805f0c0a347c333900721961274056405f8c761d9c32f89891e0e19b202ec6db00860cdc28b805500fe0af402f85bd03f641c402e833880bf010c1ae82bd200e009c08184f90116442c76e812320ae05c4786405586ba015427c805f07e60dac1ce879080bf01fc2de85b900cd0156021807f012a01542dc805e80ab1b6c0b8804300a9025e02e864880ab1c5c28b88a7057e015c02a4085800a4b4a03fc00500fe4b4c5b8807f808645c42dc85bd00fe0f6c3d7407fa2e216f4480406987b61392033c04300bf254402ec3db14c1010e02e8067008623ba02ec06700be168c160805c80bf010c02f8067087e110c1f88d39105a184403f816703820654034407f8086017c033844307e234e42708103221607ec42e878680d30b3c54040678086017c21f842306ba13e436d880700ce01fc1dc9285010a03d405f80c903f6145c03483390c0a3b0c83f81271fb101a64c4814f00d102160fd890110ba145c01782ef20fd01fe1ce805e80cf017c033839d2285019e002805f088610cc43a80770b72010c27c916117d6195a02ec59b00be0d7427c839d077224e48a14043800a017c0338043073e138416081451d6e13e42de807511bd010e1ae928500ba010c218405d80ba1f5a033c06709f20d742de83f300be10cc22191bf029a353c11c823b084a052434688171ce5019e03f85bd010a02540478066810b017c27c835d0b7a0fcc221843300ee1a345f58d7c80ff017c27c85bd06ba0fcc3f387db073a1b1202fc35d09f21b6c03f85bd0f22098402f819109c2021446c85a6812726240b69130810b0d7427c807f0b7a1e4404980a10b4202140ff80052322223c1fe8e64810b01fc2de879106ba024c1068023077618246be405f8b3601fc2de879101260d7427c80a107e60834346805f057213841309117078e02f420c809f0902038c04b8085237e0b0204fc3b520da1de204bc91b048a2012042c005028a47e42c686f680ff05840374069a3ce01a2019c03300763a8a03ac005111d01a604b8a5a80bf184422d8045114901563028e3680a30004177404f81fa010694d8c9a8063001432b402f82aa02ca015c00509ee06dc2de80751d6e02543d88f25116a445200dc15d19c1004e00286ec801f073c3a4823e800f250c002c0050c2e1944003804103f61cec0e78908800f00141d1800f08ea001c00286170c2a19446eb833904c2097a007c0050ca618640888651001e097c00386170c2a058a003c007000a004c06a86530c2e185432885d504c2499c16092fd0505004e30c801b0026489a00dc619000a194c0158013003636141d0854d01dd00ae1d1800480271864002865302d1003e1308004800f001c717800507260e8c1cd8e2b1c6238a421582611ac9001e1d08005802600ac00285f50ca217ec00385e5073a12ca003c007001e00142ce8ee0801f38242fa802f0bfa0acc2fe800f059e18541468030802717f40288013005e17d4159804e80a3001c00280130896) (ReplayFast.packedGroup 6 0x13e020808300ca00e401d85a102821d7c04d81e100ea0b5c603804f07d101d60a087650cd62d8c5bb8b73013a02dc596404180ea00e4058807d0136078403285a102821d7c35b808f010600ec0628b7301a245e412e804081a30194041808f007201d42d080b100fa026c0f0803b018a03f45b940c582821d942e6875f018a2ddc068804f898e013a068cd07107a0fe45e040c5818a342444a8bc4818b05043b2866b016e131c0a0875f009e2dba05bc8950c624aca058c0390b42020c01d910722561f74057c895027901d6041806501ea01d49208df711fa4c8c47f408f80ca023c07a890c811f01940a087650cd617346598083007200ec2d087451756023c03e80af254633041fc8cbc815f31941fc8c66811f00ec0418bab0e8a05043b285cd1f860fe48d9408380ca00e4002806d0eca19ac03a808f0b36020c3a2806f0bbe042a041c057011e353c1438ed105ee192c041807500ca00e46d380b10e4a02ba058c637045e0384084806d0ebe07840e7806f03ee02dc05888e4816f11b4177804116a102be31b80d70bb9023e4a5808380ca01d402b8039011e01bc041807d013607842cd806d0ebe26241f4804f014b01b43b2866b16ee2dcc043809da4b24a8a041c06d0ebe1cfc388864b01ea0a1c6a791bf1da201f42cd80c9047604e40a5809b03ee239404180d4811f0194077408b80ca01ba044c59b0071020e8f28d3719c9015e02b80758b4200e202bc065007201d40d7895d0b76015c37183e680af015c03687650cd6020c5b9859b12ad020e03e82dd0b36309c064805700da1d7c39f86fb068e035203acda500cb020c03284f5007216e403a8d4881070194062803880cb00e42d0803b00ca020c0448b7715ee227c5b940898072168402b802b00760b944d0899f126a22548ad40838072019406485a100da1d7c39f80830b36021c0448b7716e61d6c5b74089819201b43af873f0e220b5c16e808918b6348472d8c11154243b2044c2e5011200ac629875b18ad02264cf875b1335021e6488c95264e323a041c039013601940fb81f5010618cc01c895d12960a1c2cd87fd2461020e01c803d0c6e00ac0ad83e70c960a1c2cd808311c901962a7806500ff487452e8d4880cb153c27b8039013618dc02b80af0af208dc0184039807200140f14039813a00e40028d1916d601940158d03019201fc5e48f5f0ebe021c05b80431971021e00281111a0501fe002802b1a06032468c8d1700da1d7c16b8711181246fc08681391972491c05b8c8880cb00149364039800a019443d8065000a00e40158a6080cb00e427b807f011600141418dfe807305640028065048e021c16180890116023c02b830f00b203245e488b91a2e322465c8621098e116431e875f0df61c4497c91e11bc6491c06f8039067e141c0a186990d3a0494174855d0ee9023e0328087011e0276002925e811f16dc03a9185237d02260028d02810f00143e84065800a2d5202dc0430bb900ee941806500b61684526803b1446273c26385830c7e01f43b289691425019602d85a1149a00ec2918043000201944148a2b029e0322032c05b0b42293401d859b00860004177863f0eca19ac50984272566291a02dc005148500ee41288e7147a00ec408802b14ba211a01dc9cf05ca0b8c4db805711ce00ac51e400587b601b43af872b000a00ec2ee81e10efa44141b3403b87b601b43b3865f0ebe1c44395803b010e0324233846b08aa04b427d80d100b61df42b9833d06ce17bc16e80ed234a0274044825104aa353c032405b825a016c0f08dca80b7021c308803b03c204b406885b707b601b43af873f0e22032422a805b0ad618dc05291650aa643b43548139045e0b4c04785a7043a0822068c0870c121c0401d408985de022204ec0870076119c17784fb07b601b43b3865f0ebe1c4439580c908aa1df42b98367067a17bc16e80ed234a0294044cc331886140c02f408787b6021c036875f0e5600ec00280d10bba03ac0818101013a38fc19e880d022e022204ec087013a04540f5880e822b00ec0968021000a03442ee80eb02021224036875f0e22016c5b9880116c637ac06440eb813a00ec00280d10bba021c036875f0e563c2419e880d11962dca068c1e1013b01b43af872b0ae60cf401d877d010e0d9c2f787bd1b61021e036875f0e5600ec002808703c215cc19e809d1e120d9c07685ee813b01b43af872b000a021c0f0877d0ad623b48df8917032603aa044cb7323aa0b740688c5080b7016c08a808880b700143b0405981724b5201dc3db000a00ec02c805b0d66027202dc06d0ebe1cac94f85e700b5016601d806d0ebe1bec395811500b20d1494f82c90bce0a4441f4115800a021c002806d0ebe1cac0f0877d192102960028086813b00ec00280a51831016e036875f068a045441f403b80760014635403b81920fa414382c300da1d7c39f87110e5604b4123805b10fe33142a9880d07621aa401d8341045e06ec16984652459016e036875f0e561df46624005825a0274056800507b601b43af812d013a0b5c021873f0e562fd402d80fd253607bc607409d800a0f6c036875f026a17bc0f58043025e04b427a85bd00ea027209ac043244d04be913800507b601b43af85ef03d6237400283db00da1d7c2f781eb1dbe0f6c036875f0df64be40644013828a))) (q (q (ReplayFast.packedGroup 6 0x298400180c1004a02145b9824905b2167c582402981720282012c003003a04240608b630042002c25c80250052247407c83911f362d4407c81a71c1e1c0c6a28661094204ca014c0030c8e002a012c01d1685008608f8002803b01c400140198006189c08c827f001612e407e8e510d221b04099831b0535004e2d28002800b000c27d84f3001606fc00983b30c060064002839b1df1004e001801309f213ec06785a30caa15b400c4013800613ec00e8483002603c200ec003001613ec27981bf0255006600184fb01e1004e00185a30026005e2cf80028027000c00980050caa1e5432780170c5a03741a980bf0051005e07b8002800b0ee495c83bd1c7e004c002800901a6195404640098b46000a002c0031c7e004c00b85a303fe0014004401780064ae471f83bd0002167c00c9109019e02ac00b40198f260ee200bc3a5193201aa009c7f506ca0ef402580450f2500260738003805a004c004800305ae0142004c009011d00368fb8024800b008c01f40018002005c0068004802f003400086f301150016002808e801b135400c800d056e104a006c02b0b46008404e802b001a0da400b802f00420eb427984d1008e031c0808231036e355c189400d8056003432a90f6801b119c01086330056005c01a803907fe158c2af803b1cfe00d43dc8017005618cc082800d090e007422480370b420e4c28e80830b9e065c02e403ba1ee00aa01cc74903f20414033864f076900d63dc802101ea023a00bc02b08ce0dbc0938016805f008403a402b804200bc27d802b09aa0064477402f805648a426a80a6805700840478021000b001404540178042022a002c01700560012012c02f0a8d00261718024800b000c0028009097200e403780348073192c04980a90b7d00d601282df00d900be23085208057000c01740258006018a00bc0f50007000c01580248007000c0648041010a015c03d8039000a00d42a983b100b6017c8df803d005a09fc00b80010076024422c83d30dd61a0c37e86451cbd005e02c804f002e1bc2020c0c90272021402b8039000a00d41d8807b0082000401d88e107ad01060208059009e130c38f405b85ba00b201cc02501923c3c01c807d0b4200d42cd809b01060194319805a80cb026c01a863500f246fc09c813700ad00e603b857f00ca0bdc01c40658b4200d403e805b80ae016c0328207007901ee02d8427008101de2cd809a80e7030403b8073010d01de07681b70e7203041308e9700560af452e808e80e703b427991a50ee601cc07691a509ba0d9403b81b922162aca03bc4dd234a13cc2a683971d2d01ce0db80fb01da06c418a91a506ca0d4c77b838d06ae0222038c4e100150176038892b202a048c77740598082140c0274047809a020200cc497003100e63e688088007000c012c02d05ba017a001c0030069004e17280388007168400285b7004a11042f285c1000605d403d92068007168400280250b6e110436f86ff00e6010c06480030baa021c0848869228200ea001c025008e02ec2db8441086e000c18a8073222617540094003888201cc18e800301e606f2023c5b7004a11042f2859d048616842ce8025088201cc2db85e5167a399412d80470aaa161c0444025804a01648c883a1089e10ec3f985b706320c7c07f8145033a027c12d4059804a16dc98891910876113c15e87f30b6e01dc18e8059113a06f425481930132392202cc5a1000a154c02c80c9007601044ca8056804b16742db802500ba0c7c71d85d5057a1d3417b813f017200c40bb811c80bb009418a85b70b3a17042d080051c7617540a2803100ba1a2c04f87ef255201ee1178742804b167471d8319063a16dc2ce8025017a02ec83187ad006201740de8031013e05ac3f7807b19860912012c31d0fe616dc05280b9004a027c06582730fdd0296121889c800b001468d409d800a254200bc005002d026e0028d1e812300142e3408f800a1922045c00512010226002866e810f00148e84083800a4b0203cc005251101d6002859880df0014552406d800a2c82032c005149d018e0028ade80bf001462e405b800a349202bc005192d01460028c12809f00146744041800a344201ec00517a900ee0028cc8807300144d14035800a348a017c005006a46f468d402d800a2de2007c26f044649ac92440058072166c01c85a1019200b401c8041000a0244032806d0ebe003c4c484fb0ece197c388803b255a01bc0fa807d00a200bc3d084a308be1d8c28181a106e6017c1d38079020212343aa82aa80770324016803900820194036875f001e2624388813923ca010c017c989014a0b5c1718bfd007a0d7c546400f8072010400284fb00ca361c07a4005929600b403687670cbe1d7c39f804108e6015c0328039000a192c6a7800f00c616ec2d0810b05de016c8f6803b010e035401787c0807713e41b4868d1e19003e016804100ae00e41438d4f05ee0d5441a82b30c02003c4a4402d8082015c0328039007618dc1b1804301360784044808b0b42000403a863502821d7c35b802d05ca267c4cd80af134100b605c84fb026200b43f383cd0fb60152020c0890082020c4338083009e010401c807d0e69020e0278041010600e401d808f0b4201f44a380af11d9023e92085a1011e2b6c9918adc811f023c16c8c0e811f490499182d91821) (ReplayFast.packedGroup 5 0x8c01e8051001e015c1ce90af074605142fc81230d7a3a5c1a4837b012a002c3b5828f25ea39bc013ce7507a2017c03a4023801e015c038806900ca00f402885f90442008c013828911ea11c402a403b873200f2005c56b001500de0048076801f005c00d803d00a200a4007804b008e00ec020827f0c4e046472886c1053a083c01b400f83460b745b7854305aa003c586403d807a01e400d807b00a609d405e806f215242c411181d7004e369c02e82cd00d642ac036405380a6006c03dd087041e01bc57b82dd0075014e0378224807b014c01e407996de0b7401b4069855e0aa4143806880ef497401c400b801606aa03ac00b0251000e083800280e7002c19a4071801640a2037c859000501b6005920e80c3002c030406980160f7a033c00b07cd0056005801480cb002c71e40638016486202fcc3d000501766de800280b7138c00140598c86000a02bc62d0005014e314800280a31384001404f80163062025c00b1865011e0058c26808b002c60a404180162c8a01fc647000500f61d980028077002c5c940398016313a01bc00b18a500d60058c44805f002c5ef402d80d20482015c00b22d100a626d8002804b002c4ae402183ba095a00ec00b2439006e005881080330adc005c0030016191c001802100320ad40124019802e006400e8021247e03a403985e90036150a010c02b0006006400e810900523e6c00580c10042125c2508fa325220e8c35e402b803200740848f488037005c00c80db003500a600183910015008601082e50006047c00c897e804b007400c802105ae014a00dc10f04490066001801b00520ad418f81b7010a00740d08021001612e4015802500322e7c34d8baa804b000c00d802b00520ad418f811f0b3e06dc042864b004a0074010800b097232846708c7501fa109c1908f9f2006336c0b982e31996484200cc02b00520c7c00d81b7010a0094010801d003204643cc8c6a8057000c08f8029056a0c7c0db8021003a32cc66a80191789006e00e8013198e000c01482b5063e06dc04280130042168c526801b01fa00645cd8113178d006e0018013149a167c08f801b176100a601082d7003a2fd40018029063e06dc01082d7180e03f408f859f0b4600ac5f78c0921ce3032015cbe917f2044c4f14029805600a403f402b8006007401082d717ea2e0c00c811f17f90096001839d001500860128b33000613a400e8b4316e625dc00185a5000600740108b35004a2c9c01583450b462d22015c00301822d8c0108025164e2d34213800b000612e41cc839d038900960018025005203040098285004a00a45358003018200942d18029010a)) (q (ReplayFast.packedGroup 4 0xe001800916d5000e00e80030026005c5bb8b6f022e1cac3a593250bbd000e0008b43068a2ccc01280ad00cd0006007802d000a008c00b80010016019c001800d0a2e00a4013400f805a002c1c9811a8017005c01680050042019c325800100160ee41e1861108d2474c008800f018601940354011805a001400583b908d211ac30683c30042004c021800900ce192c06c8061002a004400f80490b7e1b8c05a4015805a001400583c301b201841dc861100ce005403982ce802b019c00a8902801700641cd87188007000c005402d807e002a010c05700450066005804306a624cc0048485009a001400b80590026038c016802101ca006415980310faa03342df40218016028c952801700320a7c01880550b7e00842b4402991ae21c43ac931e804f26ac02540238032002a007c00b007e0e92005c03d00b6005c01e8029001e015c01e80370ad60144011800b0aaa370476282ad0312184430580971d2d002e00785f9004600ec02b803d00a20e8c1ce8391028a42bc0058fbd209a3aa4827803306460fec44686bd1d2e056404a876b1e320f4436a867f0d02468c36b850f25c20d2c35184a11a89002e01e803700a2003c02b803b00460e7485783a3028a17e40208ffd1f9a002c35e8e97051e02543b592f5004e3c02020c0370076) (ReplayFast.packedGroup 2 0x2400182dd000600e4000800505ae005c01780b30fb9000601c8001008e001400180170036011407e8112800b001c00480050071001e16e8002800b0004001802b000603f4001801b000a132408982dd00c6019c01a8007009d00160f586970e621ccc32c866518dd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28785 : (runProg 6 (evenMask 217) (s28785,get4 s28785 0) p28785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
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
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h24 h28 h30 h63 h64 h75 h76 h84 h88 h90 h100 h109 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s28785 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4300 u90 90) u117 117),(R (R Z7251 u28 28) u75 75),(R u1 Z7 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1990 7),(R (R Z5562 u109 109) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z6484,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z267,(R (R Z4586 u63 63) u127 127),Z7563,Z267⟩,⟨(R u57 Z1248 57),Z5222,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2166,Z5733,Z2166,Z2166⟩,⟨Z3380,(R Z6738 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z473,Z4935,Z473,Z473⟩,⟨Z1590,(R Z5333 u90 90),Z1590,Z1590⟩,⟨Z2401,Z5841,Z2401,Z2401⟩,⟨Z3713,(R (R Z6907 u28 28) u75 75),Z3713,Z3713⟩⟩,⟨⟨(R Z704 u94 94),(R Z5031 u109 109),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1796 100),(R Z5427 u117 117),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2629,(R (R Z6128 u24 24) u88 88),Z2629,Z2629⟩,⟨Z4066,Z7092,Z4066,Z4066⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4350,(R (R Z7309 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R Z5155 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2024,(R Z5613 u117 117),Z2024,Z2024⟩,⟨(R u57 Z3022 57),(R (R Z6522 u24 24) u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4647 u63 63) u109 109) u127 127),(R (R (R Z7633 u24 24) u28 28) u88 88),(R u7 Z317 7)⟩,⟨Z1369,(R Z5243 u117 117),Z1369,Z1369⟩,⟨Z2207,(R (R Z5760 u63 63) u127 127),Z2207,Z2207⟩,⟨Z3489,Z6765,Z3489,Z3489⟩⟩,⟨⟨(R u12 Z550 12),Z4953,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1659,(R Z5350 u90 90),Z1659,Z1659⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R (R Z5870 u63 63) u117 117) u127 127),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3759,Z6941,Z3759,Z3759⟩⟩,⟨⟨Z758,(R (R Z5055 u63 63) u127 127),Z758,Z758⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5467,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z6218 u75 75),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,⟨(R Z4146 u84 84),(R Z7133 u28 28),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4419 u63 63) u127 127),Z7422,(R u65 Z64 65)⟩,⟨(R Z1073 u117 117),(R Z5181 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u100 Z2068 100),Z5633,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u116 Z3105 116),Z6586,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z334,(R (R Z4707 u63 63) u127 127),(R (R Z7729 u24 24) u88 88),Z334⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5287 u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2248,(R Z5783 u117 117),Z2248,Z2248⟩,⟨Z3574,Z6802,Z3574,Z3574⟩⟩,⟨⟨Z618,Z4973,Z618,Z618⟩,⟨Z1718,(R Z5380 u90 90),Z1718,Z1718⟩,⟨Z2495,(R Z5990 u28 28),Z2495,Z2495⟩,⟨Z3805,(R Z7039 u75 75),Z3805,Z3805⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5079 u84 84) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1920 u117 117),Z5491,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2825,Z6316,Z2825,Z2825⟩,⟨Z4211,(R Z7198 u75 75),Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4530,(R Z7491 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z5202 u90 90),Z1129,Z1129⟩,⟨(R u57 Z2097 57),Z5710,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3322,Z6688,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z398 1),(R Z4916 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5313 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u100 Z2282 100),(R (R Z5810 u63 63) u127 127),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3649,Z6858,Z3649,Z3649⟩⟩,⟨⟨(R u30 Z658 30),Z5007,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u100 Z1751 100),(R Z5401 u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2541 121),(R (R Z6058 u24 24) u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3860,Z7068,Z3860,Z3860⟩⟩,⟨⟨Z864,(R Z5105 u84 84),Z864,Z864⟩,⟨Z1955,(R Z5517 u117 117),Z1955,Z1955⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R Z6406 u24 24) u88 88),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩,⟨(R Z4275 u90 90),(R Z7220 u75 75),(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z7266 u75 75),(R u1 Z18 1)⟩,⟨Z921,(R Z5141 u84 84),Z921,Z921⟩,⟨(R u7 Z1996 7),(R (R Z5576 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),(R (R Z6498 u24 24) u88 88),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z287,Z4598,(R (R Z7581 u24 24) u88 88),Z287⟩,⟨(R u121 Z1276 121),Z5228,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,(R (R Z5742 u63 63) u127 127),Z2177,Z2177⟩,⟨Z3386,(R Z6749 u75 75),Z3386,Z3386⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4939 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1603 u127 127),(R Z5337 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2406,(R (R Z5846 u63 63) u127 127),Z2406,Z2406⟩,⟨Z3719,Z6919,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z716 7),Z5036,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1846 100),Z5436,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2637 u52 52),(R Z6176 u75 75),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨(R Z4091 u109 109),Z7099,(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4366 u63 63) u127 127),(R Z7358 u28 28),(R u65 Z34 65)⟩,⟨Z973,(R Z5160 u84 84),Z973,Z973⟩,⟨Z2050,Z5618,Z2050,Z2050⟩,⟨(R u121 Z3046 121),(R Z6538 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4654,(R (R (R Z7688 u24 24) u28 28) u88 88),(R u71 Z321 71)⟩,⟨(R Z1388 u75 75),Z5262,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2220,Z5768,Z2220,Z2220⟩,⟨Z3501,(R Z6783 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z557 12),(R Z4958 u109 109),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u1 Z1675 1),(R Z5366 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2463,Z5960,Z2463,Z2463⟩,⟨Z3775,Z6955,Z3775,Z3775⟩⟩,⟨⟨(R u12 Z776 12),(R Z5060 u84 84),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1873,Z5471,Z1873,Z1873⟩,⟨Z2735,Z6236,Z2735,Z2735⟩,⟨(R Z4162 u84 84),Z7155,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4439 u109 109),(R (R Z7439 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u30 Z1081 30),(R (R Z5188 u84 84) u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2072,(R Z5639 u117 117),Z2072,Z2072⟩,⟨(R Z3120 u128 128),Z6628,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7750 u28 28),(R u7 Z339 7)⟩,⟨Z1461,Z5296,Z1461,Z1461⟩,⟨(R u12 Z2255 12),(R (R Z5788 u63 63) u127 127),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3608,Z6815,Z3608,Z3608⟩⟩,⟨⟨Z628,Z4977,Z628,Z628⟩,⟨Z1732,(R Z5384 u90 90),Z1732,Z1732⟩,⟨(R Z2504 u128 128),Z6004,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3824,(R (R Z7043 u28 28) u75 75),Z3824,Z3824⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,(R (R Z5498 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2837,(R (R Z6358 u24 24) u88 88),Z2837,Z2837⟩,⟨(R Z4239 u117 117),(R Z7203 u75 75),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4552 u63 63) u127 127),(R (R Z7515 u24 24) u88 88),(R Z164 u36 36)⟩,⟨(R u7 Z1146 7),(R Z5206 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z5715,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3328,Z6716,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z431 65),(R Z4921 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1521 30),(R Z5318 u90 90),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2313,(R (R Z5816 u63 63) u127 127),Z2313,Z2313⟩,⟨Z3672,Z6870,Z3672,Z3672⟩⟩,⟨⟨Z680,(R Z5013 u109 109),Z680,Z680⟩,⟨Z1755,(R Z5406 u90 90),Z1755,Z1755⟩,⟨(R Z2556 u117 117),Z6076,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3864,Z7074,Z3864,Z3864⟩⟩,⟨⟨Z877,(R (R Z5111 u84 84) u117 117),Z877,Z877⟩,⟨Z1966,Z5533,Z1966,Z1966⟩,⟨(R u57 Z2940 57),Z6428,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4280 u90 90),(R Z7226 u75 75),(R Z4280 u90 90),(R Z4280 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4326,(R Z7283 u75 75),(R u65 Z22 65)⟩,⟨Z932,(R Z5146 u84 84),Z932,Z932⟩,⟨(R u71 Z2012 71),(R (R Z5585 u63 63) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),(R (R Z6506 u24 24) u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z291,Z4614,Z7598,Z291⟩,⟨(R u30 Z1305 30),Z5232,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2186,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2186,Z2186⟩,⟨Z3433,(R (R (R Z6753 u24 24) u75 75) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u12 Z496 12),(R Z4945 u90 90),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u30 Z1609 30),(R Z5342 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2427 u63 63),(R (R Z5852 u63 63) u127 127),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3735,Z6927,Z3735,Z3735⟩⟩,⟨⟨(R u7 Z725 7),Z5042,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5440,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 Z2646 116),(R (R (R Z6190 u24 24) u75 75) u88 88),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨(R Z4123 u84 84),Z7104,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4383,Z7404,(R u1 Z38 1)⟩,⟨Z1032,(R (R Z5165 u84 84) u109 109),Z1032,Z1032⟩,⟨(R Z2055 u36 36),Z5622,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z3059 121),(R Z6554 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4674,(R (R (R Z7693 u24 24) u28 28) u88 88),(R u71 Z326 71)⟩,⟨(R Z1392 u75 75),Z5274,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R Z2238 u75 75),Z5772,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3519,Z6789,Z3519,Z3519⟩⟩,⟨⟨(R (R u12 Z567 12) u28 28),(R Z4962 u117 117),(R (R u12 Z567 12) u28 28),(R (R u12 Z567 12) u28 28)⟩,⟨(R u65 Z1698 65),(R Z5371 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5970,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3782,(R (R Z6988 u24 24) u88 88),Z3782,Z3782⟩⟩,⟨⟨Z794,(R Z5068 u84 84),Z794,Z794⟩,⟨Z1879,Z5478,Z1879,Z1879⟩,⟨(R (R Z2744 u54 54) u61 61),Z6268,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4170 u84 84),Z7167,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨Z87,(R Z4453 u117 117),(R Z7447 u28 28),Z87⟩,⟨Z1109,(R Z5193 u90 90),Z1109,Z1109⟩,⟨Z2076,(R Z5643 u117 117),Z2076,Z2076⟩,⟨(R u126 Z3204 126),Z6652,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4904 u84 84),(R Z7755 u28 28),(R u71 Z362 71)⟩,⟨(R Z1497 u94 94),Z5300,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2269,Z5796,Z2269,Z2269⟩,⟨Z3620,(R (R (R Z6829 u24 24) u28 28) u88 88),Z3620,Z3620⟩⟩,⟨⟨(R Z647 u109 109),Z4984,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u100 Z1739 100),(R (R (R Z5389 u63 63) u90 90) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2509 57),Z6032,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3830,(R Z7052 u75 75),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z845 65),(R Z5089 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1937,Z1937⟩,⟨(R (R Z2873 u117 117) u127 127),Z6374,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4254 u90 90),(R Z7208 u75 75),(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4566,(R Z7528 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),Z5211,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2131 u109 109),Z5720,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3351,Z6723,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z444 12),Z4927,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1574,(R Z5322 u90 90),Z1574,Z1574⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z5827 u63 63) u109 109) u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3689,Z6888,Z3689,Z3689⟩⟩,⟨⟨Z689,Z5018,Z689,Z689⟩,⟨Z1763,(R (R Z5413 u90 90) u117 117),Z1763,Z1763⟩,⟨(R (R Z2585 u54 54) u58 58),Z6100,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3881,Z7082,Z3881,Z3881⟩⟩,⟨⟨Z885,(R Z5117 u84 84),Z885,Z885⟩,⟨Z1974,(R Z5543 u109 109),Z1974,Z1974⟩,⟨(R u57 Z2947 57),Z6448,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4286 u90 90),(R (R (R Z7240 u24 24) u75 75) u88 88),(R Z4286 u90 90),(R Z4286 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4338 u109 109),Z7299,(R u65 Z26 65)⟩,⟨Z941,(R Z5150 u84 84),Z941,Z941⟩,⟨(R u71 Z2019 71),(R (R Z5607 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6514 u24 24) u88 88),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z295,(R (R Z4634 u109 109) u117 117),Z7614,Z295⟩,⟨(R Z1363 u28 28),Z5238,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2194,Z5754,Z2194,Z2194⟩,⟨Z3445,(R Z6760 u75 75),Z3445,Z3445⟩⟩,⟨⟨(R u12 Z503 12),(R Z4949 u90 90),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z5346 u90 90),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R Z2449 u109 109),(R (R Z5861 u63 63) u127 127),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3753,(R Z6936 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R u71 Z745 71),Z5048,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5459,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 Z2693 116),(R Z6200 u75 75),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨(R Z4134 u84 84),(R (R Z7125 u24 24) u88 88),(R Z4134 u84 84),(R Z4134 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4400,(R (R Z7412 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z1051,(R Z5173 u84 84),Z1051,Z1051⟩,⟨(R u100 Z2061 100),(R Z5629 u109 109),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6568 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4689 u63 63) u127 127),(R (R Z7715 u24 24) u88 88),(R u71 Z330 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5279,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2242,(R (R Z5778 u63 63) u127 127),Z2242,Z2242⟩,⟨Z3568,(R Z6796 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z599,Z4968,Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z5376 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2485,Z5980,Z2485,Z2485⟩,⟨Z3787,(R Z6996 u28 28),Z3787,Z3787⟩⟩,⟨⟨Z804,(R (R Z5074 u84 84) u90 90),Z804,Z804⟩,⟨Z1897,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1897,Z1897⟩,⟨(R u126 Z2815 126),Z6304,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4190 u90 90),(R Z7189 u75 75),(R Z4190 u90 90),(R Z4190 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4513,Z7464,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5198 u90 90),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u57 Z2089 57),Z5650,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,Z6664,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z369 71),(R Z4911 u84 84),(R Z7763 u28 28),(R u71 Z369 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5308 u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2274,Z5805,Z2274,Z2274⟩,⟨Z3641,(R Z6840 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z652,Z4988,Z652,Z652⟩,⟨Z1744,(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),Z1744,Z1744⟩,⟨(R u57 Z2518 57),Z6046,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3840,Z7060,Z3840,Z3840⟩⟩,⟨⟨(R u65 Z853 65),(R Z5097 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5511,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6390,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4261 u90 90),(R Z7212 u75 75),(R Z4261 u90 90),(R Z4261 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4575 u117 117),Z7549,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),Z5216,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5728 u109 109) u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3359,Z6733,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z453 12),Z4931,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1581,(R Z5327 u90 90),Z1581,Z1581⟩,⟨(R u126 Z2391 126),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3707,Z6895,Z3707,Z3707⟩⟩,⟨⟨(R Z699 u94 94),Z5022,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1788 u36 36),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2599 116),Z6114,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z4054,Z7088,Z4054,Z4054⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5121 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),Z5553,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),Z6468,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4292 u90 90),(R (R (R Z7245 u24 24) u75 75) u88 88),(R Z4292 u90 90),(R Z4292 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4304 u90 90),(R (R Z7252 u28 28) u75 75),(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5138 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z6492,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z269,(R (R Z4587 u63 63) u127 127),(R Z7568 u28 28),Z269⟩,⟨(R u57 Z1250 57),Z5224,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2169,Z5736,Z2169,Z2169⟩,⟨Z3382,Z6744,Z3382,Z3382⟩⟩,⟨⟨Z484,(R (R Z4936 u63 63) u127 127),Z484,Z484⟩,⟨Z1591,(R Z5334 u90 90),Z1591,Z1591⟩,⟨Z2402,(R (R Z5842 u63 63) u127 127),Z2402,Z2402⟩,⟨Z3715,(R Z6909 u75 75),Z3715,Z3715⟩⟩,⟨⟨Z705,(R (R Z5032 u109 109) u117 117),Z705,Z705⟩,⟨(R u100 Z1799 100),(R (R Z5430 u63 63) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2632,(R Z6130 u28 28),Z2632,Z2632⟩,⟨Z4068,Z7094,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4354 u117 117),Z7316,(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5156 u63 63) u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2030,Z5614,Z2030,Z2030⟩,⟨(R u57 Z3032 57),(R (R Z6524 u24 24) u88 88),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4648 u63 63) u109 109) u127 127),(R (R Z7637 u24 24) u88 88),(R u71 Z318 71)⟩,⟨Z1372,Z5244,Z1372,Z1372⟩,⟨Z2210,(R Z5763 u109 109),Z2210,Z2210⟩,⟨Z3495,Z6779,Z3495,Z3495⟩⟩,⟨⟨(R u12 Z551 12),Z4955,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u1 Z1663 1),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2454,Z2454⟩,⟨Z3760,Z6942,Z3760,Z3760⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z5056 u63 63) u127 127),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5468,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z6220 u75 75),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,⟨(R Z4147 u84 84),(R Z7134 u28 28),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4431,(R (R (R Z7434 u24 24) u28 28) u88 88),(R u65 Z65 65)⟩,⟨(R Z1074 u117 117),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u100 Z2069 100),(R Z5634 u117 117),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u116 Z3106 116),Z6588,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4711 u117 117),(R Z7737 u28 28),(R u7 Z335 7)⟩,⟨Z1447,(R Z5290 u109 109),Z1447,Z1447⟩,⟨(R u12 Z2249 12),(R Z5784 u117 117),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3577,Z6803,Z3577,Z3577⟩⟩,⟨⟨Z620,Z4974,Z620,Z620⟩,⟨Z1720,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1720,Z1720⟩,⟨Z2498,(R Z5992 u28 28),Z2498,Z2498⟩,⟨Z3806,(R Z7040 u75 75),Z3806,Z3806⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5081 u84 84) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5492,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2826,Z6328,Z2826,Z2826⟩,⟨Z4214,(R Z7199 u75 75),Z4214,Z4214⟩⟩⟩,⟨⟨⟨Z141,Z4531,Z7503,Z141⟩,⟨(R u7 Z1141 7),(R Z5203 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2099 57),Z5711,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3323,Z6692,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4917 u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5314 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u100 Z2285 100),(R Z5812 u117 117),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3651,Z6865,Z3651,Z3651⟩⟩,⟨⟨Z663,Z5010,Z663,Z663⟩,⟨(R u100 Z1752 100),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2542 121),(R (R Z6060 u24 24) u88 88),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3861,Z7069,Z3861,Z3861⟩⟩,⟨⟨Z868,(R Z5106 u84 84),Z868,Z868⟩,⟨Z1957,Z5518,Z1957,Z1957⟩,⟨(R u116 Z2910 116),(R (R Z6408 u24 24) u88 88),(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨(R Z4277 u90 90),(R Z7222 u75 75),(R Z4277 u90 90),(R Z4277 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7267 u75 75),(R u65 Z19 65)⟩,⟨Z922,(R Z5142 u84 84),Z922,Z922⟩,⟨(R u7 Z1997 7),(R Z5577 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),(R (R Z6500 u24 24) u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z288,Z4602,(R (R Z7584 u24 24) u88 88),Z288⟩,⟨(R u121 Z1277 121),Z5229,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2180,(R Z5743 u117 117),Z2180,Z2180⟩,⟨Z3388,(R Z6750 u75 75),Z3388,Z3388⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4941 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1604 u127 127),(R Z5338 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2408,(R Z5847 u117 117),Z2408,Z2408⟩,⟨Z3722,Z6924,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z719 7),Z5037,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5437,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2642 116),(R Z6178 u75 75),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z4099,Z7100,Z4099,Z4099⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4367 u63 63) u127 127),(R (R Z7400 u24 24) u88 88),Z35⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R (R Z5161 u84 84) u117 117),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R Z2052 u36 36),Z5619,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z3047 121),(R Z6542 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4659 u117 117),(R (R (R Z7690 u24 24) u28 28) u88 88),(R u71 Z322 71)⟩,⟨Z1389,Z5266,Z1389,Z1389⟩,⟨Z2226,Z5769,Z2226,Z2226⟩,⟨Z3505,Z6785,Z3505,Z3505⟩⟩,⟨⟨(R u12 Z559 12),Z4959,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1692 65),(R Z5367 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,(R Z5962 u75 75),Z2472,Z2472⟩,⟨Z3776,Z6956,Z3776,Z3776⟩⟩,⟨⟨(R u12 Z777 12),(R Z5063 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1874,(R (R Z5472 u63 63) u127 127),Z1874,Z1874⟩,⟨(R (R Z2740 u54 54) u61 61),Z6244,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4163 u84 84),Z7158,(R Z4163 u84 84),(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4443,(R (R Z7440 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z1082,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1082,Z1082⟩,⟨(R u100 Z2073 100),Z5640,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6632,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4727 u63 63) u127 127),(R Z7751 u28 28),(R u7 Z341 7)⟩,⟨Z1487,(R (R Z5297 u63 63) u127 127),Z1487,Z1487⟩,⟨(R u12 Z2258 12),(R (R Z5792 u109 109) u117 117),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3610,Z6817,Z3610,Z3610⟩⟩,⟨⟨Z631,(R (R Z4978 u63 63) u127 127),Z631,Z631⟩,⟨(R Z1734 u36 36),(R Z5385 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2505 u128 128),Z6014,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3827,(R Z7047 u75 75),Z3827,Z3827⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5085 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,Z5500,Z1925,Z1925⟩,⟨Z2838,(R (R Z6360 u24 24) u88 88),Z2838,Z2838⟩,⟨Z4243,(R (R (R Z7204 u24 24) u75 75) u88 88),Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4554,(R (R Z7518 u24 24) u88 88),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R (R Z5716 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3335,Z6717,Z3335,Z3335⟩⟩,⟨⟨(R Z436 u75 75),Z4922,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1553,(R (R Z5319 u90 90) u109 109),Z1553,Z1553⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5818 u109 109),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3674,Z6874,Z3674,Z3674⟩⟩,⟨⟨Z682,Z5015,Z682,Z682⟩,⟨Z1756,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1756,Z1756⟩,⟨Z2560,Z6078,Z2560,Z2560⟩,⟨Z3866,Z7075,Z3866,Z3866⟩⟩,⟨⟨Z879,(R Z5112 u84 84),Z879,Z879⟩,⟨Z1971,(R Z5534 u109 109),Z1971,Z1971⟩,⟨(R u57 Z2941 57),Z6432,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4282 u90 90) u109 109),(R (R (R Z7227 u24 24) u75 75) u88 88),(R (R Z4282 u90 90) u109 109),(R (R Z4282 u90 90) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4330,(R Z7287 u75 75),(R u65 Z23 65)⟩,⟨Z935,(R (R (R Z5147 u63 63) u84 84) u127 127),Z935,Z935⟩,⟨(R u71 Z2013 71),(R (R Z5586 u63 63) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2964 121),(R (R Z6508 u24 24) u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z292,(R (R Z4618 u63 63) u127 127),Z7601,Z292⟩,⟨(R (R Z1312 u28 28) u58 58),Z5233,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2187,Z5750,Z2187,Z2187⟩,⟨Z3437,(R (R Z6754 u28 28) u75 75),Z3437,Z3437⟩⟩,⟨⟨(R u12 Z497 12),(R Z4946 u90 90),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),(R Z5343 u90 90),(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨Z2432,Z5854,Z2432,Z2432⟩,⟨Z3737,Z6928,Z3737,Z3737⟩⟩,⟨⟨(R u71 Z733 71),(R Z5043 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5442 u63 63) u127 127),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 Z2649 116),(R (R (R Z6192 u24 24) u75 75) u88 88),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R (R Z4126 u84 84) u90 90),Z7106,(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4391 u109 109),Z7406,(R u1 Z39 1)⟩,⟨Z1044,(R (R Z5167 u84 84) u109 109),Z1044,Z1044⟩,⟨(R u100 Z2057 100),(R (R Z5624 u63 63) u127 127),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z3060 121),(R Z6556 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4679 u117 117),(R (R (R Z7696 u24 24) u28 28) u88 88),(R u71 Z327 71)⟩,⟨(R Z1393 u75 75),Z5275,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R Z2239 u75 75),(R (R Z5773 u63 63) u127 127),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3521,Z6792,Z3521,Z3521⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4963,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u65 Z1700 65),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2481,Z5972,Z2481,Z2481⟩,⟨Z3783,(R (R Z6989 u24 24) u88 88),Z3783,Z3783⟩⟩,⟨⟨Z798,(R Z5070 u84 84),Z798,Z798⟩,⟨Z1885,Z5479,Z1885,Z1885⟩,⟨(R u126 Z2809 126),Z6272,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4178 u84 84),Z7169,(R Z4178 u84 84),(R Z4178 u84 84)⟩⟩⟩,⟨⟨⟨Z88,(R Z4455 u117 117),(R Z7448 u28 28),Z88⟩,⟨Z1112,(R Z5194 u90 90),Z1112,Z1112⟩,⟨Z2080,(R (R Z5646 u63 63) u127 127),Z2080,Z2080⟩,⟨(R u126 Z3205 126),Z6656,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4905 u84 84) u90 90),(R Z7758 u28 28),(R u71 Z364 71)⟩,⟨(R Z1498 u94 94),Z5301,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u100 Z2270 100),Z5800,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3632,(R (R Z6832 u24 24) u88 88),Z3632,Z3632⟩⟩,⟨⟨(R Z649 u109 109),Z4985,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u100 Z1740 100),(R (R Z5392 u90 90) u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2512 57),(R Z6036 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3833,Z7054,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z847 65),(R Z5091 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5507 u63 63) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2874 u117 117),Z6380,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R Z4256 u90 90),(R Z7209 u75 75),(R Z4256 u90 90),(R Z4256 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4567,Z7542,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),Z5212,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z5723,Z2136,Z2136⟩,⟨Z3352,Z6725,Z3352,Z3352⟩⟩,⟨⟨Z447,Z4928,Z447,Z447⟩,⟨(R Z1577 u63 63),(R (R Z5323 u90 90) u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2386 126),(R (R Z5828 u109 109) u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3690,(R (R Z6890 u24 24) u88 88),Z3690,Z3690⟩⟩,⟨⟨Z691,Z5019,Z691,Z691⟩,⟨Z1765,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1765,Z1765⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6102 u75 75),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨(R Z3903 u84 84),(R (R Z7084 u24 24) u88 88),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨Z887,(R Z5118 u84 84),Z887,Z887⟩,⟨Z1975,Z5549,Z1975,Z1975⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6450 u24 24) u88 88),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4288 u90 90),(R (R (R Z7241 u24 24) u75 75) u88 88),(R Z4288 u90 90),(R Z4288 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4339 u109 109),Z7300,(R u65 Z27 65)⟩,⟨Z943,(R Z5151 u84 84),Z943,Z943⟩,⟨(R u71 Z2021 71),Z5610,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R (R Z6516 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z296,(R (R Z4635 u109 109) u117 117),Z7623,Z296⟩,⟨(R Z1364 u28 28),(R Z5239 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2196,Z5755,Z2196,Z2196⟩,⟨Z3446,(R Z6761 u75 75),Z3446,Z3446⟩⟩,⟨⟨Z519,(R Z4950 u90 90),Z519,Z519⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5347 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R Z5862 u63 63) u127 127),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3754,Z6938,Z3754,Z3754⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5050 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5461,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 (R u100 Z2695 100) 116),(R Z6202 u75 75),(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,⟨(R Z4136 u84 84),(R Z7130 u28 28),(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4407 u117 117),Z7415,(R u1 Z45 1)⟩,⟨Z1054,(R (R Z5174 u84 84) u117 117),Z1054,Z1054⟩,⟨(R u100 Z2062 100),(R Z5630 u109 109),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6576,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4691 u63 63) u127 127),(R (R Z7720 u24 24) u88 88),(R u71 Z331 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5280,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2243,(R Z5779 u117 117),Z2243,Z2243⟩,⟨Z3569,Z6797,Z3569,Z3569⟩⟩,⟨⟨Z606,Z4969,Z606,Z606⟩,⟨Z1706,(R Z5377 u90 90),Z1706,Z1706⟩,⟨Z2487,Z5984,Z2487,Z2487⟩,⟨Z3789,(R Z6997 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5075 u84 84) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1898,Z5488,Z1898,Z1898⟩,⟨(R u126 Z2816 126),(R (R Z6306 u24 24) u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4192 u90 90),(R (R (R Z7191 u24 24) u75 75) u88 88),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4514,Z7483,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5199 u90 90),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u57 Z2091 57),(R (R Z5651 u63 63) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3318,Z6672,Z3318,Z3318⟩⟩,⟨⟨(R Z386 u88 88),(R Z4912 u84 84),(R Z7765 u28 28),(R Z386 u88 88)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u100 Z2276 100),(R (R Z5806 u63 63) u127 127),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3642,(R Z6844 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z653,Z4989,Z653,Z653⟩,⟨Z1746,(R Z5397 u90 90),Z1746,Z1746⟩,⟨(R u57 Z2524 57),Z6048,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3854,Z7061,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1951,Z5514,Z1951,Z1951⟩,⟨Z2878,Z6392,Z2878,Z2878⟩,⟨(R Z4270 u90 90),(R (R (R Z7216 u24 24) u75 75) u88 88),(R Z4270 u90 90),(R Z4270 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4578,Z7557,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1177 u88 88),Z5217,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2160 u58 58),(R Z5730 u109 109),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3372,Z6734,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z454 12),Z4932,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1582,(R Z5329 u90 90),Z1582,Z1582⟩,⟨(R u126 Z2393 126),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3708,Z6896,Z3708,Z3708⟩⟩,⟨⟨(R Z701 u94 94),Z5023,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1790 u36 36),Z5418,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u116 Z2602 116),Z6116,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨(R Z4058 u90 90),Z7089,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5122 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),Z5557,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),Z6472,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4294 u90 90),(R (R Z7248 u28 28) u75 75),(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4306 u90 90),(R (R Z7253 u28 28) u75 75),(R u1 Z16 1)⟩,⟨Z917,(R Z5139 u84 84),Z917,Z917⟩,⟨(R u7 Z1993 7),Z5570,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),(R (R (R Z6494 u24 24) u28 28) u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z270,(R Z4591 u109 109),Z7577,Z270⟩,⟨(R u57 Z1251 57),Z5226,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2171,(R (R Z5737 u63 63) u127 127),Z2171,Z2171⟩,⟨Z3384,Z6745,Z3384,Z3384⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4937 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1601 u127 127),(R Z5335 u90 90),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2403,(R Z5843 u117 117),Z2403,Z2403⟩,⟨Z3716,(R Z6911 u75 75),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z707 7),(R Z5033 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1817,Z5433,Z1817,Z1817⟩,⟨(R Z2634 u52 52),Z6154,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z4082,(R (R Z7096 u24 24) u88 88),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4358,Z7325,(R u65 Z32 65)⟩,⟨(R Z968 u84 84),(R (R Z5157 u84 84) u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2038,Z5615,Z2038,Z2038⟩,⟨(R u57 Z3033 57),(R (R Z6530 u24 24) u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4650,(R (R Z7638 u24 24) u88 88),(R u71 Z319 71)⟩,⟨Z1374,Z5245,Z1374,Z1374⟩,⟨Z2212,(R Z5766 u109 109),Z2212,Z2212⟩,⟨Z3498,Z6780,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z553 12),Z4956,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u1 Z1666 1),(R Z5363 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,(R (R Z5872 u63 63) u127 127),Z2459,Z2459⟩,⟨Z3762,Z6947,Z3762,Z3762⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5057 u84 84) u90 90),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u100 Z1866 100),(R Z5469 u117 117),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 (R u100 Z2709 100) 116),(R Z6224 u75 75),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,⟨(R Z4150 u84 84),Z7146,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4434,(R (R Z7436 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R Z1075 u117 117),(R (R Z5183 u84 84) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2070,(R (R Z5637 u63 63) u127 127),Z2070,Z2070⟩,⟨Z3107,Z6592,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z7742 u28 28),(R u7 Z336 7)⟩,⟨(R u30 Z1450 30),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u12 Z2252 12),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3579,(R Z6808 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z623,(R Z4975 u117 117),Z623,Z623⟩,⟨Z1729,(R (R Z5382 u90 90) u109 109),Z1729,Z1729⟩,⟨(R Z2501 u128 128),Z5996,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3808,(R Z7041 u75 75),Z3808,Z3808⟩⟩,⟨⟨Z811,(R (R Z5082 u84 84) u90 90),Z811,Z811⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5493 u63 63) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2828,Z6336,Z2828,Z2828⟩,⟨Z4230,(R Z7201 u75 75),Z4230,Z4230⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4539 u117 117),(R (R (R Z7512 u24 24) u28 28) u88 88),(R u12 Z155 12)⟩,⟨(R u7 Z1143 7),(R (R Z5204 u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2102 57),Z5712,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3326,Z6700,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z421 65),(R Z4918 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5316 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2291 u76 76),(R (R (R Z5813 u63 63) u117 117) u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3663,Z6866,Z3663,Z3663⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z5011 u63 63) u127 127),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u100 Z1753 100),(R Z5403 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2547 121),(R Z6062 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3862,(R (R Z7071 u24 24) u88 88),Z3862,Z3862⟩⟩,⟨⟨Z873,(R Z5108 u84 84),Z873,Z873⟩,⟨Z1959,Z5519,Z1959,Z1959⟩,⟨(R (R Z2928 u88 88) u128 128),Z6416,(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩,⟨(R Z4278 u90 90),(R Z7223 u75 75),(R Z4278 u90 90),(R Z4278 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4316,(R Z7278 u75 75),(R u65 Z20 65)⟩,⟨Z924,(R Z5143 u84 84),Z924,Z924⟩,⟨(R u71 Z2007 71),(R (R Z5580 u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),(R (R Z6502 u24 24) u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z289,(R Z4607 u117 117),(R Z7593 u28 28),Z289⟩,⟨(R u121 Z1279 121),Z5230,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2183,Z5744,Z2183,Z2183⟩,⟨Z3390,(R Z6751 u75 75),Z3390,Z3390⟩⟩,⟨⟨(R Z491 u90 90),(R Z4942 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1605 u127 127),(R (R (R Z5339 u63 63) u90 90) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2423,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2423,Z2423⟩,⟨Z3725,Z6925,Z3725,Z3725⟩⟩,⟨⟨(R u7 Z720 7),(R Z5038 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1849 100),Z5438,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u116 Z2643 116),(R Z6184 u75 75),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨(R Z4107 u117 117),Z7102,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4380,(R Z7401 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5163 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z2053 u36 36),Z5620,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z3048 121),(R Z6548 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4670 u63 63) u127 127),(R (R (R Z7691 u24 24) u28 28) u88 88),(R u71 Z324 71)⟩,⟨(R Z1390 u75 75),(R (R Z5267 u63 63) u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2236,(R Z5770 u117 117),Z2236,Z2236⟩,⟨Z3509,Z6787,Z3509,Z3509⟩⟩,⟨⟨(R u12 Z561 12),Z4960,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1694 65),(R Z5368 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5964 u75 75),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3778,Z6967,Z3778,Z3778⟩⟩,⟨⟨Z787,(R Z5064 u84 84),Z787,Z787⟩,⟨Z1876,Z5475,Z1876,Z1876⟩,⟨(R (R Z2741 u54 54) u61 61),Z6248,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4166 u84 84),Z7159,(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4447,(R Z7445 u28 28),(R u65 Z70 65)⟩,⟨(R u30 Z1093 30),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u100 Z2074 100),Z5641,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3197 126),Z6636,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4730 u63 63) u127 127),(R Z7753 u28 28),(R u7 Z343 7)⟩,⟨(R Z1495 u94 94),Z5298,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u12 Z2261 12),(R Z5794 u109 109),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3613,(R (R Z6818 u24 24) u88 88),Z3613,Z3613⟩⟩,⟨⟨Z637,Z4981,Z637,Z637⟩,⟨(R Z1735 u36 36),(R Z5387 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2506 u128 128),Z6016,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3828,(R Z7049 u75 75),Z3828,Z3828⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5086 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,Z5501,Z1928,Z1928⟩,⟨(R Z2850 u63 63),(R Z6362 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨(R (R Z4249 u63 63) u127 127),(R (R Z7205 u28 28) u75 75),(R (R Z4249 u63 63) u127 127),(R (R Z4249 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z194,Z4555,(R Z7525 u28 28),Z194⟩,⟨(R u7 Z1149 7),Z5208,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2123 121),(R Z5717 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3337,(R (R Z6720 u24 24) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z440,Z4923,Z440,Z440⟩,⟨Z1554,(R Z5320 u90 90),Z1554,Z1554⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5819 u109 109) u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3675,Z6878,Z3675,Z3675⟩⟩,⟨⟨Z683,Z5016,Z683,Z683⟩,⟨Z1757,(R Z5409 u90 90),Z1757,Z1757⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6080,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3868,Z7077,Z3868,Z3868⟩⟩,⟨⟨Z882,(R (R (R Z5114 u63 63) u84 84) u127 127),Z882,Z882⟩,⟨Z1972,(R Z5538 u117 117),Z1972,Z1972⟩,⟨(R u57 Z2945 57),Z6436,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4283 u90 90) u109 109),(R Z7234 u75 75),(R (R Z4283 u90 90) u109 109),(R (R Z4283 u90 90) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4331,(R Z7289 u75 75),(R u65 Z24 65)⟩,⟨Z938,(R Z5148 u84 84),Z938,Z938⟩,⟨(R u71 Z2016 71),Z5603,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6510 u24 24) u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z293,(R (R Z4620 u63 63) u127 127),Z7604,Z293⟩,⟨Z1341,(R (R Z5234 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2188,(R (R Z5751 u63 63) u127 127),Z2188,Z2188⟩,⟨Z3439,(R Z6756 u75 75),Z3439,Z3439⟩⟩,⟨⟨(R u12 Z499 12),(R Z4947 u90 90),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1638,(R (R Z5344 u90 90) u109 109),Z1638,Z1638⟩,⟨Z2434,(R (R Z5856 u63 63) u127 127),Z2434,Z2434⟩,⟨Z3738,Z6933,Z3738,Z3738⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5046 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5457,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2658,(R (R Z6194 u28 28) u75 75),Z2658,Z2658⟩,⟨(R (R Z4128 u84 84) u90 90),Z7114,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4392 u109 109),Z7407,(R u1 Z40 1)⟩,⟨Z1047,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z1047,Z1047⟩,⟨Z2058,(R Z5626 u109 109),Z2058,Z2058⟩,⟨(R Z3069 u127 127),(R Z6558 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4682,(R (R Z7709 u24 24) u88 88),(R u71 Z328 71)⟩,⟨Z1427,(R (R Z5276 u63 63) u127 127),Z1427,Z1427⟩,⟨(R Z2240 u75 75),Z5776,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3563,Z6793,Z3563,Z3563⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z4965 u63 63) u127 127),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u65 Z1701 65),(R Z5373 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2482,Z5974,Z2482,Z2482⟩,⟨Z3784,(R Z6993 u28 28),Z3784,Z3784⟩⟩,⟨⟨Z799,(R Z5071 u84 84),Z799,Z799⟩,⟨Z1888,(R (R Z5480 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u126 Z2812 126),Z6292,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7175 u75 75),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4466 u63 63) u127 127),(R Z7449 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,(R Z5195 u90 90),Z1121,Z1121⟩,⟨Z2083,(R Z5648 u117 117),Z2083,Z2083⟩,⟨(R u126 Z3207 126),Z6658,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4907 u84 84),(R Z7759 u28 28),(R u71 Z365 71)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5302 u63 63) u127 127),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2271,(R (R Z5801 u63 63) u127 127),Z2271,Z2271⟩,⟨Z3633,(R (R Z6835 u24 24) u88 88),Z3633,Z3633⟩⟩,⟨⟨(R Z650 u109 109),Z4986,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u100 Z1741 100),(R (R Z5394 u90 90) u109 109),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2515 57),Z6040,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3835,Z7055,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z849 65),(R Z5093 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5508 u63 63) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6382,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z4258 u90 90),(R Z7210 u75 75),(R Z4258 u90 90),(R Z4258 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4570,Z7543,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z5213,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,(R (R Z5724 u63 63) u127 127),Z2151,Z2151⟩,⟨Z3353,Z6726,Z3353,Z3353⟩⟩,⟨⟨Z450,(R Z4929 u109 109),Z450,Z450⟩,⟨(R Z1579 u63 63),(R Z5324 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2388 126),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3691,Z6893,Z3691,Z3691⟩⟩,⟨⟨Z693,(R (R Z5020 u63 63) u127 127),Z693,Z693⟩,⟨Z1782,(R Z5415 u90 90),Z1782,Z1782⟩,⟨(R u116 Z2590 116),Z6108,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3915,Z7086,Z3915,Z3915⟩⟩,⟨⟨Z897,(R (R Z5119 u84 84) u109 109),Z897,Z897⟩,⟨Z1976,(R (R Z5550 u63 63) u127 127),Z1976,Z1976⟩,⟨(R u121 Z2949 121),(R (R Z6452 u24 24) u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4290 u90 90),(R (R (R Z7243 u24 24) u75 75) u88 88),(R Z4290 u90 90),(R Z4290 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4342,Z7302,(R u65 Z28 65)⟩,⟨Z958,(R Z5152 u84 84),Z958,Z958⟩,⟨(R u71 Z2022 71),Z5611,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),(R (R Z6518 u24 24) u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z297,(R Z4642 u109 109),Z7627,Z297⟩,⟨(R Z1365 u28 28),Z5240,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2198,Z5756,Z2198,Z2198⟩,⟨Z3447,(R Z6763 u75 75),Z3447,Z3447⟩⟩,⟨⟨(R u12 Z547 12),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R Z5348 u90 90) u117 117),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3756,Z6939,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z751 71),(R Z5051 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5462,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 (R u100 Z2698 100) 116),(R Z6212 u75 75),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,⟨(R Z4137 u84 84),(R Z7131 u28 28),(R Z4137 u84 84),(R Z4137 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4408 u117 117),Z7417,(R u65 Z62 65)⟩,⟨Z1060,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1060,Z1060⟩,⟨Z2064,(R (R (R Z5631 u63 63) u109 109) u127 127),Z2064,Z2064⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6580,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4698,(R (R Z7724 u24 24) u88 88),(R u71 Z332 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5283,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2245,Z5780,Z2245,Z2245⟩,⟨Z3570,Z6800,Z3570,Z3570⟩⟩,⟨⟨Z609,Z4970,Z609,Z609⟩,⟨Z1712,(R (R Z5378 u90 90) u117 117),Z1712,Z1712⟩,⟨Z2489,(R (R Z5986 u24 24) u88 88),Z2489,Z2489⟩,⟨Z3801,Z7023,Z3801,Z3801⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5077 u84 84) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1918 u109 109) u117 117),Z5489,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u126 Z2818 126),(R (R Z6308 u24 24) u88 88),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4194,(R (R Z7192 u28 28) u75 75),Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4515,Z7485,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5200 u90 90) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2093 57),(R (R Z5652 u63 63) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3319,Z6676,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z389 1),(R Z4914 u84 84),Z7808,(R u1 Z389 1)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5311 u63 63) u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u100 Z2279 100),(R Z5807 u117 117),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3644,(R Z6845 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z654,(R (R Z4990 u63 63) u127 127),Z654,Z654⟩,⟨(R u100 Z1749 100),(R Z5398 u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2525 57),Z6052,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3858,Z7063,Z3858,Z3858⟩⟩,⟨⟨(R u65 Z856 65),(R Z5102 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1952,Z5515,Z1952,Z1952⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6400,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4272 u90 90),(R (R Z7217 u28 28) u75 75),(R Z4272 u90 90),(R Z4272 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4582,Z7558,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,Z5219,Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5731 u63 63) u109 109) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3373,Z6735,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z456 12),(R Z4933 u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1584,(R Z5330 u90 90),Z1584,Z1584⟩,⟨(R u126 Z2394 126),Z5838,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3710,Z6897,Z3710,Z3710⟩⟩,⟨⟨(R Z702 u94 94),Z5024,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1791,Z5420,Z1791,Z1791⟩,⟨Z2611,Z6118,Z2611,Z2611⟩,⟨(R Z4060 u90 90),Z7090,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5123 u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1986 7),(R (R Z5558 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),Z6476,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4296 u90 90),(R (R Z7249 u28 28) u75 75),(R Z4296 u90 90),(R Z4296 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4309 u63 63) u90 90) u127 127),(R (R Z7254 u28 28) u75 75),(R u1 Z17 1)⟩,⟨Z919,(R (R Z5140 u84 84) u109 109),Z919,Z919⟩,⟨(R u7 Z1995 7),(R (R Z5571 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),(R (R (R Z6496 u24 24) u28 28) u88 88),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z271,Z4595,(R (R (R Z7578 u24 24) u28 28) u88 88),Z271⟩,⟨(R u121 Z1274 121),(R Z5227 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2175,Z5738,Z2175,Z2175⟩,⟨Z3385,Z6747,Z3385,Z3385⟩⟩,⟨⟨(R Z488 u76 76),(R Z4938 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1602 u127 127),(R (R Z5336 u90 90) u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2405,Z5844,Z2405,Z2405⟩,⟨Z3718,(R Z6912 u75 75),Z3718,Z3718⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1845 100),Z5434,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2635 u52 52),(R Z6174 u75 75),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z4086,(R Z7097 u28 28),Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4362,Z7328,(R u65 Z33 65)⟩,⟨Z969,(R Z5159 u84 84),Z969,Z969⟩,⟨Z2044,(R (R Z5616 u63 63) u127 127),Z2044,Z2044⟩,⟨(R u57 Z3034 57),(R (R Z6532 u24 24) u88 88),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4651,(R (R Z7639 u24 24) u88 88),(R u71 Z320 71)⟩,⟨Z1376,(R (R Z5246 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2213,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2213,Z2213⟩,⟨Z3500,(R (R Z6782 u24 24) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z555 12),Z4957,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u1 Z1672 1),(R Z5364 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2461,Z5958,Z2461,Z2461⟩,⟨Z3763,(R Z6949 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u12 Z771 12),(R Z5059 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1871,Z5470,Z1871,Z1871⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6232 u75 75),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨(R Z4154 u84 84),Z7147,(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4438 u109 109),(R (R Z7437 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z1076,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1076,Z1076⟩,⟨Z2071,Z5638,Z2071,Z2071⟩,⟨(R u116 Z3117 116),Z6600,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z7743 u28 28),(R u7 Z338 7)⟩,⟨(R u30 Z1455 30),Z5292,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2254,(R (R Z5787 u63 63) u127 127),Z2254,Z2254⟩,⟨Z3603,Z6814,Z3603,Z3603⟩⟩,⟨⟨Z625,Z4976,Z625,Z625⟩,⟨Z1730,(R Z5383 u90 90),Z1730,Z1730⟩,⟨(R Z2503 u128 128),Z5998,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3823,(R (R (R Z7042 u24 24) u75 75) u88 88),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5083 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5496,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2829,Z6340,Z2829,Z2829⟩,⟨Z4231,(R Z7202 u75 75),Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4546,(R (R Z7513 u24 24) u88 88),(R u12 Z158 12)⟩,⟨(R u7 Z1145 7),(R Z5205 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),(R Z5713 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3327,Z6708,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5317 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2310,(R (R Z5815 u63 63) u127 127),Z2310,Z2310⟩,⟨Z3665,Z6869,Z3665,Z3665⟩⟩,⟨⟨Z679,Z5012,Z679,Z679⟩,⟨(R u100 Z1754 100),(R Z5405 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2548 121),Z6068,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3863,(R Z7072 u28 28),Z3863,Z3863⟩⟩,⟨⟨Z875,(R Z5110 u84 84),Z875,Z875⟩,⟨Z1962,(R (R Z5520 u63 63) u127 127),Z1962,Z1962⟩,⟨(R u57 Z2939 57),Z6424,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4279 u90 90),(R Z7224 u75 75),(R Z4279 u90 90),(R Z4279 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4318,(R Z7279 u75 75),(R u65 Z21 65)⟩,⟨Z926,(R (R Z5144 u84 84) u117 117),Z926,Z926⟩,⟨(R u71 Z2010 71),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),(R (R Z6504 u24 24) u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z290,(R Z4608 u117 117),(R Z7596 u28 28),Z290⟩,⟨(R u121 Z1280 121),(R Z5231 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2185,(R (R Z5746 u63 63) u127 127),Z2185,Z2185⟩,⟨Z3425,(R Z6752 u75 75),Z3425,Z3425⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4943 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1606,(R Z5341 u90 90),Z1606,Z1606⟩,⟨(R Z2425 u63 63),(R (R Z5851 u63 63) u127 127),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3733,Z6926,Z3733,Z3733⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5041 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5439 u117 117),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 Z2645 116),(R Z6188 u75 75),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨(R (R Z4119 u63 63) u127 127),Z7103,(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4382,Z7403,(R u1 Z37 1)⟩,⟨Z1023,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1023,Z1023⟩,⟨Z2054,(R Z5621 u117 117),Z2054,Z2054⟩,⟨(R u121 Z3058 121),(R Z6550 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4671 u63 63) u127 127),(R (R (R Z7692 u24 24) u28 28) u88 88),(R u71 Z325 71)⟩,⟨(R Z1391 u75 75),Z5271,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R Z2237 u75 75),Z5771,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3515,Z6788,Z3515,Z3515⟩⟩,⟨⟨(R u12 Z564 12),Z4961,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1695 65),(R Z5370 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5968,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3780,(R (R Z6986 u24 24) u88 88),Z3780,Z3780⟩⟩,⟨⟨Z788,(R Z5066 u84 84),Z788,Z788⟩,⟨Z1877,Z5476,Z1877,Z1877⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6252 u24 24) u88 88),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4167 u84 84),Z7163,(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4450,(R Z7446 u28 28),(R u65 Z71 65)⟩,⟨Z1108,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1108,Z1108⟩,⟨(R u100 Z2075 100),(R (R Z5642 u63 63) u127 127),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u126 Z3198 126),Z6644,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4731 u63 63) u127 127),(R Z7754 u28 28),(R u71 Z361 71)⟩,⟨(R Z1496 u94 94),(R Z5299 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2263 u36 36),(R (R (R Z5795 u63 63) u109 109) u127 127),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3619,Z6825,Z3619,Z3619⟩⟩,⟨⟨Z646,Z4982,Z646,Z646⟩,⟨(R Z1736 u36 36),(R Z5388 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2507,Z6020,Z2507,Z2507⟩,⟨Z3829,(R Z7050 u75 75),Z3829,Z3829⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,(R (R Z5502 u63 63) u127 127),Z1931,Z1931⟩,⟨(R (R Z2872 u117 117) u127 127),Z6370,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R (R Z4251 u63 63) u127 127),(R Z7207 u75 75),(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4559 u109 109),(R Z7527 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),Z5209,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z5718,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3339,(R Z6721 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z443 12),Z4924,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1559,(R Z5321 u90 90),Z1559,Z1559⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R (R Z5822 u63 63) u109 109) u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3677,Z6880,Z3677,Z3677⟩⟩,⟨⟨Z685,(R Z5017 u117 117),Z685,Z685⟩,⟨Z1758,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1758,Z1758⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6092,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3875,Z7078,Z3875,Z3875⟩⟩,⟨⟨Z884,(R Z5116 u84 84),Z884,Z884⟩,⟨Z1973,(R (R Z5541 u63 63) u127 127),Z1973,Z1973⟩,⟨(R u57 Z2946 57),Z6440,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4284 u90 90) u109 109),(R (R (R (R Z7238 u24 24) u28 28) u75 75) u88 88),(R (R Z4284 u90 90) u109 109),(R (R Z4284 u90 90) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4334,Z7294,(R u65 Z25 65)⟩,⟨Z940,(R (R Z5149 u84 84) u109 109),Z940,Z940⟩,⟨(R u71 Z2018 71),Z5606,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6512 u24 24) u88 88),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z294,(R Z4627 u109 109),Z7608,Z294⟩,⟨Z1358,Z5237,Z1358,Z1358⟩,⟨Z2189,(R (R Z5752 u63 63) u127 127),Z2189,Z2189⟩,⟨Z3443,(R Z6758 u75 75),Z3443,Z3443⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4948 u90 90) u117 117),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5345 u90 90),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3739,(R (R Z6935 u24 24) u88 88),Z3739,Z3739⟩⟩,⟨⟨(R u71 Z740 71),(R Z5047 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1857 100),Z5458,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2665,(R (R Z6196 u28 28) u75 75),Z2665,Z2665⟩,⟨(R Z4130 u84 84),(R (R Z7124 u24 24) u88 88),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4399,Z7408,(R u1 Z42 1)⟩,⟨Z1049,(R Z5172 u84 84),Z1049,Z1049⟩,⟨Z2059,(R (R Z5628 u109 109) u117 117),Z2059,Z2059⟩,⟨Z3071,(R Z6560 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),Z4683,(R (R Z7714 u24 24) u88 88),(R u71 Z329 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5278,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2241 u75 75),Z5777,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3564,(R (R Z6795 u24 24) u88 88),Z3564,Z3564⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4966,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u65 Z1703 65),(R Z5375 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2484,Z5976,Z2484,Z2484⟩,⟨Z3786,(R Z6995 u28 28),Z3786,Z3786⟩⟩,⟨⟨Z800,(R (R (R Z5072 u63 63) u84 84) u127 127),Z800,Z800⟩,⟨Z1893,(R Z5481 u109 109),Z1893,Z1893⟩,⟨(R u126 Z2813 126),Z6300,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7188 u75 75),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4467 u63 63) u127 127),(R Z7450 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5197 u90 90),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u57 Z2086 57),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6660,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4908 u84 84),(R Z7760 u28 28),(R u71 Z367 71)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5306 u63 63) u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u100 Z2273 100),Z5802,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3635,(R Z6839 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R Z651 u109 109),(R Z4987 u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1743,(R (R Z5395 u90 90) u109 109),Z1743,Z1743⟩,⟨(R u57 Z2516 57),Z6044,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3837,(R Z7058 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R u65 Z851 65),(R Z5095 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5510,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2876 u127 127),Z6386,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4260 u90 90),(R Z7211 u75 75),(R Z4260 u90 90),(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4574 u117 117),Z7548,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),Z5215,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5727 u109 109),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3357,(R Z6731 u75 75),Z3357,Z3357⟩⟩,⟨⟨(R u12 Z452 12),Z4930,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1580,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1580,Z1580⟩,⟨(R u126 Z2390 126),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3696,Z6894,Z3696,Z3696⟩⟩,⟨⟨Z696,(R Z5021 u109 109),Z696,Z696⟩,⟨(R Z1787 u36 36),(R (R (R Z5416 u63 63) u90 90) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 Z2598 116),Z6112,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3918,Z7087,Z3918,Z3918⟩⟩,⟨⟨Z909,(R Z5120 u84 84),Z909,Z909⟩,⟨Z1977,Z5552,Z1977,Z1977⟩,⟨(R u121 Z2950 121),Z6460,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4291 u90 90),(R (R (R Z7244 u24 24) u75 75) u88 88),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4346,Z7303,(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R (R Z5153 u84 84) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2023 71),Z5612,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3021 57),(R (R Z6520 u24 24) u88 88),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4646 u63 63) u109 109) u127 127),Z7629,(R u7 Z316 7)⟩,⟨Z1368,Z5241,Z1368,Z1368⟩,⟨Z2206,Z5759,Z2206,Z2206⟩,⟨Z3449,Z6764,Z3449,Z3449⟩⟩,⟨⟨(R u12 Z548 12),Z4952,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),(R Z5349 u90 90),(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,⟨(R Z2452 u127 127),(R (R Z5868 u63 63) u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3758,Z6940,Z3758,Z3758⟩⟩,⟨⟨(R Z754 u75 75),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u100 Z1862 100),(R (R Z5463 u63 63) u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 (R u100 Z2700 100) 116),(R Z6216 u75 75),(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,⟨(R Z4139 u84 84),(R Z7132 u28 28),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4418 u63 63) u127 127),Z7419,(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),(R Z5178 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u100 Z2067 100),Z5632,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6584,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4706 u63 63) u127 127),(R (R Z7727 u24 24) u88 88),(R u71 Z333 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5284 u63 63) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u12 Z2246 12),(R (R Z5782 u63 63) u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3572,Z6801,Z3572,Z3572⟩⟩,⟨⟨Z615,(R Z4971 u109 109),Z615,Z615⟩,⟨Z1717,(R Z5379 u90 90),Z1717,Z1717⟩,⟨Z2493,(R (R Z5988 u24 24) u88 88),Z2493,Z2493⟩,⟨Z3803,(R Z7038 u75 75),Z3803,Z3803⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5078 u84 84) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1919 u109 109),(R Z5490 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2821 u117 117),(R Z6310 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4200,(R Z7194 u75 75),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4523 u109 109),Z7489,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5201 u90 90),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u57 Z2095 57),Z5708,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,Z6680,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z392 1),(R Z4915 u84 84),Z7823,(R u1 Z392 1)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5312 u63 63) u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2280,Z5809,Z2280,Z2280⟩,⟨Z3645,Z6857,Z3645,Z3645⟩⟩,⟨⟨Z657,Z5006,Z657,Z657⟩,⟨(R u100 Z1750 100),(R Z5400 u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2535 121),Z6056,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3859,Z7064,Z3859,Z3859⟩⟩,⟨⟨Z859,(R Z5104 u84 84),Z859,Z859⟩,⟨Z1954,Z5516,Z1954,Z1954⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),Z6404,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩,⟨(R Z4274 u90 90),(R Z7218 u75 75),(R Z4274 u90 90),(R Z4274 u90 90)⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4585 u63 63) u127 127),Z7561,Z247⟩,⟨(R u57 Z1239 57),(R (R Z5221 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5732,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3375,(R (R Z6737 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z459,Z4934,Z459,Z459⟩,⟨Z1585,(R Z5331 u90 90),Z1585,Z1585⟩,⟨(R Z2396 u109 109),Z5840,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3712,(R (R (R Z6906 u24 24) u75 75) u88 88),Z3712,Z3712⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5028 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1793 100),(R Z5423 u109 109),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2613,(R (R Z6126 u24 24) u88 88),Z2613,Z2613⟩,⟨Z4062,Z7091,Z4062,Z4062⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5124 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R Z5561 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),Z6480,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4299 u90 90) u117 117),(R (R Z7250 u28 28) u75 75),(R (R Z4299 u90 90) u117 117),(R (R Z4299 u90 90) u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28785 ok28785)
