import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s24156 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080990361923141672) (lf 57349) (lf 57349)) (node (lf 62125695639569) (lf 136347495776314) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232909840411) (lf 1130500274633703462) (lf 52232909840411) (lf 52232909840411)) (lf 3391821)) (node (node (lf 112160656171140) (lf 1026915281496997932) (lf 112160656171140) (lf 112160656171140)) (node (lf 69823216705591) (lf 963880279876485192) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711999689) (lf 1130522267282505802) (lf 16711999689) (lf 16711999689)) (lf 3506559)) (node (node (lf 118759605059720) (lf 1035944469373550644) (lf 118759605059720) (lf 118759605059720)) (node (lf 1646665) (lf 1117024657037197418) (lf 1646665) (lf 1646665)) (node (lf 8523817079) (lf 8191327228716233981974) (lf 8523817079) (lf 8523817079)) (lf 7379472334386467536924)) (node (node (lf 125905692565667) (lf 1026920777712959542) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430150867) (lf 134700240994326) (lf 14430150867) (lf 14430150867)) (node (lf 3293455) (lf 1071953475719970864) (lf 3293455) (lf 3293455)) (lf 94561490010152))) (node (node (node (lf 1335443) (lf 1080958476085526572) (lf 1335443) (lf 1335443)) (node (lf 100067571941522) (lf 8412634137495366893632) (lf 100067571941522) (lf 100067571941522)) (node (lf 6376087639) (lf 1130522265135022122) (lf 6376087639) (lf 6376087639)) (lf 3318163)) (node (node (lf 1204243) (lf 1026920777309929524) (lf 1204243) (lf 1204243)) (node (lf 12953518256) (lf 8486484170782192386124) (lf 12953518256) (lf 12953518256)) (node (lf 16175177933) (lf 101164197134344) (lf 16175177933) (lf 16175177933)) (lf 94565113888779)) (node (node (lf 18143888236557) (lf 1117012562409111604) (lf 18143888236557) (lf 18143888236557)) (node (lf 58829979639883) (lf 1130496974085505032) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117028512710705334) (lf 1071941381092065306) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1026906483658752028)) (node (node (lf 126456052375714) (lf 1116998268757737530) (lf 126456052375714) (lf 126456052375714)) (node (lf 1531270608053633044) (lf 1130534358420930582) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3359011) (lf 1071961172301365310) (lf 3359011) (lf 3359011)) (lf 112155286732840))) (node (node (node (lf 13221568645) (lf 1026915279751823404) (lf 13221568645) (lf 13221568645)) (node (lf 135801968320663) (lf 8486466149786613104704) (lf 135801968320663) (lf 135801968320663)) (node (lf 6913040483) (lf 1130534360165761072) (lf 6913040483) (lf 6913040483)) (lf 3391851)) (node (node (lf 10537312403) (lf 900825483422728244) (lf 10537312403) (lf 10537312403)) (node (lf 55530505150469) (lf 8855473099850629562452) (lf 55530505150469) (lf 55530505150469)) (node (lf 1974385) (lf 972878683977744396) (lf 1974385) (lf 1974385)) (lf 8456142859)) (node (node (lf 4228128799) (lf 136347898544180) (lf 4228128799) (lf 4228128799)) (node (lf 1062970472097464516) (lf 1130525561388253192) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1720444884563640414) (lf 1071975465952673824) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1026906483658801180)) (node (node (lf 11544125602) (lf 1035940071326974010) (lf 11544125602) (lf 11544125602)) (node (lf 103367511405016791359471638) (lf 137999849668640) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3178801) (lf 116553870164008))) (node (node (node (lf 9740205152082650513412) (lf 900814491930394668) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11584834533905444192282) (lf 105561572851776) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15369789605) (lf 1130525565012131902) (lf 15369789605) (lf 15369789605)) (lf 3252619)) (node (node (lf 14429905047) (lf 1035937872303685684) (lf 14429905047) (lf 14429905047)) (node (lf 125908377247941) (lf 9150666042126304673878) (lf 125908377247941) (lf 125908377247941)) (node (lf 2007219) (lf 855766396733489174) (lf 2007219) (lf 2007219)) (lf 116555346771979)) (node (node (lf 3422904355) (lf 8486367065097252634678) (lf 3422904355) (lf 3422904355)) (node (lf 925775) (lf 1130534357749841932) (lf 925775) (lf 925775)) (node (lf 3514795) (lf 855785095410728998) (lf 3514795) (lf 3514795)) (lf 7527172387765978988572)) (node (node (lf 1062946280693907596) (lf 117656200593466) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5973385289) (lf 138004682096672) (lf 5973385289) (lf 5973385289)) (lf 3178813) (lf 981896874993221672)))) (node (node (node (node (lf 548869) (lf 131949851967528) (lf 548869) (lf 548869)) (node (lf 11216124835161333628944) (lf 136347898544186) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1558295504352788506) (lf 134701315047462) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375445)) (node (node (lf 647199) (lf 1035922480751755308) (lf 647199) (lf 647199)) (node (lf 11732696719620923932702) (lf 981894678385999944) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 16712081609) (lf 1130525566756962392) (lf 16712081609) (lf 16712081609)) (lf 85765799510027)) (node (node (lf 50031738724379) (lf 116556688949300) (lf 50031738724379) (lf 50031738724379)) (node (lf 5973286983) (lf 1130480481410842632) (lf 5973286983) (lf 5973286983)) (node (lf 8523800679) (lf 84667093221402) (lf 8523800679) (lf 8523800679)) (lf 8486276978811053899804)) (node (node (lf 1026915284114751620) (lf 100064014712886) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698602707) (lf 1130494776001740822) (lf 14698602707) (lf 14698602707)) (node (lf 3162391) (lf 972881985465417790) (lf 3162391) (lf 3162391)) (lf 918828887084204072))) (node (node (node (lf 1089541) (lf 7084369473998944649260) (lf 1089541) (lf 1089541)) (node (lf 30239992635415) (lf 9150503900445091135552) (lf 30239992635415) (lf 30239992635415)) (node (lf 8523603999) (lf 1130507971886301232) (lf 8523603999) (lf 8523603999)) (lf 3514795)) (node (node (lf 3422773267) (lf 105557411708980) (lf 3422773267) (lf 3422773267)) (node (lf 5033746499) (lf 8486529206778466173004) (lf 5033746499) (lf 5033746499)) (node (lf 15906480301) (lf 7969849198544423469064) (lf 15906480301) (lf 15906480301)) (lf 109955995041803)) (node (node (lf 18143888187405) (lf 1080989262411497524) (lf 18143888187405) (lf 18143888187405)) (node (lf 120410282221763) (lf 138001058430984) (lf 120410282221763) (lf 120410282221763)) (node (lf 206716307161176) (lf 882802288551657504) (lf 206716307161176) (lf 206716307161176)) (lf 1116978477548339228)) (node (node (lf 26940786647049) (lf 963880277192015930) (lf 26940786647049) (lf 26940786647049)) (node (lf 9003002018649834406084) (lf 1130496975293464602) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227943) (lf 999906875724578884) (lf 3227943) (lf 3227943)) (lf 125351036878888))) (node (node (node (lf 11074183301) (lf 1116987273641410604) (lf 11074183301) (lf 11074183301)) (node (lf 9076653868811560468630) (lf 963875881829974080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504023779) (lf 16443179078) (lf 15504023779) (lf 15504023779)) (lf 3539307)) (node (node (lf 14295474325) (lf 981890277923356724) (lf 14295474325) (lf 14295474325)) (node (lf 97926681115941660810297348) (lf 9150666041026793046100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132507124990128) (lf 7010501419716539875348) (lf 132507124990128) (lf 132507124990128)) (lf 117653516009483)) (node (node (lf 6375596059) (lf 954863182198292534) (lf 6375596059) (lf 6375596059)) (node (lf 647243) (lf 1130485979237498892) (lf 647243) (lf 647243)) (node (lf 3187075) (lf 7010528450110397169700) (lf 3187075) (lf 3187075)) (lf 1116978477548388380)) (node (node (lf 26941055131661) (lf 112158642372666) (lf 26941055131661) (lf 26941055131661)) (node (lf 999917878962176150) (lf 138000520839200) (lf 999917878962176150) (lf 999917878962176150)) (lf 3309873) (lf 7114014760))) (node (node (node (lf 106507) (lf 8412670155297269645356) (lf 106507) (lf 106507)) (node (lf 483357) (lf 8043699260418551283784) (lf 483357) (lf 483357)) (node (lf 56631493189671) (lf 1103492972534120516) (lf 56631493189671) (lf 56631493189671)) (lf 3449251)) (node (node (lf 12416376981) (lf 109959619084340) (lf 12416376981) (lf 12416376981)) (node (lf 8412670172896167502018) (lf 8855473103149164445786) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2023603) (lf 7010501420816051503126) (lf 2023603) (lf 2023603)) (lf 85765396955164)) (node (node (lf 12013838499) (lf 7822320307239519846454) (lf 12013838499) (lf 12013838499)) (node (lf 7583932433) (lf 1103472078591655956) (lf 7583932433) (lf 7583932433)) (node (lf 3211529) (lf 7969786166841337839658) (lf 3211529) (lf 3211529)) (lf 918820093004709916)) (node (node (lf 1450151) (lf 1080983764853276730) (lf 1450151) (lf 1450151)) (node (lf 119311441764553) (lf 1103478676735262756) (lf 119311441764553) (lf 119311441764553)) (lf 3350935) (lf 963886874261880872)))) (node (node (node (node (lf 548875) (lf 900814488306352172) (lf 548875) (lf 548875)) (node (lf 132504104607917) (lf 8043681241621995257920) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224362949183415074970) (lf 1103503965637296166) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3359063)) (node (node (lf 3288473613) (lf 9150666019036560490540) (lf 3288473613) (lf 3288473613)) (node (lf 4362592305) (lf 1080973869248757832) (lf 4362592305) (lf 4362592305)) (node (lf 136355549855944) (lf 101164196823048) (lf 136355549855944) (lf 136355549855944)) (lf 3489988619)) (node (node (lf 85232590957989897410068490) (lf 117654858416180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4899512329) (lf 1130488177992351752) (lf 4899512329) (lf 4899512329)) (node (lf 7986798647) (lf 7969732114849716273178) (lf 7986798647) (lf 7986798647)) (lf 819740897712701468)) (node (node (lf 30239321546787) (lf 918839882200645690) (lf 30239321546787) (lf 30239321546787)) (node (lf 14698569875) (lf 1130507970141470742) (lf 14698569875) (lf 14698569875)) (node (lf 3293463) (lf 999906881764573252) (lf 3293463) (lf 3293463)) (lf 1026915279751708712))) (node (node (node (lf 4630585349) (lf 8855256905078282829868) (lf 4630585349) (lf 4630585349)) (node (lf 11437512780695877238806) (lf 8412670166292385923136) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827030) (lf 138000521019440) (lf 1827030) (lf 1827030)) (lf 3457381)) (node (node (lf 10403111059) (lf 117653516009524) (lf 10403111059) (lf 10403111059)) (node (lf 1017928978064244931) (lf 8043744303011894837332) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 69826572574823) (lf 972852292208869384) (lf 69826572574823) (lf 69826572574823)) (lf 117653515960331)) (node (node (lf 121506572181645) (lf 1080990361923141684) (lf 121506572181645) (lf 121506572181645)) (node (lf 119860459299010) (lf 1130511267736879112) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056411) (lf 104465953177632) (lf 2056411) (lf 2056411)) (lf 8412535038512355262492)) (node (node (lf 1333091880732491784) (lf 109958276907066) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 9003002018649834291348) (lf 1130511268944838682) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3408169) (lf 1071967769371164742) (lf 3408169) (lf 3408169)) (lf 136347495333928))) (node (node (node (lf 73735) (lf 8412580083304722071596) (lf 73735) (lf 73735)) (node (lf 16711688377) (lf 9150566950839874437184) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 138003608961118) (lf 15504007331) (lf 15504007331)) (lf 3408241)) (node (node (lf 1237015) (lf 1080969471201902644) (lf 1237015) (lf 1237015)) (node (lf 125907571876035) (lf 8855419057754612645974) (lf 125907571876035) (lf 125907571876035)) (node (lf 811091) (lf 7969849205141493235732) (lf 811091) (lf 811091)) (lf 126450682773515)) (node (node (lf 2214846493) (lf 1035927976698921014) (lf 2214846493) (lf 2214846493)) (node (lf 5302214727) (lf 1130494775330652172) (lf 5302214727) (lf 5302214727)) (node (lf 3260675) (lf 972878685588357156) (lf 3260675) (lf 3260675)) (lf 7822284264148849655836)) (node (node (lf 3288702989) (lf 1080980466318344250) (lf 3288702989) (lf 3288702989)) (node (lf 1108007568553951382) (lf 138001863180320) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3473717) (lf 900825483422728232))) (node (node (node (lf 1155085) (lf 8412679162496524402732) (lf 1155085) (lf 1155085)) (node (lf 434221) (lf 7896161336625625464904) (lf 434221) (lf 434221)) (node (lf 13208400238163494748198) (lf 1130534361507938372) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3187075)) (node (node (lf 12416360585) (lf 1026932871938015284) (lf 12416360585) (lf 12416360585)) (node (lf 8412670172895966150788) (lf 1117012562812010586) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859795) (lf 7969786155846221561878) (lf 1859795) (lf 1859795)) (lf 963856087935942684)) (node (node (lf 1351717) (lf 9150485880549023481910) (lf 1351717) (lf 1351717)) (node (lf 1728595) (lf 1103478675661520916) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 1071950177185087530) (lf 3178765) (lf 3178765)) (lf 981870489130188828)) (node (node (lf 1564843) (lf 1080989262411497530) (lf 1564843) (lf 1564843)) (node (lf 16711885015) (lf 134701180829732) (lf 16711885015) (lf 16711885015)) (lf 3162439) (lf 116556688949288)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981879282806980652) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691405347) (lf 8855337980866691924032) (lf 3691405347) (lf 3691405347)) (node (lf 14832804045) (lf 1130500274902138922) (lf 14832804045) (lf 14832804045)) (lf 3391835)) (node (node (lf 139273) (lf 864791188308672564) (lf 139273) (lf 139273)) (node (lf 106115624272048) (lf 1117002667207360584) (lf 106115624272048) (lf 106115624272048)) (node (lf 1630363545429098538) (lf 7010501413119470108680) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 94561490010123)) (node (node (lf 119857237680274) (lf 1026940568519524404) (lf 119857237680274) (lf 119857237680274)) (node (lf 14564270217) (lf 1130493675550572552) (lf 14564270217) (lf 14564270217)) (node (lf 16712130743) (lf 855785094605422618) (lf 16712130743) (lf 16712130743)) (lf 918820090991247388)) (node (node (lf 10847144912192706764806) (lf 1026926274868150330) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 46734814781461) (lf 1130514567211335702) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293467) (lf 1071975470918910040) (lf 3293467) (lf 3293467)) (lf 94566456066088))) (node (node (node (lf 4630814725) (lf 918828887084318764) (lf 4630814725) (lf 4630814725)) (node (lf 101717107859607) (lf 9150539929242110165056) (lf 101717107859607) (lf 101717107859607)) (node (lf 778273) (lf 1130522265537675312) (lf 778273) (lf 778273)) (lf 3408231)) (node (node (lf 1220629) (lf 7114014772) (lf 1220629) (lf 1220629)) (node (lf 46734412161093) (lf 963886876946251860) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438324303) (lf 828752500785184780) (lf 69826438324303) (lf 69826438324303)) (lf 7113965575)) (node (node (lf 990878240020267148) (lf 136347495776308) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5167996941) (lf 1130514566271811592) (lf 5167996941) (lf 5167996941)) (node (lf 2007261) (lf 999903577189629984) (lf 2007261) (lf 2007261)) (lf 918820090991296540)) (node (node (lf 10994520700901422022666) (lf 954875276826345530) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 48934106488855) (lf 1130525562596212762) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244331) (lf 8781650096957661364312) (lf 3244331) (lf 3244331)) (lf 100064014286888))) (node (node (node (lf 1122313) (lf 864785694911365164) (lf 1122313) (lf 1122313)) (node (lf 3959840811) (lf 9150620994035402981440) (lf 3959840811) (lf 3959840811)) (node (lf 1603336999258325028) (lf 134702925660222) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359091)) (node (node (lf 10256777044239291965446) (lf 954873077803057204) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 125907840344261) (lf 8855464093750886432854) (lf 125907840344261) (lf 125907840344261)) (node (lf 2023669) (lf 693636808134836246) (lf 2023669) (lf 2023669)) (lf 8456192011)) (node (node (lf 1335331) (lf 7527136373262611120182) (lf 1335331) (lf 1335331)) (node (lf 7449731143) (lf 1130514566540247052) (lf 7449731143) (lf 7449731143)) (node (lf 3350935) (lf 7969903257133114802212) (lf 3350935) (lf 3350935)) (lf 864776897476165660)) (node (node (lf 95119232770189) (lf 1035945568885194810) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882133) (lf 134704670638112) (lf 66526426882133) (lf 66526426882133)) (lf 3408183) (lf 105560230330408))) (node (node (node (lf 95118293049477) (lf 9150566939844758159404) (lf 95118293049477) (lf 95118293049477)) (node (lf 1564735) (lf 9150539933640156676168) (lf 1564735) (lf 1564735)) (node (lf 16711999717) (lf 134705073340486) (lf 16711999717) (lf 16711999717)) (lf 3383707)) (node (node (lf 101165137297544) (lf 1117004865827602484) (lf 101165137297544) (lf 101165137297544)) (node (lf 98530627489893313900199942) (lf 1117019159479009382) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040053) (lf 1071957876451164182) (lf 2040053) (lf 2040053)) (lf 774704901304713244)) (node (node (lf 55528894308389) (lf 9150539923744552026166) (lf 55528894308389) (lf 55528894308389)) (node (lf 5704933395) (lf 1130514567077117972) (lf 5704933395) (lf 5704933395)) (node (lf 3162383) (lf 7969849220534656024624) (lf 3162383) (lf 3162383)) (lf 1035913684658733084)) (node (node (lf 1958079) (lf 1080990361923141690) (lf 1958079) (lf 1958079)) (node (lf 16711885001) (lf 1103512761596231716) (lf 16711885001) (lf 16711885001)) (lf 3293511) (lf 117656200593448))))) (node (node (node (node (node (lf 90117) (lf 131948912394280) (lf 90117) (lf 90117)) (node (lf 11215908654132547092496) (lf 8456585274) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1558297154224275530) (lf 1103486373450989606) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490125)) (node (node (lf 112161729912964) (lf 1035922479409578028) (lf 112161729912964) (lf 112161729912964)) (node (lf 69823216705567) (lf 8486484168583169130568) (lf 69823216705567) (lf 69823216705567)) (node (lf 16712081637) (lf 1130525565817438282) (lf 16712081637) (lf 16712081637)) (lf 3539327)) (node (node (lf 118759605043336) (lf 116555346772020) (lf 118759605043336) (lf 118759605043336)) (node (lf 4899528773) (lf 136347898544234) (lf 4899528773) (lf 4899528773)) (node (lf 8121147495) (lf 8781623039076013375510) (lf 8121147495) (lf 8121147495)) (lf 7527046286976412385308)) (node (node (lf 125905692565637) (lf 8855464076158700388406) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698586323) (lf 137998775877654) (lf 14698586323) (lf 14698586323)) (node (lf 3326223) (lf 8781623053369664536624) (lf 3326223) (lf 3326223)) (lf 94561892663336))) (node (node (node (lf 1597587) (lf 1116987273641361452) (lf 1597587) (lf 1597587)) (node (lf 3557072917) (lf 8486421113790339317824) (lf 3557072917) (lf 3557072917)) (node (lf 8523604059) (lf 1130525563669954602) (lf 8523604059) (lf 8523604059)) (lf 3408225)) (node (node (lf 1543675923) (lf 100062672109620) (lf 1543675923) (lf 1543675923)) (node (lf 1597507) (lf 981896876067078220) (lf 1597507) (lf 1597507)) (node (lf 16175177901) (lf 972878683709308936) (lf 16175177901) (lf 16175177901)) (lf 3892740107)) (node (node (lf 2214830107) (lf 119855223881780) (lf 2214830107) (lf 2214830107)) (node (lf 99739700883462732043010058) (lf 1103478674856214536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2039929) (lf 765702099425329184) (lf 2039929) (lf 2039929)) (lf 1035913683047710748)) (node (node (lf 26940786663461) (lf 105561572507706) (lf 26940786663461) (lf 26940786663461)) (node (lf 1531272257522401300) (lf 137999044313114) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195173) (lf 8191327250706466537534) (lf 3195173) (lf 3195173)) (lf 116553870114856))) (node (node (node (lf 10000375941) (lf 1035922479140782124) (lf 10000375941) (lf 10000375941)) (node (lf 9076653869361651925158) (lf 963875880487796800) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181475939) (lf 134702926594110) (lf 7181475939) (lf 7181475939)) (lf 3441003)) (node (node (lf 14295408787) (lf 918839882200645684) (lf 14295408787) (lf 14295408787)) (node (lf 55531042021381) (lf 1035944470984310868) (lf 55531042021381) (lf 55531042021381)) (node (lf 7584210993) (lf 999900281742016524) (lf 7584210993) (lf 7584210993)) (lf 105557411708939)) (node (node (lf 6375612447) (lf 864791188308705334) (lf 6375612447) (lf 6375612447)) (node (lf 1062970472097464460) (lf 1103512759717183496) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1720444884563640382) (lf 1071978764487606304) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1035913683047759900)) (node (node (lf 1417261) (lf 112157300195386) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215052822) (lf 134701583253536) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3211569) (lf 119852807700520))) (node (node (node (lf 9740205152083120300038) (lf 8412634126500250615852) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 532539) (lf 1080969472141819968) (lf 532539) (lf 532539)) (node (lf 15369543845) (lf 1130534361105285182) (lf 15369543845) (lf 15369543845)) (lf 3375481)) (node (node (lf 118209782145171) (lf 109958276907060) (lf 118209782145171) (lf 118209782145171)) (node (lf 117111747289221) (lf 1080981566769725526) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056439) (lf 972859988789952534) (lf 2056439) (lf 2056439)) (lf 1035945568885194763)) (node (node (lf 87650737709102135901454371) (lf 864791191127326774) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 630857) (lf 1130485979774369812) (lf 630857) (lf 630857)) (node (lf 3547567) (lf 972878685722574886) (lf 3547567) (lf 3547567)) (lf 8486403079600620503068)) (node (node (lf 1062944631225090188) (lf 1026940568519524410) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8120901717) (lf 1103473179177041956) (lf 8120901717) (lf 8120901717)) (lf 3244351) (lf 112157300195368)))) (node (node (node (node (lf 286727) (lf 819749693805723692) (lf 286727) (lf 286727)) (node (lf 12953460909) (lf 7527172407557188288576) (lf 12953460909) (lf 12953460909)) (node (lf 122610245001371) (lf 137999849930790) (lf 122610245001371) (lf 122610245001371)) (lf 3391829)) (node (node (lf 9961593097067841011718) (lf 1080958476085968940) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 11732696719070832541726) (lf 1035937872572366920) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 136355549855972) (lf 1103512765085892696) (lf 136355549855972) (lf 136355549855972)) (lf 864776894657298439)) (node (node (lf 50031738740763) (lf 981902372551442484) (lf 50031738740763) (lf 50031738740763)) (node (lf 4899528713) (lf 1130484879457419272) (lf 4899528713) (lf 4899528713)) (node (lf 8523800663) (lf 1071941381091754010) (lf 8523800663) (lf 8523800663)) (lf 774704904928591900)) (node (node (lf 125355399856260) (lf 1080963974583681078) (lf 125355399856260) (lf 125355399856260)) (node (lf 14430134467) (lf 1130496975025029142) (lf 14430134467) (lf 14430134467)) (node (lf 3211543) (lf 1071961177267748926) (lf 3211543) (lf 3211543)) (lf 954857684640038952))) (node (node (node (lf 872488965) (lf 7379517379178834346028) (lf 872488965) (lf 872488965)) (node (lf 34638307581975) (lf 918839885556187200) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451415) (lf 1103489672657010736) (lf 69825364451415) (lf 69825364451415)) (lf 3375461)) (node (node (lf 5570256915) (lf 109955995090996) (lf 5570256915) (lf 5570256915)) (node (lf 13624713411) (lf 1080976068272013388) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 882780298453483528) (lf 1957999) (lf 1957999)) (lf 112155286732807)) (node (node (lf 2214830101) (lf 1117018059967332404) (lf 2214830101) (lf 2214830101)) (node (lf 119860459299010) (lf 1103486371437723656) (lf 119860459299010) (lf 119860459299010)) (node (lf 25233924184) (lf 96761721258016) (lf 25233924184) (lf 25233924184)) (lf 85770363109404)) (node (node (lf 1333091880732508196) (lf 981894675969933370) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 9003002018649834406036) (lf 1130500273828397082) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260711) (lf 1071964470836248644) (lf 3260711) (lf 3260711)) (lf 126450682724392))) (node (node (node (lf 13221666949) (lf 94566456180780) (lf 13221666949) (lf 13221666949)) (node (lf 12953526455) (lf 8412697187890150195264) (lf 12953526455) (lf 12953526455)) (node (lf 15369789635) (lf 138002266783818) (lf 15369789635) (lf 15369789635)) (lf 3244399)) (node (node (lf 14295408773) (lf 1026926274868150324) (lf 14295408773) (lf 14295408773)) (node (lf 97926681115943860034904068) (lf 1080980467258097748) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 974947) (lf 7969732111551181389844) (lf 974947) (lf 974947)) (lf 119852807700491)) (node (node (lf 4228112407) (lf 963870381587251254) (lf 4228112407) (lf 4228112407)) (node (lf 647239) (lf 1130488178260787212) (lf 647239) (lf 647239)) (node (lf 3195139) (lf 7969759141945038684196) (lf 3195139) (lf 3195139)) (lf 85770363158556)) (node (node (lf 3020251173) (lf 963886874261880890) (lf 3020251173) (lf 3020251173)) (node (lf 9076798002144061571222) (lf 16443179040) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326257) (lf 131948912001064))) (node (node (node (lf 221195) (lf 8486457131592242069548) (lf 221195) (lf 221195)) (node (lf 532533) (lf 8486421118188385828936) (lf 532533) (lf 532533)) (node (lf 61029808136231) (lf 1130522266879852612) (lf 61029808136231) (lf 61029808136231)) (lf 3473785)) (node (node (lf 12416376969) (lf 954875276826345524) (lf 12416376969) (lf 12416376969)) (node (lf 7822338331541218279556) (lf 1035947769519194202) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2056419) (lf 7453250300183650320406) (lf 2056419) (lf 2056419)) (lf 85765799608348)) (node (node (lf 15235063971) (lf 8043681236124437119030) (lf 15235063971) (lf 15235063971)) (node (lf 925769) (lf 1103473178103300116) (lf 925769) (lf 925769)) (node (lf 3227913) (lf 7453340383171314171946) (lf 3227913) (lf 3227913)) (lf 9150503880653881835548)) (node (node (lf 1564849) (lf 1117012562409111610) (lf 1564849) (lf 1564849)) (node (lf 136903762043093) (lf 134702523777060) (lf 136903762043093) (lf 136903762043093)) (lf 3547567) (lf 1026937269984591912)))) (node (node (node (node (lf 286739) (lf 918828887084269612) (lf 286739) (lf 286739)) (node (lf 1466419) (lf 8412616123096857378880) (lf 1466419) (lf 1466419)) (node (lf 14832853205) (lf 1130525563401519142) (lf 14832853205) (lf 14832853205)) (lf 3424599)) (node (node (lf 139277) (lf 1080958477025542188) (lf 139277) (lf 139277)) (node (lf 4362592289) (lf 109959619362888) (lf 4362592289) (lf 4362592289)) (node (lf 136355549839560) (lf 74771488571400) (lf 136355549839560) (lf 136355549839560)) (lf 112155286634503)) (node (node (lf 120407060603027) (lf 1080981565829988404) (lf 120407060603027) (lf 120407060603027)) (node (lf 5973286921) (lf 134699301470216) (lf 5973286921) (lf 5973286921)) (node (lf 7986667575) (lf 7969759136447480545306) (lf 7986667575) (lf 7986667575)) (lf 85765799706652)) (node (node (lf 56628540153895) (lf 954868679756480570) (lf 56628540153895) (lf 56628540153895)) (node (lf 8043744303020015894674) (lf 1103489670912180246) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326231) (lf 118759604551750) (lf 3326231) (lf 3326231)) (lf 94565113888808))) (node (node (node (lf 2483134469) (lf 819749698637578284) (lf 2483134469) (lf 2483134469)) (node (lf 101717107957927) (lf 8486457142587358347328) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967062742) (lf 1103492971191943216) (lf 14967062742) (lf 14967062742)) (lf 3506533)) (node (node (lf 12013723795) (lf 119852807700532) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 8412679184486756958292) (lf 1613893) (lf 1613893)) (node (lf 69826572574799) (lf 999873890375745544) (lf 69826572574799) (lf 69826572574799)) (lf 119852807651339)) (node (node (lf 86321998758028) (lf 1117019159478976564) (lf 86321998758028) (lf 86321998758028)) (node (lf 14631395522) (lf 134699301781512) (lf 14631395522) (lf 14631395522)) (node (lf 2056429) (lf 12348604448) (lf 2056429) (lf 2056429)) (lf 819740902544556060)) (node (node (lf 1400875) (lf 1080973869248479290) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 137999044624410) (lf 1761367) (lf 1761367)) (node (lf 3457321) (lf 999917870841004102) (lf 3457321) (lf 3457321)) (lf 8456142888))) (node (node (node (lf 188423) (lf 864785693569187884) (lf 188423) (lf 188423)) (node (lf 136352328261814) (lf 981890280339488832) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876069) (lf 138004682702958) (lf 1876069) (lf 1876069)) (lf 3441009)) (node (node (lf 10256632915856606773254) (lf 1116998268757737524) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125907840311491) (lf 9150566962934502342742) (lf 125907840311491) (lf 125907840311491)) (node (lf 811059) (lf 8781505944386189901844) (lf 811059) (lf 811059)) (lf 7114014731)) (node (node (lf 2214830097) (lf 100062672142390) (lf 2214830097) (lf 2214830097)) (node (lf 6375989323) (lf 1103478675124649996) (lf 6375989323) (lf 6375989323)) (node (lf 3285391) (lf 999900283352629284) (lf 3285391) (lf 3285391)) (lf 8043645193033766928412)) (node (node (lf 3020201997) (lf 1117009263874179130) (lf 3020201997) (lf 3020201997)) (node (lf 1777753) (lf 16442245152) (lf 1777753) (lf 1777753)) (lf 3506485) (lf 918839882200645672))) (node (node (node (lf 42334217805837) (lf 963864886713696300) (lf 42334217805837) (lf 42334217805837)) (node (lf 434205) (lf 8486457146985404858440) (lf 434205) (lf 434205)) (node (lf 16040911015) (lf 134703730999366) (lf 16040911015) (lf 16040911015)) (lf 3219847)) (node (node (lf 14563844233) (lf 1035940071326974004) (lf 14563844233) (lf 14563844233)) (node (lf 8412670172896167501956) (lf 1035953265735155812) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859763) (lf 8191147084731138834454) (lf 1859763) (lf 1859763)) (lf 1026906483658653724)) (node (node (lf 55528088969251) (lf 918834386655871030) (lf 55528088969251) (lf 55528088969251)) (node (lf 5839167571) (lf 1130500273425743892) (lf 5839167571) (lf 5839167571)) (node (lf 3195149) (lf 8781623050071129653290) (lf 3195149) (lf 3195149)) (lf 8855464061865049227292)) (node (node (lf 1958059) (lf 1117018059967332410) (lf 1958059) (lf 1958059)) (node (lf 136903762026697) (lf 1103500666968145956) (lf 136903762026697) (lf 136903762026697)) (lf 3211591) (lf 1026938369496236072)))) (node (node (node (node (lf 1204357) (lf 1026915279751774252) (lf 1204357) (lf 1204357)) (node (lf 3691405331) (lf 9150485886046581620800) (lf 3691405331) (lf 3691405331)) (node (lf 14832803997) (lf 1130507971483648042) (lf 14832803997) (lf 14832803997)) (lf 3440987)) (node (node (lf 3288604689) (lf 900819985864507444) (lf 3288604689) (lf 3288604689)) (node (lf 106115624272048) (lf 8486457149184428113996) (lf 106115624272048) (lf 106115624272048)) (node (lf 1630363545428901930) (lf 7969759126551875895304) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 94561892663307)) (node (node (lf 14631002258) (lf 1035947767908483124) (lf 14631002258) (lf 14631002258)) (node (lf 118760746287240) (lf 1103473177297993736) (lf 118760746287240) (lf 118760746287240)) (node (lf 16577781975) (lf 972878684917268506) (lf 16577781975) (lf 16577781975)) (lf 954848888547082268)) (node (node (lf 10847144912192639614982) (lf 1035933474257109050) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933972254741) (lf 1130522263792844822) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178785) (lf 1071978769453793374) (lf 3178785) (lf 3178785)) (lf 3892740136))) (node (node (node (lf 9463472261) (lf 954857684640153644) (lf 9463472261) (lf 9463472261)) (node (lf 135802102669479) (lf 954868682575216704) (lf 135802102669479) (lf 135802102669479)) (node (lf 729121) (lf 1103503966308384816) (lf 729121) (lf 729121)) (lf 3424615)) (node (node (lf 46732801187861) (lf 131948912001076) (lf 46732801187861) (lf 46732801187861)) (node (lf 55530505183301) (lf 981901274113589332) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826438291535) (lf 7969732107153134878732) (lf 69826438291535) (lf 69826438291535)) (lf 7113965579)) (node (node (lf 120956816359564) (lf 8456585268) (lf 120956816359564) (lf 120956816359564)) (node (lf 5167947789) (lf 1103500665089097736) (lf 5167947789) (lf 5167947789)) (node (lf 1941725) (lf 972885277557686304) (lf 1941725) (lf 1941725)) (lf 954848888547131420)) (node (node (lf 10994736873683535806474) (lf 963882476215304250) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 52232641372183) (lf 1130534358689366042) (lf 52232641372183) (lf 52232641372183)) (lf 3260715) (lf 105557411708968))) (node (node (node (lf 9740061023700435124228) (lf 7896107278036934131756) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3959775259) (lf 1035933475868033088) (lf 3959775259) (lf 3959775259)) (node (lf 1603336999258325028) (lf 138001460543550) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391859)) (node (node (lf 84023517546408279781031942) (lf 963880277192015924) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125908377215173) (lf 9150611998930776129622) (lf 125908377215173) (lf 125908377215173)) (node (lf 2056437) (lf 7010456384819777716246) (lf 2056437) (lf 2056437)) (lf 1026932871938015243)) (node (node (lf 2617548835) (lf 7896071254737473241142) (lf 2617548835) (lf 2617548835)) (node (lf 7449862223) (lf 1103500665357533196) (lf 7449862223) (lf 7449862223)) (node (lf 3416479) (lf 8781623046772594769956) (lf 3416479) (lf 3416479)) (lf 8855301932278463594524)) (node (node (lf 97318390243469) (lf 117654858416186) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973401673) (lf 138003205521440) (lf 5973401673) (lf 5973401673)) (lf 3424567) (lf 105561572507688))) (node (node (node (lf 112710479093893) (lf 981879285223211052) (lf 112710479093893) (lf 112710479093893)) (node (lf 35738356244535) (lf 954873080621727816) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023753) (lf 138003608223814) (lf 15504023753) (lf 15504023753)) (lf 3408255)) (node (node (lf 118757323341960) (lf 112158642372660) (lf 118757323341960) (lf 118757323341960)) (node (lf 98531217785703672605851654) (lf 9150666050922397696102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007269) (lf 7969849206241004863510) (lf 2007269) (lf 2007269)) (lf 6715389547731715719196)) (node (node (lf 55528894341157) (lf 954863185017077814) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107619411) (lf 1103500665894404116) (lf 6107619411) (lf 6107619411)) (node (lf 3211535) (lf 7969876242132420296752) (lf 3211535) (lf 3211535)) (lf 1080949679992946716)) (node (node (lf 1450033) (lf 1117019159478976570) (lf 1450033) (lf 1450033)) (node (lf 1117012018962530504) (lf 1130534359360454692) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3342663) (lf 1080983764853276712))))) (node (node (node (node (node (lf 155653) (lf 136347495776296) (lf 155653) (lf 155653)) (node (lf 11216124826914660876304) (lf 1117024657037197370) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1558297154224275482) (lf 1130507971215212582) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178833)) (node (node (lf 918828892453707908) (lf 8855473077860397006892) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 69823216672799) (lf 981894677043822664) (lf 69823216672799) (lf 69823216672799)) (node (lf 16175112393) (lf 1130534361910591562) (lf 16175112393) (lf 16175112393)) (lf 85765396856839)) (node (node (lf 1269787) (lf 1080980466318344244) (lf 1269787) (lf 1269787)) (node (lf 48933166964805) (lf 1117024657439916144) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121147479) (lf 8781650060673777647638) (lf 8121147479) (lf 8121147479)) (lf 7822194192156302082076)) (node (node (lf 94569074278532) (lf 1026920779055136822) (lf 94569074278532) (lf 94569074278532)) (node (lf 14295916739) (lf 1103472078725873686) (lf 14295916739) (lf 14295916739)) (node (lf 3227925) (lf 882809992917844030) (lf 3227925) (lf 3227925)) (lf 864785690750451752))) (node (node (node (lf 1597603) (lf 94566456131628) (lf 1597603) (lf 1597603)) (node (lf 1387137825643986964) (lf 918839884214009920) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8523604055) (lf 1130534359763107882) (lf 8523604055) (lf 8523604055)) (lf 3440993)) (node (node (lf 1812111379) (lf 1080963973643681844) (lf 1812111379) (lf 1812111379)) (node (lf 4765294659) (lf 8855419052257054507084) (lf 4765294659) (lf 4765294659)) (node (lf 15906676941) (lf 999900281473581064) (lf 15906676941) (lf 15906676941)) (lf 105557411659783)) (node (node (lf 15944730714125) (lf 1035953265466703924) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291179273090748661770) (lf 1130500272620437512) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 206716307161176) (lf 855774093314916384) (lf 206716307161176) (lf 206716307161176)) (lf 85769020932124)) (node (node (lf 22542605918217) (lf 918844280247222330) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311307530389) (lf 1130493676758532122) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227941) (lf 8781623061066245931070) (lf 3227941) (lf 3227941)) (lf 117653515960360))) (node (node (node (lf 11074117765) (lf 94565114003500) (lf 11074117765) (lf 11074117765)) (node (lf 9076653869361651925142) (lf 8855401031261475225664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6778806339) (lf 138001461477438) (lf 6778806339) (lf 6778806339)) (lf 3457387)) (node (node (lf 117108525670547) (lf 954868679756480564) (lf 117108525670547) (lf 117108525670547)) (node (lf 97926090784102505085681668) (lf 1080980466318524500) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 202317723713584) (lf 999880487445200916) (lf 202317723713584) (lf 202317723713584)) (lf 109955995090955)) (node (node (lf 2080595991) (lf 900819985864540214) (lf 2080595991) (lf 2080595991)) (node (lf 8707854107422429315212) (lf 1130534357481406472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1720444884563509310) (lf 6272640672762163413028) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 85769020981276)) (node (node (lf 26941055131685) (lf 1080976068271767610) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610110881943) (lf 138000118136864) (lf 122610110881943) (lf 122610110881943)) (lf 3244337) (lf 125351036928040))) (node (node (node (lf 13490004101) (lf 9150503889449974857772) (lf 13490004101) (lf 13490004101)) (node (lf 483381) (lf 1116998269160849472) (lf 483381) (lf 483381)) (node (lf 9003074083391570215076) (lf 134703328313412) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408249)) (node (node (lf 117659959222418) (lf 1080973869248479284) (lf 117659959222418) (lf 117659959222418)) (node (lf 125907840311429) (lf 1117010363788755030) (lf 125907840311429) (lf 125907840311429)) (node (lf 2023651) (lf 999881586956828694) (lf 2023651) (lf 2023651)) (lf 126452293746699)) (node (node (lf 11208532131) (lf 9150449851752004452406) (lf 11208532131) (lf 11208532131)) (node (lf 7583932489) (lf 1130488178797658132) (lf 7583932489) (lf 7583932489)) (node (lf 3383707) (lf 7969849215037097885734) (lf 3383707) (lf 3383707)) (lf 8412634117704157593628)) (node (node (lf 1062946280693858444) (lf 1035947767908483130) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426865737) (lf 1130494776941264932) (lf 66526426865737) (lf 66526426865737)) (lf 3277119) (lf 1080976068271767592)))) (node (node (node (node (lf 155659) (lf 94561892728876) (lf 155659) (lf 155659)) (node (lf 16174686381) (lf 7822320312737077985344) (lf 16174686381) (lf 16174686381)) (node (lf 9224371956933029675210) (lf 1103492970520854566) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3424597)) (node (node (lf 1140957193) (lf 1116987273641803820) (lf 1140957193) (lf 1140957193)) (node (lf 12886466742) (lf 8855473093253559795784) (lf 12886466742) (lf 12886466742)) (node (lf 131956832239816) (lf 1130534362850115672) (lf 131956832239816) (lf 131956832239816)) (lf 94560953106439)) (node (node (lf 85231410240267290920763402) (lf 1026938369496236084) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 48933166964745) (lf 1103464381204840456) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523800631) (lf 6272631660065350516762) (lf 8523800631) (lf 8523800631)) (lf 8855211860285916020764)) (node (node (lf 125355869642884) (lf 1116992771602710582) (lf 125355869642884) (lf 125355869642884)) (node (lf 14430134419) (lf 1130500273559961622) (lf 14430134419) (lf 14430134419)) (node (lf 3227927) (lf 107764488126532) (lf 3227927) (lf 3227927)) (lf 963864884028997672))) (node (node (node (lf 1409359877) (lf 8486322023603420708908) (lf 1409359877) (lf 1409359877)) (node (lf 11437512784544503578662) (lf 7896161332227578953792) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967062742) (lf 1130511270421233712) (lf 14967062742) (lf 14967062742)) (lf 3391845)) (node (node (lf 10403094675) (lf 112155286782004) (lf 10403094675) (lf 10403094675)) (node (lf 14161633475) (lf 9150666036628746534988) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929895) (lf 7969876220142187741192) (lf 62129856929895) (lf 62129856929895)) (lf 112155286732811)) (node (node (lf 86322065875085) (lf 125352782102580) (lf 86322065875085) (lf 86322065875085)) (node (lf 13691871426) (lf 1130507969201946632) (lf 13691871426) (lf 13691871426)) (node (lf 16711884985) (lf 972874282441244704) (lf 16711884985) (lf 16711884985)) (lf 819740897981153308)) (node (node (lf 1333088032240467976) (lf 1026930672914726970) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 9002984002601856041108) (lf 138001058578458) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3309863) (lf 8191327254005001420868) (lf 3309863) (lf 3309863)) (lf 7113965608))) (node (node (node (lf 13221798021) (lf 7379562415175108132908) (lf 13221798021) (lf 13221798021)) (node (lf 136902151184567) (lf 8486484164185122619456) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789603) (lf 134704671424600) (lf 15369789603) (lf 15369789603)) (lf 3285391)) (node (node (lf 117108525670533) (lf 1035933474257109044) (lf 117108525670533) (lf 117108525670533)) (node (lf 112713432342723) (lf 1117009264277127252) (lf 112713432342723) (lf 112713432342723)) (node (lf 974931) (lf 7969759133148945661972) (lf 974931) (lf 974931)) (lf 125351036928007)) (node (node (lf 6375596055) (lf 981884780365168694) (lf 6375596055) (lf 6375596055)) (node (lf 778319) (lf 137998104789004) (lf 778319) (lf 778319)) (node (lf 3227907) (lf 828759099465662500) (lf 3227907) (lf 3227907)) (lf 7379562406379015110684)) (node (node (lf 3288703013) (lf 1035944469373550650) (lf 3288703013) (lf 3288703013)) (node (lf 1108004270019068054) (lf 138001460477984) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3375413) (lf 136347495383080))) (node (node (node (lf 352267) (lf 9150539918246993887276) (lf 352267) (lf 352267)) (node (lf 532525) (lf 918844282260521032) (lf 532525) (lf 532525)) (node (lf 13208400242012121219142) (lf 1130525565414785092) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506553)) (node (node (lf 14563860617) (lf 963882476215304244) (lf 14563860617) (lf 14563860617)) (node (lf 8412634141899923931268) (lf 1080983764853407834) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056403) (lf 7969759134248457289750) (lf 2056403) (lf 2056403)) (lf 864776894657396764)) (node (node (lf 12013854883) (lf 8486403093894271664182) (lf 12013854883) (lf 12013854883)) (node (lf 925713) (lf 1130494775867523092) (lf 925713) (lf 925713)) (node (lf 3293449) (lf 8781505956480817807402) (lf 3293449) (lf 3293449)) (lf 8043744272225569259548)) (node (node (lf 1958065) (lf 119855223881786) (lf 1958065) (lf 1958065)) (node (lf 14564384981) (lf 1103486373316771876) (lf 14564384981) (lf 14564384981)) (lf 3195205) (lf 116555346772008)))) (node (node (node (node (lf 548883) (lf 954857684640104492) (lf 548883) (lf 548883)) (node (lf 3691421747) (lf 8486403099391829803072) (lf 3691421747) (lf 3691421747)) (node (lf 14832853197) (lf 1130534359494672422) (lf 14832853197) (lf 14832853197)) (lf 3490135)) (node (node (lf 2214731785) (lf 1116987274044571692) (lf 2214731785) (lf 2214731785)) (node (lf 35738356162593) (lf 9150666034429723279432) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030076604459) (lf 972852292208558088) (lf 61030076604459) (lf 61030076604459)) (lf 112155286634507)) (node (node (lf 10470252690) (lf 1117010363385823284) (lf 10470252690) (lf 10470252690)) (node (lf 14564270277) (lf 137997836353544) (lf 14564270277) (lf 14564270277)) (node (lf 16712130791) (lf 8191120065332397817882) (lf 16712130791) (lf 16712130791)) (lf 864776894657495068)) (node (node (lf 10846928731713944436742) (lf 963875879145439290) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1744981) (lf 134700241305622) (lf 1744981) (lf 1744981)) (node (lf 3195163) (lf 122058139484230) (lf 3195163) (lf 3195163)) (lf 1080958476085461032))) (node (node (node (lf 4630618117) (lf 864785690750566444) (lf 4630618117) (lf 4630618117)) (node (lf 105015777091751) (lf 954868681233039424) (lf 105015777091751) (lf 105015777091751)) (node (lf 778329) (lf 1130514568956166192) (lf 778329) (lf 778329)) (lf 3539301)) (node (node (lf 12013756563) (lf 125351036928052) (lf 12013756563) (lf 12013756563)) (node (lf 55530505150531) (lf 8855401042256591503444) (lf 55530505150531) (lf 55530505150531)) (node (lf 69826438324327) (lf 8191327221019652587528) (lf 69826438324327) (lf 69826438324327)) (lf 125351036878859)) (node (node (lf 120956816408724) (lf 126452293746740) (lf 120956816408724) (lf 120956816408724)) (node (lf 1679437) (lf 137997836664840) (lf 1679437) (lf 1679437)) (node (lf 2056413) (lf 118759604551712) (lf 2056413) (lf 2056413)) (lf 864776894657544220)) (node (node (lf 58827831877675) (lf 1117002666804314170) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232775721031) (lf 1130514567479771162) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162411) (lf 1071975465952673862) (lf 3162411) (lf 3162411)) (lf 100059450884136))) (node (node (node (lf 319495) (lf 8855301941074556616748) (lf 319495) (lf 319495)) (node (lf 4228341803) (lf 1026926276613275712) (lf 4228341803) (lf 4228341803)) (node (lf 195719848542276) (lf 1103489673596534846) (lf 195719848542276) (lf 195719848542276)) (lf 3457393)) (node (node (lf 10256777031044682629126) (lf 105561572507700) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125908377182403) (lf 981902374967394390) (lf 125908377182403) (lf 125908377182403)) (node (lf 679987) (lf 1071938082557181972) (lf 679987) (lf 679987)) (lf 131948912001035)) (node (node (lf 4362346525) (lf 1080963973643714614) (lf 4362346525) (lf 4362346525)) (node (lf 7449731147) (lf 1130500272888872972) (lf 7449731147) (lf 7449731147)) (node (lf 3318163) (lf 7453340379872779288612) (lf 3318163) (lf 3318163)) (lf 8412580074508629049372)) (node (node (lf 11068262641749675245580) (lf 116556688949306) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5973401685) (lf 16844898336) (lf 5973401685) (lf 5973401685)) (lf 3522869) (lf 954868679756480552))) (node (node (node (lf 80999653353768227677749252) (lf 8486484153190006341676) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 368669) (lf 954873079279550536) (lf 368669) (lf 368669)) (node (lf 1108016365720846502) (lf 138002265882694) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3416479)) (node (node (lf 14564139157) (lf 112157300195380) (lf 14564139157) (lf 14564139157)) (node (lf 56630687899719) (lf 8855473108646722584676) (lf 56630687899719) (lf 56630687899719)) (node (lf 1728691) (lf 855785094336987158) (lf 1728691) (lf 1728691)) (lf 85769020833820)) (node (node (lf 29140078370853) (lf 918834387998048310) (lf 29140078370853) (lf 29140078370853)) (node (lf 6107603027) (lf 1130507970007253012) (lf 6107603027) (lf 6107603027)) (node (lf 3244301) (lf 855785096081817648) (lf 3244301) (lf 3244301)) (lf 1026906485403975708)) (node (node (lf 1564839) (lf 125352782102586) (lf 1564839) (lf 1564839)) (node (lf 14564368585) (lf 1103503965503078436) (lf 14564368585) (lf 14564368585)) (lf 3227975) (lf 117654858416168)))) (node (node (node (node (lf 1335429) (lf 1035922479140732972) (lf 1335429) (lf 1335429)) (node (lf 12282388643) (lf 900825487046672448) (lf 12282388643) (lf 12282388643)) (node (lf 14832738461) (lf 138000118366250) (lf 14832738461) (lf 14832738461)) (lf 3473755)) (node (node (lf 270353) (lf 918834384642424884) (lf 270353) (lf 270353)) (node (lf 12953567416) (lf 954875278302806092) (lf 12953567416) (lf 12953567416)) (node (lf 1630361895557480490) (lf 855785093397463048) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 918828887084204043)) (node (node (lf 1286173) (lf 119853881704500) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 1130494775062216712) (lf 1663051) (lf 1663051)) (node (lf 16577781943) (lf 7969849208440028119066) (lf 16577781943) (lf 16577781943)) (lf 963856087936040988)) (node (node (lf 127005875298467) (lf 105560230330426) (lf 127005875298467) (lf 127005875298467)) (node (lf 1531272257522516036) (lf 1103503964563554326) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244321) (lf 8781532989073698357310) (lf 3244321) (lf 3244321)) (lf 105557411659816))) (node (node (node (lf 10000343173) (lf 963864884029112364) (lf 10000343173) (lf 10000343173)) (node (lf 100617327796375) (lf 8043744292016778559552) (lf 100617327796375) (lf 100617327796375)) (node (lf 193520355442720) (lf 1130525564072607792) (lf 193520355442720) (lf 193520355442720)) (lf 3457383)) (node (node (lf 46732801122309) (lf 136347495383092) (lf 46732801122309) (lf 46732801122309)) (node (lf 55531042054213) (lf 9150611997831264501844) (lf 55531042054213) (lf 55531042054213)) (node (lf 13503521126143666995278) (lf 882806691430170636) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 131948911951883)) (node (node (lf 2214846491) (lf 1117024657037197364) (lf 2214846491) (lf 2214846491)) (node (lf 1495237412451287052) (lf 1130522262853320712) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 137455329968348) (lf 999906875724562464) (lf 137455329968348) (lf 137455329968348)) (lf 963856087936090140)) (node (node (lf 10994736881380117200906) (lf 981896874993221690) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 103367511432038939215151174) (lf 134701180551200) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3309867) (lf 109955995090984))) (node (node (node (lf 9740205138888510980100) (lf 8412616112101741101100) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34638576115755) (lf 1080969471202246720) (lf 34638576115755) (lf 34638576115755)) (node (lf 195719848296484) (lf 1130514569895690302) (lf 195719848296484) (lf 195719848296484)) (lf 3424627)) (node (node (lf 12282159251) (lf 981894675969933364) (lf 12282159251) (lf 12282159251)) (node (lf 117111478853765) (lf 1035945570495938646) (lf 117111478853765) (lf 117111478853765)) (node (lf 2007267) (lf 8191048005539336503318) (lf 2007267) (lf 2007267)) (lf 112157300195339)) (node (node (lf 2885984291) (lf 8043645207327418089526) (lf 2885984291) (lf 2885984291)) (node (lf 647241) (lf 1130525561656688652) (lf 647241) (lf 647241)) (node (lf 3449251) (lf 7453250308979743342630) (lf 3449251) (lf 3449251)) (lf 9150449837458353291292)) (node (node (lf 130303739076749) (lf 1080981565829988410) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120901719) (lf 134705073340448) (lf 8120901719) (lf 8120901719)) (lf 3522871) (lf 1117002666804314152))) (node (node (node (lf 112711552966797) (lf 8855464070661142249516) (lf 112711552966797) (lf 112711552966797)) (node (lf 69823350956091) (lf 8043744296414825070664) (lf 69823350956091) (lf 69823350956091)) (node (lf 16712081639) (lf 134706147213382) (lf 16712081639) (lf 16712081639)) (lf 3441023)) (node (node (lf 118759605059732) (lf 963886874261880884) (lf 118759605059732) (lf 118759605059732)) (node (lf 98531217821735768226848774) (lf 1080990362862747750) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007253) (lf 8191210135125922136086) (lf 2007253) (lf 2007253)) (lf 774704901707366428)) (node (node (lf 88253503491431971867082756) (lf 963870384271835190) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5839151123) (lf 1130534358286712852) (lf 5839151123) (lf 5839151123)) (node (lf 3244303) (lf 8781532981377116962864) (lf 3244303) (lf 3244303)) (lf 85770363551772)) (node (node (lf 62125695672361) (lf 126452293746746) (lf 62125695672361) (lf 62125695672361)) (node (lf 1794139) (lf 1130496976098770982) (lf 1794139) (lf 1794139)) (lf 3195211) (lf 1117018059967332392))))) (node (node (node (node (node (lf 286725) (lf 8456585256) (lf 286725) (lf 286725)) (node (lf 11216124835161333661712) (lf 131949851967546) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1558297154224209946) (lf 1103489671985922086) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3342673)) (node (node (lf 253969) (lf 9150620983040286703660) (lf 253969) (lf 253969)) (node (lf 11732417495893935570974) (lf 8855419050058031251528) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 16711983305) (lf 1103503968992739416) (lf 16711983305) (lf 16711983305)) (lf 85765396856843)) (node (node (lf 50029725442067) (lf 1117009263874179124) (lf 50029725442067) (lf 50029725442067)) (node (lf 40136939708425) (lf 1103458883646619656) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147447) (lf 855768595756744730) (lf 8121147447) (lf 8121147447)) (lf 8412490002516081475612)) (node (node (lf 125355869642914) (lf 1035927978309894198) (lf 125355869642914) (lf 125355869642914)) (node (lf 14295916691) (lf 1130493676490096662) (lf 14295916691) (lf 14295916691)) (node (lf 3277077) (lf 104465953243198) (lf 3277077) (lf 3277077)) (lf 900814488306286632))) (node (node (node (lf 106663500726404) (lf 819749694074175532) (lf 106663500726404) (lf 106663500726404)) (node (lf 1499191) (lf 8855355995265201438784) (lf 1499191) (lf 1499191)) (node (lf 8523604047) (lf 1103486374122078256) (lf 8523604047) (lf 8523604047)) (lf 3490145)) (node (node (lf 1812127763) (lf 100064014286900) (lf 1812127763) (lf 1812127763)) (node (lf 5033730115) (lf 981896877409255500) (lf 5033730115) (lf 5033730115)) (node (lf 15906676909) (lf 855758700689211400) (lf 15906676909) (lf 15906676909)) (lf 105557411659787)) (node (node (lf 1946378261) (lf 125351439925300) (lf 1946378261) (lf 1946378261)) (node (lf 99740291233317385788735498) (lf 134702523547656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 25233924214) (lf 972870983906312224) (lf 25233924214) (lf 25233924214)) (lf 1080949679992504348)) (node (node (lf 26940786663433) (lf 954873077803057210) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311307415701) (lf 1130494776270176282) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162407) (lf 972885277557702724) (lf 3162407) (lf 3162407)) (lf 119852807651368))) (node (node (node (lf 13221601413) (lf 1080958476085575724) (lf 13221601413) (lf 13221601413)) (node (lf 9076626847213796245654) (lf 9150548936441364922432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181492323) (lf 134703329247300) (lf 7181492323) (lf 7181492323)) (lf 3506539)) (node (node (lf 10537312389) (lf 963875879145439284) (lf 10537312389) (lf 10537312389)) (node (lf 97926681079912863791333380) (lf 116556689129556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175194289) (lf 6272631656766815633428) (lf 16175194289) (lf 16175194289)) (lf 116553870163979)) (node (node (lf 4228112411) (lf 918834384642457654) (lf 4228112411) (lf 4228112411)) (node (lf 1062970472097415308) (lf 1130484879725854732) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1720444884026638398) (lf 7969741127546529169444) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 1080949679992553500)) (node (node (lf 3288703019) (lf 1117004865827602490) (lf 3288703019) (lf 3288703019)) (node (lf 1108007568621101266) (lf 134701985955872) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3260721) (lf 126450682773544))) (node (node (node (lf 13422895236) (lf 918828890439909420) (lf 13422895236) (lf 13422895236)) (node (lf 483373) (lf 7822338331533634011208) (lf 483373) (lf 483373)) (node (lf 1892455) (lf 138001863196740) (lf 1892455) (lf 1892455)) (lf 3424633)) (node (node (lf 10134659209) (lf 1117002666804314164) (lf 10134659209) (lf 10134659209)) (node (lf 125908377182341) (lf 1035947768177016922) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023635) (lf 6272631657866327261206) (lf 2023635) (lf 2023635)) (lf 774704900767809564)) (node (node (lf 11476967587) (lf 7527172402059630149686) (lf 11476967587) (lf 11476967587)) (node (lf 925773) (lf 137998641659924) (lf 925773) (lf 925773)) (node (lf 3178761) (lf 8191327237512327004198) (lf 3178761) (lf 3178761)) (lf 8486421093999130017820)) (node (node (lf 1450155) (lf 119853881704506) (lf 1450155) (lf 1450155)) (node (lf 8120901705) (lf 1103475378200330276) (lf 8120901705) (lf 8120901705)) (lf 3309887) (lf 1117004865827602472)))) (node (node (node (node (lf 286731) (lf 864785690750517292) (lf 286731) (lf 286731)) (node (lf 16174817457) (lf 7896107289032050409536) (lf 16174817457) (lf 16174817457)) (node (lf 9224371956933029675162) (lf 1130514568285077542) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490133)) (node (node (lf 2214731789) (lf 94566456573996) (lf 2214731789) (lf 2214731789)) (node (lf 1581121) (lf 1035937873914544200) (lf 1581121) (lf 1581121)) (node (lf 136354878750920) (lf 1130534363252768862) (lf 136354878750920) (lf 136354878750920)) (lf 94560953106443)) (node (node (lf 85232590957989897477251082) (lf 1035945568885194804) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5973286981) (lf 1130485978969063432) (lf 5973286981) (lf 5973286981)) (node (lf 7986798679) (lf 7010501423015074758682) (lf 7986798679) (lf 7986798679)) (lf 774704906270769180)) (node (node (lf 1368103) (lf 900825483422728250) (lf 1368103) (lf 1368103)) (node (lf 14698569923) (lf 138001058545686) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 909834889216999492) (lf 3277079) (lf 3277079)) (lf 981879282806915112))) (node (node (node (lf 2483101701) (lf 819749697295401004) (lf 2483101701) (lf 2483101701)) (node (lf 11437512784544503578646) (lf 8043735284817523802176) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827034) (lf 134701986136112) (lf 1827034) (lf 1827034)) (lf 3424613)) (node (node (lf 12013707411) (lf 116553870164020) (lf 12013707411) (lf 12013707411)) (node (lf 15235375299) (lf 1117004866230616140) (lf 15235375299) (lf 15235375299)) (node (lf 69826572574827) (lf 8191237149027105013768) (lf 69826572574827) (lf 69826572574827)) (lf 116553870114827)) (node (node (lf 121506572230797) (lf 126450951569460) (lf 121506572230797) (lf 121506572230797)) (node (lf 14631403723) (lf 1103489669972656136) (lf 14631403723) (lf 14631403723)) (node (lf 1121531563521802424) (lf 1071953475719790624) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 7527091322972686172188)) (node (node (lf 1333091880732508168) (lf 1035937872303685690) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 9003002017000365523092) (lf 1130507970409906202) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326247) (lf 8781623064364780814404) (lf 3326247) (lf 3326247)) (lf 131948911951912))) (node (node (node (lf 7231862348606289805445) (lf 7527136367765052981292) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16711622839) (lf 8855419045659984740416) (lf 16711622839) (lf 16711622839)) (node (lf 15504007363) (lf 134705074077790) (lf 15504007363) (lf 15504007363)) (lf 3342703)) (node (node (lf 954848892909928580) (lf 105560230330420) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 117111478853827) (lf 981902373625217110) (lf 117111478853827) (lf 117111478853827)) (node (lf 974899) (lf 7969786154746709934100) (lf 974899) (lf 974899)) (lf 125351036928011)) (node (node (lf 6375858207) (lf 1026920777309962294) (lf 6375858207) (lf 6375858207)) (node (lf 909391) (lf 1103473177566429196) (lf 909391) (lf 909391)) (node (lf 3252619) (lf 7969786163542802956324) (lf 3252619) (lf 3252619)) (lf 7527136358968959959068)) (node (node (lf 26941055082509) (lf 116555346772026) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568621101206) (lf 134703328296992) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3391797) (lf 8456192040))) (node (node (node (lf 614411) (lf 954857687458938924) (lf 614411) (lf 614411)) (node (lf 532509) (lf 9150503904843137646664) (lf 532509) (lf 532509)) (node (lf 13208400242012121219110) (lf 1103512763743715396) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539321)) (node (node (lf 14564139159) (lf 981896874993221684) (lf 14564139159) (lf 14564139159)) (node (lf 8412670170696942895236) (lf 1080983765792981082) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056371) (lf 8781415873493153955862) (lf 2056371) (lf 2056371)) (lf 918820090991149084)) (node (node (lf 8338730055520019054755) (lf 900819988146356278) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12396716463577138528272) (lf 1130496974890811412) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 3326217) (lf 8781532978078582079530) (lf 3326217) (lf 3326217)) (lf 963856090620674076)) (node (node (lf 1400999) (lf 125351439925306) (lf 1400999) (lf 1400999)) (node (lf 14564384969) (lf 1103489671851704356) (lf 14564384969) (lf 14564384969)) (lf 3227973) (lf 1117009263874179112)))) (node (node (node (node (lf 548899) (lf 963864884029063212) (lf 548899) (lf 548899)) (node (lf 3959873587) (lf 900825485704495168) (lf 3959873587) (lf 3959873587)) (node (lf 14832853149) (lf 1103478677137915946) (lf 14832853149) (lf 14832853149)) (lf 3359067)) (node (node (lf 3288473609) (lf 100059450884148) (lf 3288473609) (lf 3288473609)) (node (lf 106115691389105) (lf 1080973870188331080) (lf 106115691389105) (lf 106115691389105)) (node (lf 1630363545429098570) (lf 6272631650169745866760) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 94561490010119)) (node (node (lf 14631010459) (lf 117656200593460) (lf 14631010459) (lf 14631010459)) (node (lf 13490495625) (lf 1103472077786349576) (lf 13490495625) (lf 13490495625)) (node (lf 16712130775) (lf 8781415875692177211418) (lf 16712130775) (lf 16712130775)) (lf 900805692213329948)) (node (node (lf 10847144904496058220550) (lf 981890277923356730) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 48933972369477) (lf 137998776188950) (lf 48933972369477) (lf 48933972369477)) (node (lf 3277083) (lf 130854232637510) (lf 3277083) (lf 3277083)) (lf 1116987273641295912))) (node (node (node (lf 4630683653) (lf 900814488306401324) (lf 4630683653) (lf 4630683653)) (node (lf 105015777091735) (lf 8855392024062220468288) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376071201) (lf 1103500667773452336) (lf 6376071201) (lf 6376071201)) (lf 3359079)) (node (node (lf 7748434236364146507923) (lf 126450682773556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 55531042021443) (lf 9150548947436481200212) (lf 55531042021443) (lf 55531042021443)) (node (lf 61030076833871) (lf 8781623031379431981064) (lf 61030076833871) (lf 61030076833871)) (lf 126450682724363)) (node (node (lf 120956816408716) (lf 131948912394292) (lf 120956816408716) (lf 120956816408716)) (node (lf 5167996997) (lf 1103492968507588616) (lf 5167996997) (lf 5167996997)) (node (lf 2007277) (lf 972881979022753824) (lf 2007277) (lf 2007277)) (lf 900805692213379100)) (node (node (lf 58827831861283) (lf 109959619084346) (lf 58827831861283) (lf 58827831861283)) (node (lf 52232775720983) (lf 1130522264061280282) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195179) (lf 1071978764487606342) (lf 3195179) (lf 3195179)) (lf 864791188308672552))) (node (node (node (lf 581639) (lf 9150449846254446313516) (lf 581639) (lf 581639)) (node (lf 4228341787) (lf 8855473088855513284672) (lf 4228341787) (lf 4228341787)) (node (lf 195719848542244) (lf 1130511271360757822) (lf 195719848542244) (lf 195719848542244)) (lf 3482023)) (node (node (lf 10256777044238822162438) (lf 918844280247222324) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 117111747322053) (lf 1026938369899003990) (lf 117111747322053) (lf 117111747322053)) (node (lf 1666396739890462770) (lf 8781623037976501747732) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 136347495383051)) (node (node (lf 10625612834976808796176) (lf 1116992771199549494) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6375989319) (lf 134699570216972) (lf 6375989319) (lf 6375989319)) (node (lf 3326211) (lf 7969849213937586257956) (lf 3326211) (lf 3326211)) (lf 8486367050803601473564)) (node (node (lf 97318390292621) (lf 1026938369496236090) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106603593) (lf 138002265882656) (lf 48934106603593) (lf 48934106603593)) (lf 3359031) (lf 1026926274868150312))) (node (node (node (lf 81000834017446539126980612) (lf 981879283881033772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11658630516849915559964) (lf 8855392028460266979400) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 16175128805) (lf 134704670638150) (lf 16175128805) (lf 16175128805)) (lf 3359103)) (node (node (lf 14564139145) (lf 1080976068271767604) (lf 14564139145) (lf 14564139145)) (node (lf 56630687948871) (lf 1080989263351119972) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224480056518695862450) (lf 972878684648833046) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 85770363011100)) (node (node (lf 55528357437477) (lf 954863183674900534) (lf 55528357437477) (lf 55528357437477)) (node (lf 5704933443) (lf 134700107087892) (lf 5704933443) (lf 5704933443)) (node (lf 3326221) (lf 972878686393663536) (lf 3326221) (lf 3326221)) (lf 1035913683316555804)) (node (node (lf 1958055) (lf 126450951569466) (lf 1958055) (lf 1958055)) (node (lf 16711885013) (lf 1130525563267301412) (lf 16711885013) (lf 16711885013)) (lf 3260743) (lf 1117010363385823272)))) (node (node (node (node (lf 1597573) (lf 94565113954348) (lf 1597573) (lf 1597573)) (node (lf 12282388627) (lf 7896125303430559924288) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 1130514568553513002) (lf 1826911) (lf 1826911)) (lf 3490139)) (node (node (lf 401425) (lf 954863182198259764) (lf 401425) (lf 401425)) (node (lf 12953567408) (lf 8855392030659290234956) (lf 12953567408) (lf 12953567408)) (node (lf 16175177957) (lf 882806691161735176) (lf 16175177957) (lf 16175177957)) (lf 1026915279751708683)) (node (node (lf 18143888236565) (lf 1080983764853276724) (lf 18143888236565) (lf 18143888236565)) (node (lf 58829979623499) (lf 1103475376321282056) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577650871) (lf 8191210137324945391642) (lf 16577650871) (lf 16577650871)) (lf 981870486713958428)) (node (node (lf 15503646887) (lf 1080969471201902650) (lf 15503646887) (lf 15503646887)) (node (lf 1531272257522515988) (lf 1130525562327777302) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3277089) (lf 972881979022819390) (lf 3277089) (lf 3277089)) (lf 109955995041832))) (node (node (node (lf 11074084997) (lf 981879282807029804) (lf 11074084997) (lf 11074084997)) (node (lf 105015642742935) (lf 8412679173491640680512) (lf 105015642742935) (lf 105015642742935)) (node (lf 1859683) (lf 1103512762401538096) (lf 1859683) (lf 1859683)) (lf 3539303)) (node (node (lf 10182836931262867980292) (lf 8456192052) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 55531042086981) (lf 1035944469642133588) (lf 55531042086981) (lf 55531042086981)) (node (lf 16108085478) (lf 909828289194442764) (lf 16108085478) (lf 16108085478)) (lf 136347495333899)) (node (node (lf 2214846487) (lf 131949851967540) (lf 2214846487) (lf 2214846487)) (node (lf 112713566560397) (lf 1103503963624030216) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438225983) (lf 118753161953312) (lf 69826438225983) (lf 69826438225983)) (lf 981870486714007580)) (node (node (lf 11611234467) (lf 1026932871938015290) (lf 11611234467) (lf 11611234467)) (node (lf 103367511432038939215151126) (lf 134701314785312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3522861) (lf 112155286781992))) (node (node (node (lf 79791760605864921497911300) (lf 9150485875051465343020) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34638576050203) (lf 1116998268758081600) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789637) (lf 1130522266477199422) (lf 15369789637) (lf 15369789637)) (lf 3506547)) (node (node (lf 14429642899) (lf 1026930672914726964) (lf 14429642899) (lf 14429642899)) (node (lf 125907571875973) (lf 117656200757334) (lf 125907571875973) (lf 125907571875973)) (node (lf 2007251) (lf 792716001010778134) (lf 2007251) (lf 2007251)) (lf 963886874261880843)) (node (node (lf 2886000675) (lf 8412580088802280210486) (lf 2886000675) (lf 2886000675)) (node (lf 7583948873) (lf 1103512759985618956) (lf 7583948873) (lf 7583948873)) (node (lf 3482023) (lf 7969759143044550311974) (lf 3482023) (lf 3482023)) (lf 864776898818342940)) (node (node (lf 1062946280693907620) (lf 1117010363385823290) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426882121) (lf 138003608223776) (lf 66526426882121) (lf 66526426882121)) (lf 3391803) (lf 963882476215304232))) (node (node (node (lf 94568470126724) (lf 9150611975841031946284) (lf 94568470126724) (lf 94568470126724)) (node (lf 69823350956087) (lf 9150548940839411433544) (lf 69823350956087) (lf 69823350956087)) (node (lf 16175128777) (lf 138004682096710) (lf 16175128777) (lf 16175128777)) (lf 3473791)) (node (node (lf 972878684649324680) (lf 1026937269984591924) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 98531217821735768159698950) (lf 1117019159881777254) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023543) (lf 972859988790263830) (lf 2023543) (lf 2023543)) (lf 7084324429206577840156)) (node (node (lf 88255274414894044026257412) (lf 981884782781349942) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6107586579) (lf 1130488178931875862) (lf 6107586579) (lf 6107586579)) (node (lf 3260687) (lf 972874282441424944) (lf 3260687) (lf 3260687)) (lf 1080949680932519964)) (node (node (lf 62126769446953) (lf 131948912394298) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232909905995) (lf 1103478676869480486) (lf 52232909905995) (lf 52232909905995)) (lf 3244363) (lf 125352782102568))))))
set_option maxRecDepth 524288 in
private def p24156 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27f425789f69ccf14d4732c0e70269398e29a803b007a04e271ac4af1109169e1aa835918e915662fd808b0ab2160a2aac5a70b5a15242aa85670bf238d2730c57d0115397e04585790afa15242a785670bea38d671a805e9cbb022c17d857d1cb719842fa4e59885e0f1a72bc05500ae302a72ac15f032d394e618846b05ff0aa417f4e5180da07c460c4e4f827a04fc5d58e19171939361ac8c309c97221444584b5112539260538e3a9c8f016c00280d29c73027c1a78e389c6f38dc045420380ea080c722c5730ce6170a71dce3b0115390e330858c9c83298c52e84b514ad38fe2c68e3d8cc215f271dc35f0afd38e604584c31c6f160410385c98aaa172271ac00905f538ce02b8b969c5b12545cc4e1780d601b45d44e11896a2072646c09d179115962b2856696fb06d43e784b50f8d06360c681eb1881154e04e8be086bf154c2c780d2831b0d7c0c6853303f61a360f881de8abb015404588870afa0a3c2a7828d0b52089c0ca435f83ea2f84716818d03b631041af8b4503b2309460a8055191a01b40e18e170d1a0a34147855c86bf0d7c08e8b6116fa2eea646c35f023a2d845dd8e2d031a076c62081f5182a069c5a28b7d98a603c45f0811f16f90d7e1af8be0912311ec0c5435f8a620d7c5a28c5301ee323421b8e1086bf38b40c681d9184a07d460a81db188201b4346828d051e0d7a346ce2d031a076c62081a703b230940af82270d1a2242718c6710b4d38be12582a09c5b06340f58e289c5719cc2ca4e298a6607c40f04e278ce217c2712c34b00ae0524045857d0a9e17d421082f89c4719cc2bd418d831a314a70fca030846279a5fdc157011615942cd4b618a62045a3c9c28d0a8f07ac150418d831a07c4612806d0a6a07d40f58c15188207140e48bfb16c2011403f811d0a8e0a341478be106be2d140c280f10b8f0084439813486bf069c04d8e1700aa055c2cd859d0b3e15242a785530af215ac2e3808b00c60d7c104454783e230940c681eb188207145fd81c916c2011403f81f5182a057c11382370a8e2e82346c055032a169c2a48567012e385c346800500b5151e0228185004221cc5dd8145014e151c34680f116891a3602a81a701a606542c7864d0b55151e29a813484b3034c02d85890ce2159a0c6c18d04b207d40f58c151882068c0c38bfa836f19e432c418d8f261e0c0f88c25036e09646ff84430d1a1a3c298878f0f32063413c8e1f051a089c0fa81eb182a31040ca85a90a9e15f42a3808b01362f822a3c3df0642151c24b8e218cf6190633a86409c3f314c147868d0d1e063414b855d1881386e2d6808b0aaa160270cc5311119063670b8be0830f061c00e818c9c2f14c409e813f177622345d04e1582be0652708c42f191d224670a8ba0911b02c408d48878406218604585c10acb19c42bc455d813e080c2e085490af2022c1a58c7e8ab7027404543df86ae31fa12cc55b04f207d40f58c15188209643cb8dc90f3109660d38b4518a6218403380f701d60f7c12c455b9c2215742ad852d18a515762ad82790aca22542ae8319090a11ec5a28c531122221c3cb82350a1230542a181a70cab19fc262855f8abe19522aec565112a223413c885f1c2e2d1470c8477110e111c2848e1b0c76157433e85429c370c2c2364e1986d6224270bc86100cd15962ad83d304f221e470b85650a06222423b8e191125218629984eb09b600fc02084648acb09e42ad83d310f2385c430888f0a4a198c2b286371c36224c23b8889088e11b41858b45060631c470ec04100cd386e2ad83d304f221e470b8e1986d6218270bc88f07a60c64242847b168a224c44487990a06111c29286630cce15942ae86370ca611bc0d384c490f3140470185428ab7156c27184db049e14ba387c01f004a06122adc70f04f2096442f8c8d061231fa12cc5311c2e121c23d886d111a225443c8849110e0dd428484470a8619ec2ad86410cb6126412c84d68e1f38543874e178a6a13b426d82db075121ce298811a8e1f09e41efcba1191a13b42718dc9111e0f7c430847b1112111c28185270cc6159431b846d07720f3443943df8a6221ec4258c8d0a6a13b426d83df07ca21cc43783ab1be2030c08c870f02122eea6e4c5011b91385611b8c529c2714042934e11851a09446294e0f8cee159433185269c1b13f416b84190751158e2b185dc9c1713f41f5852e8ac315843364e039c0619da704c5030a49381e28085449c0b19942e7c6750b9d380e2b286630a51380628782f5077937fe4208265103537f628085289bf707fc2624df982d2009a312c43d06e61894306839e9bef14342a24df58cf2175a6f9c0c9026937c627e838107da106c06483aa9bdf09ac40d4ded86ea0e7a6f5c4150a7937a610a81930459197632e84d68c1b19a430646178cf2185a6f3c6170cf2198a6f2c55d0bb608ba308c6790c21378e107829e9bc3199c33486249bbf143413f822c9bbb0f5c6edc3730739376600d802305d5375e2fb816b8c9a163a0b4c16902d613da1e7c31700cd0f261e784e70791375659c84011681374e27684df1ba3107429e4dcf8a4e115c6e6c6650c5b19d43164dcb863e10226e4c5270a86371e3318dc58cf219da55ac3dd07c62ad26e1c5070a5137063ad8269133d36fe1c28387004d36f6210837b080536ee1ee83e7141d) (q (ReplayFast.packedGroup 6 0x10842024e3986ea0e7270fc06d037130e6135826311712f962d98e1297a308dc3354bb7926e09944ff45b38cd6195c2d981aa975b21cc056813a968f09945014a358aca01fc02c8b47146a092c5b2cb6511712e9613388b8973709944224b8f8a662df60f281e703c52d9613188ce968f01fc2b28059146a092c555c26504d62672530c26314c128d670c8b4701f11f260288095027e055c0698e430b391a0e32685ba8c3314c421645658c3215945b280f5175915962b28bab0a6a02e409a8bad00fe092c34181250ac22e9451a81e900fe2eb412587c9174e3a8c0d280eb162128d62b281eb17551a0e3ac82630e89159629a80b9026a159439285d784ca1d122b2cba30a6a02e403f8bad0496136c27685d7075605542b288ce8baf02e40928ba3013601fc5d682270f9203bc07b8b7f1cfa2c440298b7d005a06a40d38589174a2e9c3388045046a05942b385c1175e061402e829503860dac1034565817628d22b0c1db1ce908de32b85b282330c2c045856500b9045e00d803b0276046203fc117046e045c03f82811d4d045e2b0811716fe14c42eb8bb9085a0f1430ccbb708762e8a2ebc5311c3d045e2988117168e158470c89531406143429a84db09da175c1d586190d06280230cc53113ce280c1f589db085a2f922ebce190ac201fc4c48ea504f21f2429a89cf0bae2e3c45c8251053e04ec50083e3173603dc58781a5170e076c305c2711089175e4e788b90ac2254c501850d00fe2624752821504622e3c2eb82510cf2280433183e30a5115864a98a030a1a14c44f3807f13123a9413c8561053a0944500860b16c21a0c4e7837507c614a433286750c321e4e21184048d07280c29889e70a6a136c27683ab1be20f4c4ed852906f610ac33285dd0809182e03f89891d4a09e44a9829f045607a45d3456180fe262475282790ac228042efc251053915864a98a030a1a177c1f18561139d177e05c853113ce14a433286750c1615846f689ce8ac3032445c82730e8915762b0860e80ff01fc2ef8b91175e03445a3853509b613b42ae8c5f0756273c27184ed07aa0f344ed455d8a6231144f38a030846318421683f104a6157462245df8f2601fc146855d8a62279c501825104c2280225cc297051909867548e1280ff01fc11bc265114501fe13185df00fe1e4c622407f84c23a9c13187c90a6a14c4341829703e207d40fc8237031a064403f8e19168e21cc08b80210036008c050813b030a062c199807d038612e42998bc917ae118c5e884c909860cdc55544b9846e01540c68c390aba39fc0d38b21161e04fc25c455d9ca2393c60c8e4d164a06ec04a855c987308dc02a818d0a6203dc71c8b8d1ca2393c60c8c39037616e4330858d01aa0ecc1db8433187938e6298809b1c7204fc0a1842f173d38e602a84b9183e01bc71c407f831a14d45d18bab1752026c0d38b111d1a00fc25c80f10386072409a807f16951a0e1308baf0d0630a433bc5310236045c29a8021003602b433b81848d0707ec14f467783b604ea11bc2371801177e13288ce8bbb19d430c426184ca3a9c755893904c214c448e850d0bba17ac3418eac84c3085c33b86790c5614c448e850d0f9214cc1168193125e11e4240892711c63ac46fb867b0cea177c30c826104ce09a40d98405103e1c940f184d100fa115415d88f49d6314c4757c423123919de298891d0a1a19dc756c4230a893aae286853104ca24742938ea98cc619e433b84231c0d3a9e132893a9bc310f46f085288ccf19a433345818b02022a5c8cbaf1c322e425c7cb8f1c322eb2750c6750c151f263e482650f59262614789891d42280a752c98913393a8e5d38baf09de138c5bf82490456254c4c4c98904f60a045304989931209f44b14ea184fe254a74fc50b084a151274ec1c11d3700844394e998a6202b409681189d2f19e433b8e069d2b2ea424a8bb49c9707e40fa818d03f613ac27185330992130c23a8e4a9bab37545884be588562e7a5b3c1a917c92d1e05688728dfb099437e4125824a2d9c5a3811f16952d9e094812116c904965b38ba3024a2d32749c251049e0a32748cb1508722d02747cbd7027e2e62746c0eb1cf93a2e4228265103d39f673e8b7f027a2e0a2dacbc5027a04fc5d48e1917150d7e1af85b496fb034c05380a316c916d602a857f0b56022c25d819a8973015403684b9095e12cc0dd855d8116388c2db44b980da015471b8207097217040dd86710b69153e13288248a930154045857d0a9e16a42bc85490b82057c72a8e150aba119c1138b7d051a201c14784b104113a2633085a89d0f068c0d38b189d0316742b5c6610ad539ee02a81a71cf508de0c681f5069e3a147438e811c3208dc5d3828d17820a3c09e80eb01d22c745b68051023e2fea740c1f51d0e3a145c48e81027e2f02743c06d03e22ff2742c09b17813a060fa8b8900a606341a7808b0afa153c2c68e8100a614c406a83b3085a304c1dd8c0a81b7014c0458e3f01b53a0605080a71d013a0e29883b3077610cc6094e8190e62e9a73fc09b012e2c5273ec13f028a2e8a73dc02d00b539e6607846b18e915ce339857290c321841024e77974e11ac5d941b789ae06dc3154e75808a01fa733ce671cd539ce33985b69c7b38f42d44e7180aa3952737c4af15d539b604881cf040939ae01d807e9cd3) (ReplayFast.packedGroup 6 0x2ba2775c25f0f853ba6298825f0a7e27b25fbc1e917ed3b9624a8c74864f0aa41934ee3828e316a76fc147029231825fbc1eb17ed38f671e808a9db7318c602853109d6138c235847515ce279457584af03ce2ba460d820d036a21d276cc6730bf92fde71f8bf69d9f01441858ece97ef2fdc62d8bf704b607b476c4ed79dae044276cc53118f631fc29f89ed04be079c60e4ebd80a2022c2bc86710ace017c0038e1a97ef096c03580510a6213ac271834b061607b423a8bf718c23014631814908d6022c575857d0cc217d42128ece97ef0d2c0358051028e022c0f6857d0cc217d42bc86710ace3b64185834b17ee3b7c2358ebc9db3323c76ac43917c13b3e17c82fd05460aa44018e7919093b0e0f38c1a9cbf14cc26484eb09c6302c6188475034e130c4004e3f8a6210ba404c08b1c7e0352004c08b0af215f433886610ace17d402e800905f1200e298833284b714c4217825a9003200440184b51011389673489f898e30d3c0fb8c7e98d70c341838c6a98cf0a544ce4c5780a2119c70d81a718612fde0288ece97ab0d2c60e477f80a2022c2be86610bea11ac7254259834e08ac12c428983e6307212dcc6704b631ec62b80990efe31847718c8f05120d64035805102be07ac2358bd51c351dfe04c806b028e097c647877f18f60d64028808b0af215f433886610ace17d46388e25187a2fdc636c5330986132450384b513fd2fde028808b0afa19842fa857b0ce616dc72f82fb0352005c1528bf7037231b40b28463009a070c0c44e258efe323c63d835900a2022c2bc86710ace15f433085f503d231c66478c7b06b20144609846b1d9e0bea62bcc6704b6323c63d835900d6308c0f78c1308d602640f88c61028e07bc609877f18f6079c72f8bd5834e30f23bfc30b18f51de66098c8f09d6138c63d8475051711ac4fb428983ea304a12dc09918ce0f7c03581490ef23b0c145828918c60144045857d0cc217d42bc86710c0a096c2118a030efe0144298830b1db612b41b78421066a0be4151833085130524035825f013207a41ef805101160a242be853f0cc217d450183df00a214cc2648a07095a130c76c8c3085130f7c028808b0afe19342f285331882108c2648289140e07fc3e7428b98ce1de41458c6309c613ac23a842304b627f4638877f88722f52145cc670ef20524035825f18ae026429f83df00a2022c2bf864d0bca0a2c29f84e309d611d44fe8c710efe302a638c46b08722f0262bc099182a138c275847507be0144045857f0c9a179421189fd05161dfe0c987ce8ef31de43bf81ef03ea306a3bfcc670ef2318c76183df029201ac298877f03e2079c1998c5b180a30a4155846b012e069c7728c5698c70634631477f983a3b0c2988ed48ef33b0c298833305461de40f78e2518391de67618531066600943bf81e70382026463384e30a623b0c275847506660aac19783df029201ac028808b0af219c42b38c710a7e14d42998347099201f43bc8109140627f42568a0698e3014460a8c7f188231c40d38031060e017a3bfcc671dd230923bec02b00ed1de63bf877d095a1de2774c53f18ce138c2758475183a2ff4235825713f93b7664284eb09c63b722a4c1a70a913b7623a8e7913f9319e2988c671dba0ccc63d82ab18da00c4183806b00a202641a581ed03ee07e461e8c1318c2069c0a38ed29dbb319c641806b00a202641a481ed03ee07e40f98c3d1826318461181a702be051c76e4ee3827a2f7a725c34900a20aa47254edf80a2392e18582fa98cf07dc0f68401029201ac2988e4b1dbe0cbc199833505460aac7718467097e13046334ed39da6022a633c14900d6014404c834d1c4a022c633857906223b9e338860506dd3b961838e5e9dc70524035805101320d347128c0b1862057c770c1a71c353b7e0288c35181e02641a6815f034e3b760458e1b0af2119c33884bf0b8213040e382049c9707cc7254ec3880210e45eb4b5996b207840e48ec29db7014476cc30b08420bf276bc00500b9392e76b8c1c838b07147254ed7880214c476a81f3183d3b5619982a31c4b01ac04c830b1c493b4e2be856b00bd3b4664783bb17413b3e004805c8b07160c0454ecd973e10045cc4ecb866a0cba764c30b00b93b1e51a8e959d2a2eea193c495064d3aee75d8bb09cbf014472f45a78b4e31fc1a88c849d8b15e40454ec3852a097c41a4ebd9d7a2f02760ce171752057c70dce1b032d196e33a865b09ad3afe0b381e48f6b09f43da497f8a6225fc13d827f13d92576298895d14a60a044cb4ebd8872304a2e2c56b0b893aee185803100b9391e21c8bc496db098c4f645ad805600b45a88e9916d9164604c808a8adb0a54104425980a215b431085ad032a004c00382588adb01442b685911c8d0f7e1ad83de9c7b38f40cc497f8a6225fc13e894c9d7319342f24eb7979a10e463045ab985208ac5c6419b827e14c408d80a102be01b4069858f0c9a15fc2d5808b033614c425b842f03da0f7c647498993122672711c0190116388c2a545bd8c4216f22ccc14700d616622f7c6610bdd3ad60b381e08bf717a42fd4599850e04342f386210b313ace13287369d6301140ec816703093aae60c825f18513aa674081569d4f09944f84ea580a2023403a805d1d4715ac2ba4e8d91d209944db4e7593da09944914e5186f6))) (q (ReplayFast.packedGroup 6 0x159c33885790696022a06dc0db18ea3aac08c80db002628d40f78c7f092a307208cc0db18ae3864761835f01b6315c7418e1902323b1c61841199d560d7c06d8c571c3213bc271824902320d2474e81c300de14c408d80a116c204747418e1900a2022c2bc857d0ce219842b885670b1a31c42d381990b5a01d45a8805b03b22d9a0ccc06f00a2022c2be86610b5215e433885c10ae2070c0098a35034e081444384ad12fe386c0cc831f000e056c1158077170e07645a445a780a22e345cf8c0082331b9463f40db9d560d7c0098a3501b607bc7158e191d060a0c5fb8e2b0a62046c05685a700a21b8c60f8b7900da00b408c46e380a201bc04585790ce2166c2b38013146a14c408d80ad16c20474716849517c216ae14a81568b232f545d04283986a306424a8c4081b73aac1af82831c323b0c298842f1d560d7c1418e191d0614c408d80a10b4e0144371808b0afa19842c68e151d560d7c1418e190dc614c408d80a109de138c1248e830b4e164406d8e9d038616aa371c4ed09c60f44275847500de32145cc8c831cf20eec37145ab834e138c275847500a23934443886108d639a413d8e3c81b730d42d58b8d1dde01bc06d45918506386474185a700a22d8c4f28591186a01b40af8e791dc10a0e27184eb08ea169c009853317762eac5da8ba708d61dfc2648e2509860a0c57e477f80de004c5d580970efd3b2618585549d5707dc1af8eab18ae38647418c3118163b0c12cc259172d3aae0fb8eab1c323b0c1af8e8303e62d8c61a8ec7981e09645cc4ec3829605045c14e83812a025c5e44b6385520d4403785310236028470c8051011615e42bd857d0ce219cc33085670a9616342d48b6f16c638565c48e8301a92d8e298811b015a028470c805102be00640168b7316c6069c1158e1496df14c408d80ad18322dbc73d8bfc864f0d441934eab80262ed40fb835f00262eac298842f00262e9c0d381f31752057c1a8806f012e28d402885310ab2022c70d85790afa119c3388661097e170430285a9098208141048195036a09fc185836f063e27b2716c09900a22dbc0168ec886bf004c51a853103da0d7c5d78c630236008c71684951cdf0ccc62e4e2d9d860d7e0f480130a620d7c7168e5f86662ecc011811a9c5b0d7c0f68013146a315c0f38c7f1dca386460f8b8b02961b96298811b014238640098a3500a201bc1aa849517fa2e2c11580d30b1e19342bf808b012a2f122c8c0130ab214c408d80a11c3201446128c8f18e201b41ef858f0c9a15fc716808a86bf14c4217835e833708ac0cd435f89c607b4275847500260144298855906be0ccc01182a3055621cc5d88bbb177239dc18383590a7e0bec37285f50cc215f42c84e4d8a62046c0508e19002615645d08ed1182a08ac06d8e2d812a2f821afc1ed0b4e004c2ac8a3500a214c427784e30132393470c811b049202840f389e506be01b4045857d0cc217d42c68ecf18e20eec7164e4d8132169c0098bbb174e2ed423583269c57004c76349e589c613ac23a8c2315d62792638c05117422e7c60a4c5780262eca5fbc14b17422e645eac49517152e7e11580d286bf004c2ac84e309d611d40288c8f1846304c5cf806d08d6057c115835f130d2bae612846b17f927966128bfd171614fc115898692bb0be42fece270acd15660a5814f173e38645dc432780a201bc2ac8e4a802702640094289980a318c29884eb09c611d462d846b15cd096e71585f2822325fc4ae40ab852a2572054ce4d1881004e5fb801306960d3c63f8c7103f230c41a7834b18fe096c2988c0b18b6069c0f98eeb17a9004e1938bf7002602a40fa8e5f031902a605483270156316c0f78bf70a66004c264832704b614c463f8c1d0986097c4f440ab81522fdc299801309920c9c12d84eb09c631fc23a8ef481532fdc1938c30802707e40fb83271dc60c9c62d832709562fdc12d806b00a214c4045857b0ce61654144825f13ce27b40888013015602a42fe89e5088e1424236865b0c7117f662b8c0a85130a24193cbf704b614c427584e30a663aac264832703ea063423a8ef51dda30042358e6f15cd0c9e2988ed71d562bac0f7825b17ee14cc2648ef1061601ac0288531011615e42bd86710ce618142fe8edf18c6306c261832706de3b2c62e4edf9d562bac0f7806b00a2022c2bd86730b6e16542bc86710ace096c5fb853309923bc41858edf04be3bca76fc531184a130c577853f085e308a575cbf70a663aac264825b00d6014427584e308ea2bac045814718c63bd46144aeb89c613ac23a853309920c2c29885790afa19c433085670bea3b3c1d9843315d63b7c77ac4c31dd93b7e0288ef718292bae27184eb08ea14c46148c01188230f429f846b15d53aae0fc81f70a623aac76bc42f1dbd3aae185806b00a23bd404585790af619c433985670b2a3aac76b825f180a3bde0d380629daf096c03580511dad3aae035805117ee022c2bd86730b2a15e433885670366096c7558ed69deb3bd418581f300d60144045857d0cc216a42bd86730b2a15e433885c10ace096c5fe8c1b034e3af402f8467000a001c25f8111032a130413d82089deb2fdc0f98c189de7096c03580510a6204444f480050026017c0fe81b89de314c47558c4113ce27b425789e89ddf30f41dd8b8c9ddb14c45778aed096a) (q (ReplayFast.packedGroup 6 0x27fc5768109188a03b43bd4013810e0a7c03981ef001e004c59c8c3517ae307c1af829504be00ec4d1899d03ee321425784b5133e15244cd411982ca062a047c0dd016d004e0398087053e0bfc0f7855b011e097c09281ef053e023c009853109c613b40338119085a0f3407580e106aa314a08cc53107de10b2047c533099230646128bc5052a130c12b899e8027004c08c825f187a2f7c14a808e824b14d42988533007a00ec7318041024a0d1439f8745063e1ce22adc1f700e50bfe0f7800f164a07dc2b8410f81c20f32043c1e900e701cc5da8087175e2eac14f8ba3052a15ec17f8bbb021e2eaa17fcbaf174e0d2404d814100aa01bc045857d0cc217d417f809b02820154045857f0c9a17942bc86710b820a542b68e370ab607cc5d4455b801e2c442b281b503920a1c4cf8b4b0326156c4cd42ff8a62130425f846708660bfc5d9457b80e62ee421c8ba280e701cc200ce3f1d6d0f7e01f806685ff0ecc17f4289851209f44ba435584be0d52047c531132e26742008495191d01ce043829f00e614c40478c0f186a2f5c02a829501360f7c2178c8287bf2f5c642814700d614c41ef853f0116294c4d18579021219c4055c59b02ad023e0438073011e38fc055410f89d6138c29984c908ea15ea055c087053e01cc2ca810f01561624609410f853e13bc271810f17bd02ae14f80ab053e162414a84eb09c611d463d846b04ae266a055c4ef09c6323c20080aa8b2b003c2988b45162a37545a082950a7e294a047c29f028e01ac0078b2518022f240548c410b1230f4047803b00aa003c5928c3102420aa4235857d0cc217d4033830105f5023e02a814700d614c45aa808f011615f433085f508660ecc729458989de138c087457b898639022b8c00f168a2c8458a849504be319a039c1f300e5156e01d854988fe019a039c08700e6307c12f8c350a620a7c5eb8295085e14c44cb89a30846320a1afcc1f186a14cc5ac428b8afe022a087c401021e06e408840ab8156043c0dcc0eb049101ce0398bfd04be021c6008531053e2f0414a8997080210bc609410f89de138c121829b022101ce043828b0a6201cc2178055028e01ac009825f02be04842bd86730b2a16dc0dc81c31cd6399c08e810f021a029c76641218692022c04f8c8c80e7021c14f85350a6214cc1a18137085e14cc0f085310026097c09084010e7e26f44cb883f00e605545a6428b8a6210bc1454355892a2622090cb5d17be048419c87388517003c74842898a62254c4a6831f128d03b60788134810f079c27584e3010e07b412c814718ba301460d8c63092a11d462d828908d6042c4fb408781da07b412c84e3010e003c276828b165a31746318495051210046308c4501ee0f3430c428b89c607b4275847501da096427780870492097c1458c0f1732321473c822b12a10a2e07681ed05160962076c1ed04b213bc27180870492306c5fe8b8b045613ac2718c1d08ea2bac12b8950810f021c0f6825909c613ac23a80ed0a6a0d5462e8c0518b6318c76d846b092a27dc0848e650eed0d5627184eb08ea14c412f828b181e31d46428edd08d614fc7128c83041e10cc4cd827f01c22542145c531085e097c1458495140614fc3bc428b991e0466200811884b33a542b241199dd23b52076c00f09d6138c58e8b2d16722d1412f849508ea0a2c59a40db813a2f5a044c00f013a2c52043c1ed1c2e2f1460f8c2506aa2ff402a855b184a0d545fe8055001e2c842be86610bea30741548aeb05f60c240768c208027391c611400f801e07d429882590ae2003c009808703e22ea2043c0db00262eac5d381a7176604640448087001e01442a4818d1cee3b2472a4259801e07c412c8e19001e15241af818c8b0f19342c3435f8232004c51a85b5092a3a3a08cc00f013207d41af85310ae20d7c06d800f002601445d38bb31756069c08c818d06b211ac0f88ec086bf003c0fa800f06be07ac741435f86be003c2a4834f031915260fc800e86bf003c0f8835f00da01bc60f435f802628d406d800f04b207c40fc8283031a014404585790ce2159c5b784950a92303a12cc00f03e207e471540db83d6003e0098531001e2ebc08d80231cde004c0078a3501b630140f78c1b092a07dc63140db8026003c5c880db027e2f3206dc35f001e30a40098b91175e14c408d80ad16ea3a0c73d85670ce216242bc806f0142014404580d506a60ecc2198c60801f0d7c00980510a62036c00781ef03ee096404380890ab210cc401832f1d860ecc15182ab066a38641e28bab17662eec63582f90b5217c212cc5310026096472f45a788422b8a12cc53104b215c42d345a98ce2181418584c306dd169e00980510a622eac5bf8e171776025c1ac808b0afa19842fa880305460aac5d8830705f20ecc1dd84331771096600980511c322eac70b8bbb012e0d6404585790ce2159c40182ab1d75003e29880db06be004c028800f010e02242ac843310063b0c1d982a3055638641e28bb117562ecc5d38c6b0062069c4ae805e801f0d7c009800f18622ecc60580971c320962007c35f01b614c40078571823606660118332801f0464009805117762eac5d38e7706b2025c0d3880305562ec41838ebd0aaa003c0cb4119802601440f9880300460aac4398bb117562ecc5d38e1700620c1c04b81a700be) (ReplayFast.packedGroup 6 0x2c9645f827110952c8625184a911760d9c456462587aa189258ec44108ad2c661b983d5073d2c56306867c962322dc135899b161f09442a3c54705392c2e0568114961312bc2a14afd89c614f2575c3831c1928d61c183a893cb0944297498988aa16b432142f38a6214f2174c2e9003e0bca4bfc4eb0a790bae023833f05560baa4aec42308792566209838307551dfe750862d08aa13441ce477d86e63a841ce477989f614f23bbc383075d1b96070851f07a11b8e16d86d187020eb235bc41f0a811a0e1c083aa8cf30b84232449b895e126a203c423080d19d633685288ce719942944671819a0eba334c44d0896009a330c3e3073a0acc1a3465f81920eaa32ec211053d196635b82650da1195e10884c88c9f01bc036863a8c9b199c32146459ca218f630d86670a5118ee221849c8c6f0dd4204463180360612317c415082118a602380808c4f18a40a286268c5318a466d814d1a3d18a60a58147029e3372313c149028e33f2310c2fb0c3f17f402f461989f6062a183c031060e0bec30ac5fd00b90f3e01d8080868b12a41a2409380820f3a01ac093006a0cec03b408b807e022a309c02f00bd183e20c84fd0a79181e20d853c8c0b0dd4201460387d20e047064601854a0be22fac025031517c60b4818a8aa305ac2a845ed89f214f22c3c5870aa117ae20c853c83370a9417d407580ea17ac2ba411f827a047c016819a8bd715ac02d4203812200cc0e782028bd30dd415c839c8b7716ec75c8286840701a410145e780aa386a2aac0570aa917960fd8c6c8bc301a475245db80d21df22eac0490309017e028805e80b7014402d406180a2018202ec05100b9018e0288062821b01ac086419580aa065203bc06900ed06ee03681ba85f7015c17d407580d201d2192c06f06490be602b82f885fb015c17e419780aa065a06ac05301a9035e02980d681b3014c06c40d380a6034a191c06f06451706334865c8b7f19a431d45b78cd2184a2dac6690bb516b6334862e8b5719d4300454d8cc215322d2c6610b49161633085848b5319c476245a38bd617522d0c5eb0b7d167e31486268b3b18a430f45978c5218522cac6290c1d164631486028b1f195c322458d8cae18f22c4c6570c61155e33c855682c719e40b1457f8cf218da2bec5e90c9d15ee2f486068a9719cc2a545798ce617b22b8c6730b45135e32f84d68aaf196426b42778bc209da0b1c5a102c500662ab80188aa3154400c454d8a9a00622a5c54b0031066e04a8051033515b628b8e0a875713f41d5440f8a62103a208c53108211036298840c88cb13ec23243b189fa0ec21d6c4fd07590ea627e83a8875f13f41d7452f89f214ba04dc31d0135156e0078b448ab3003c5a04553801e2cf22a4c00f1671136e0078b348803003c598435f801e2c921aac00f16410c860078b1c85ff003c58c4289801e2c52141c00f161d09660078b0a83cf003c58841c9801e2cb20dec59d02ad066e754805a824312a40ef411180da051c12f810d022206f208bc42f08620e2420841118d06165a076c6210bcd026e0f5801280e712bc6e44013802601cc06d8873022e386405680fd01170c640334073801e066c0398013001e022c59c8c3517ae03c404d829501ee320470c8b9916f2028c0298bd71d1e2d8408e81570b3a19842c680d507660edc30c8c82811701cc07681ef053e004c04580f101ee004c03981110296014c298811b01420d240e481e7024203520f3cbdb07660edc30c8bde8393004c5b0811d0222052c029806f0392026c14a8bfa8393004c029807303de04145b981f7050601fc11381e70243163c326857f02410446037807300263864719828906a22e5a045ce19001e2c9473f8b0f162a052c14a81111616028c0078e19161e014c037853116c204740ab859d0b3e1984326858d0afe035404583b306a610cc5a04111801e2c8459285331d322c240f081c904aa20d2076c00f0336003c0768b3917ae03dc12c40ed802601cc70c84ef09c6092414f8111020a01fc1908e1901da01bc144814b02423864076853116c2046c08e80a105fd0486037812085ff052c2bc857d0ce219842cd858d01a608ac6008bc11d0a16aa144ce1917062e340a0809b052a022c2bc86710b36055c08e8b6083cf028c069419b965a03dc62f843b179901ce0f4807281b7003c59440738802079c0098e1909de138c124807303da036c14e819b09d613bc0b7811700ce386427584ed06320c5c07e82b1015a009a08bc03d022d066e039810500fe386429a8533007e0f3c1a0819b1895045e29a8531022d066e0888591063e0bfc14440db80e603dc0788e1901da041403f85350a6213bc27584e30a6613b433b816f09b600ec033835f062e0f341588341085a009c2ac80a106aa303c5eb8c1f01b6066c5cc4355822216441aa831f0aa60a2424a822b17f90d7e01d80670a6a14cc128835f04220c5c1a0808289b714d409d8b6086bf00ec03384db09d6138c299831708ea1194245435581da01bc2c88349011615f4330858d01a60bfe1158bfd092a3052144c28912b1096621d8c80824b05e46e740ed80a601545c4408781163b9c2bc4073820a01fc0078b3903da2d1424a81e71641004e03981ef002607dc12c40138026317403981ef1836021c0fb8c63092a30a40078b2d0a6a14c429984c90986)))) (q (q (ReplayFast.packedGroup 6 0x175a62bc26b04e6099439a475984d609cc3ac4b4187a610d421d8b41073633125ecc5010a0e229a5ddc8b504d21c825d9cba70d852ea61f183d512292e9e13782630e252d165ec8439190d2c861f083e311cd1b6e45c82690e491b0e38a826911511af6460826311551ab638b8269115517962848c56858b0a9c16243c180aa2d1217ec09905f90c9e04c832680ef14141e04033806601da2a5c0550a9517862578b20846712ac2f2402b805617820b6c16d04651a8620e8c1e8d3b01ac5d9806d175207bc5d381f3177613ac271869c8d3f00ec033463d84a22d42003c46b000d164603485910c7a128c13286d48d3b11ac23a86588d370e0c348c0c9075d1a3e13582650d8516462c880688c8f0994369463d84ca09c434d459186ce16422d6c6430b43199c29345918b22129c25285a08b23164436d84a904e21a7a2d0c2710d391646138859109521b7432784430c8616b40ea86948b231a8432784430c8616b434781d582f2115a034c5910d6a01a435e81d506ce1ab20eac1d509521a6435d864f0886190c0e6859d8b5a115a2c8c0690d7a0754253869903fa1a42204c5050c7a36f2034c53b00d601bc03484a1093e1aec35686b50c9e191c2c8859d067a0acc15d82bf0d521abc2d086b3081236f41b886b10c930fa41d445a18a761aec24f86b50c9e191c2c8806f00d21284356833d05761aa415f86af0566190c333838307520f4c1f983e90d7e157435841d580d201b464186bd0946127c34c86bb0d6a193c32485a103aa05dc3484c838d76323432485a1191e320c32c4c8f991a190432884ad0989320e64686430b5a323c35f8c830d32129c25486b50d5a110c22a82bb09021aa2641cc8f0d7e1a44034806d03aa05dc6414c8d991e323435f4c8f991e01bc03686c109361aea647c6430cce384c3604c8d80de2e8c3278c858cb2320e23c86b487930fbc1e4461582ee2c72004c0210036062a001c0090006004430a423384660682640c165034131fe04b80068aab13d41234007800e15521e0c3d906e60f0263dc50f0a0a142c57f4c7595162a3c2568a92951712c42578a8a80eb00ac03a4c71972e1312381c7030e0e0afc3824c6188a2009a4f9c92b04ca27ca379c50118c101d604680748dcf1b9c37986f902f21c1a379c17502ee1c82373c6e70de605ec3744c6d8962150c33e85b50b7e08b4269846e98d7396c17c4bd78a0611045eb852682d705ac2934c6789be13641e84c619c0615022f3c15b0bcd317e0c284649697387c2de8b4a80b70dd402d46758a0a0ef42cb86748a9701b40af854a98bb147c12441cf89e20eba03bc1cf00ed316e335852a832b056c0ca4c57896211b22aec5050a51016e2ae839c800b025c0d385a91012159c002805a98a72cd47094c4b894614f22f3c1a30bcd07160e28354988b026c2a44c418606327a61eccb10622369a2fbc52502d7155c331400d8bee396c0b58e61001a035261ac5d1046e06b2088c15f0221309627884e50799308e249849108921192610c5010a81307e254807d068d1886209853c802f30546504007802e001c3104c1d8882115260dc3731c01306610882a0982b0c2c1888d8c981f08546074307854a0c1a609c2790491303e2208b1d0a2206da605c4870315301620b853c8bd712842f54bfd895237aa2aac555032d2fee20b813a860b0a9418282f897ef056c0cb4323803e00946df83ac858b0d2419b8323058a17fe2f785fe86570aac1954be1855e13da2bec57d09792f7e13588ba8c3b163c30e4bdb84960a725ebc6650c5a11525eac51f09ed2f362698224978b0af45e0c44308a92ee615d8454899f133c2c484570996134c2938e050449133e2e8866b044a133c2934b2188462c8426884cd176b125c71085409643108c5908baa97630af43bf4baf8a3e0f1a4c4c4af0886262424b4bab8846100a5d1c4ad088e125a5d0c4a900fa07825cfc2d105be009a5ccc1fb09892e5e2d68652972302e41124b8d87ee14ba5c5c17708b9135e26b8b898b2a0e725c3c49f0a792e0e18f8dbc96ff10741a143cb87de0f2a5bcc53b03c12dd6283852696e7146c1e64b6f850237225b3c17716c7110c22b422b9a92339c1158d4496bb0c7c2014b59836a0c7c6b58ceb045635725aacde50cf919be2b1866e8bb700ac02e8ea30bb52d4628b83f10a5d2d360238082969701b42c04b4980de0d4c2d44b45829e39825a0cb41086a10ec69e4b419b5a10e469d4b3d8a12150a59ace970cc52cc62218dce965b0dd42024b299b9a149a326c64d0931187e262855f0cd5185630a82f885fb0d2c185861f05f920260298808810b119425284a70109039605880e496431674340861d0b1e12bc24b84cb0a812c4620e807d027513fe28c84ff04c609a413282671622145c26c84e3161e231c38a8899101e0a0474f867b1d421774590853d094612a4468836711852c8620d841d082e23144618b2d11912c4658788d489ff2c3c28c851709b2138c59484ff04da09bc135880d0e2622c444b827f1d3e19ec75085dd164214f420d841d082e22bc4568b2d116513fe59488a904e220d413987350a2e265428a8b1109fe13642718425166a150433d8ea10bba2cc429e84a30952267c59cc36713212cd625a899c9663106c20e8417132626444cb8b2d86e60f541ce83371b792ca64d1826b117d) (q (ReplayFast.packedGroup 6 0x57c5a54f63813e130c43045f78a0e17da6e6c5251b9a2d8a638c1ff18e22d8a3c7c1790f1d144e10a85130b813d861bf821b0cb51a0e1f586829e1b2204138892c9deb3bd41388f0c9deb3bd44124f1b883a3c6a2cec1050809071e22184c5038e07342ce8f5a9e6309ac7984f599eb223427afc423084a2b427aec0c907ee0eaa793c4231e4d3d6e22184989c6b12d471a4f5984e221527abc4470a2212b47aac19308dd3d4e07481349ea30b5c79442ad855a0cca30ec61d092d3d1601283929e2337d41174ee79e8a3c426f7cdef1dce232a788cf1111813d161358f449dc30af446b485390a63b826f7c26d1bdd191628286449e9f12c479c4f4d87160ac27a5c38b09ed3d262578f249e8f0c7415983409e8b09b44084f438c36183471c4f41884a391a50cc36706c6286279fc36706c629da79ec4af1d05383e2808e0f1e55377615c8ddc8b0f041409a4219843608642c380be8b7305742a685b91c3d3be647c836311cd31760708c5c8f270dd43c9464d8c9a149a42bc8571df13cee2868542998b1074252807b198929ee1f38a7a9e7307f47924c6d8a1a31b2590c3e112e12ade10a8507045924d6281893494ff29fc47383e1120d29fe59083e711b129e61f38a0c94e329fc5388ab707b629e279bc5010a0e140c4c34c5f804a007c2258c5e9e6b0d9c1b588d69d5f3abc49d4f3387ba236a485c90b1246108448b490b884a108c4854f31904209b44684d39886a10ec69c4f2f9a6e10e46d14f2d8562009a5c3c4fb170d3cae2578c208bc30c7c2f04e4980a63922543c36706c62a1a548c36706c62a42794c41b01920fd41d84f27884a28f22d0c5a10ca53c9630f8e129e4710941ee86f29e4310ac2a04f1f82d2061278ec27110ed39be1c08e6e90a709ac4294edd81920ec2385c70b1db93c6e25085ec9dbb3b743924f1984fe3a7a737c3eb1cdd3be677c88d29e2f147422884f69e2b05ec0bc87968d23106c3484f0f89e2139c7874f13883201ec17183469e2309c4426478f82f61e3a787c19d08e93c360bb87b29e1737342924f0987ea0eaa783c4130706013402483ae855f127c15747eb82f61faa32bc4a30cad3c1622181250fa93b965948bc09c433b7c7108efe9dc33b9440f4edb857a2f145c4cb890c651bfe37f8eda8f0b05ec0bc87849db73b6c77046ff84d609cc37f470784e61c1a385c27104e61c2a781c3e1057a0e7242bc26b10ad3c0602682ee9dff12d428485408bef08542fb4efd857e1dfa77dc1771b9d215e13888569df309b44114ef79dee09ac13888589def209413688d48fd705d43f5471b902a09d438d4ef582f21e62779c2750e213bc613a87229ddf09d4390457f8afe198a776c4410a06373a775c2150a22155a715c5970b2a142c1b984251c553ba613587209dcf09c44284ee584da233a732ce65119d3b8e4a084b512653b4676888d49c23384441246ff84e21bfa770c6f904da1c525f0c4ab09910ab61568be0855f009400f82ae9dbf111c25a84969db709bc76d470584e21c12383c2710e0d3b7613a881e90a709c44294edb84ea203a157c2af0556317a76bc04501013b560fd81de8ccf199c33e4ed1896a2332767c26b0ead3b3638c826f11850a6e125829a9d9705e43764ec9857e376a732ce6512753b1e1ba816a9d8b07e42644ec39d821a2613982650d113b0634382690d453af628d84749ca71ab41398eb28ebb1d7472946bd9d7a1af2338c41905c619c275ec26b04ca263a75dc26513613ade132899e9d570dd403e86609d53098c45b4ea584ca274a751c26513413a7613289a29d3309ac74bc265132d3a5645982631191279e13289e69d23085411242d985b21a82747c0e1079119861f186610a553a1620e85ec9d07143413f85429cf70abc1994661883a199475086609cf309a438f4e778a360f1a0b5c4470a0605aa737c517078d39ae2ca86329cd31c8c13788cc9ccf391c66eccdd0cf9199e3338dfc9ccb09fc4514e6388f6397e1b588e29cab13541cf475d84e609ac3ae4e538e5209bc46945ad8cca149a24dc49b0a0216b268fc6650a551d7e3af8d1e9c9b14b46484e478a1212c42a04e4184e61dd20eac44303a938fe58e84c500cb068c237404f80ca013a55fcabf15893236240892e8eb31d646464abf89622afa3afc27304d61d7a546c4af096a2a3271ec4af096a2b02558c423084a2ac271bc4af096a24c2538c3dd07ce29c2719c375175538b646488c511a623546f3c375175614046f34e2b873a0c0c1de4e25871a13da70dc0df07a1385e15e8e158efe1992706c2730ea9021e04f80869c17110c0924e05803e062a6f3cde70a4d380e1328a009bd737ac132826b132537ae45782631189379613188be9bab12b45614b35966a14a26d3c42508791b6e6fe85250a0a245a2ebc5d70db536362ca866d1bf935ae20a82f295172a2c5484d5d85b211926a4c4af10f1351602683469a7b1c9c13788d09a3f1cac13788d499fb0b94675c18308c933763338e12967b12c459e4cc585ca0d1a2cec59d0c8532c62808dce9767315c5d94c9f84d21c52647c8cb04de1c823a8cc8f04e609ac3a84c8f8e3609bc4624c8d8e4a09bc4674c87917609a43934a7f87c20f8c1ea8a7e8e77321c13282730e752d165a28bdd886a10ec5ee4c878e3609a44574c83926212d449f45d784e6) (ReplayFast.packedGroup 6 0x26366df83ae92e30114001884f030a008434d811b12d32534001495389da14f24a6c41b1be521de20d8edc8d37106c34d487587ce25a242fc36310bd1f3e43b84b510e903fe07f887910ad10ae2988b868007000c24f83d189f602ca179cdc904fa09b4212883c822f3b1c44a400380060bcc427849f022d044608889971c59045e20e8333068102de504827b1319000e05b80450006020a05bc0b7131e107424f884f129a119205bc49f109e11dc00182f308ca25c405b84eb0ef103fe131826d1ae902de27284f309e21a7c20e80b7098e07a40f5842f022e10bc1e883fb085603fc2118ad288573e9c558842b0a7e3cba215cda5085636ba1e8c42f06620f4472c86e501de254c4ce8d8b0f9e3e724cec34d0a7e34c46c28d611b0e327404e8ee2816f13240fb84ab03f210bc08b88571f4e02dc43c8e25175e2ac42158d3b052a35ea4b8c0031ded253673d834089d30ab41a042f38006213c24f8c5e822f0f4c1e38a708223294452f8e2114b103fe7cc827d1b4502de2808e131b8e253205ac0a50221000e0018461133902be0f984c880b7105c05740039f1a127c427846503020bcc27d800300b602ce2988c04815f0e44089832d0821016e0ed807900fa016c03e89a080b70cc44c7805b071a009a02dc9710d3e14d427b851f051a094c69a80b7004d000e24f884f08ca076c0c082f300f201f434f800300b60fec0138f8b015e02cc12980fe80b7105c277805b065a045c089802680b70cb47c940039342016c4c7869f076613a40138f8b01660a341298f9d19ea361405a8d19028a2d641a7800289d313a427a8fa7083e386c01342f39f1a0bca4b8cfab09910bce27d849f109e11dc2258af105e625c2771c46b060d25c603e897095e301f420b8af105620e2c4d04eaf97c23722215c42b04fa0ae421289ba9343263c7d4826b121626826bbc42511da0d8c46d49a19f4e2682578c417065d1f7657887dc92e3016c4c789711aee3e941328d899dc624e26bbc26b1f4e2db67578423096a246a5accf7104ca36224b8cd771b921bcc135827d084622ca02dce9d16da016c7d1496992d20f8c4b84af186c61f9a557c98d14122c0c5578b5915e12c8628e8f8b09ed25967ce89648f9f140429486f30cc6107c6e28f931299037e016805c816f0fec06f80c11f4202da215cf2704fa10aa3dcc7b90f9e09ec3ed47b7921238e449147b596421ed43db4fb1918a09944c94fad87ce269a4e9ca3904fa274a0dacf9f02ea20140da87cc9f3f22f40da89389d8f2c0c0da8a089c4b31741fd484f8d3e3e7c023884f01060cfc622841d170d21ee28f8e2490db212c44a888f10de21ec4448833042e3b1a427cf9f10da0cfc5a6484d9f5a21341b1884e9f5b098c7d64faf84ca203a7d6c83706c620e27c5c21d1f1521b624f8fad09910f8642f83e110d935d642184b51089000e6ba8c9d1b0e027c02880029f5b3e7c24f84fb008e020c20e8fab83f2004c29e4f9387123e4a7cfc46313393e2e10f8026964309fc14087ba800b015400249a1964209ac1b188e892cb2684140896495a71094569499d893e3e7c10681de92a7254c50d899d1f15254e4a98fa8931f263c6f34fa984c63e62529c42114a53e9e709866d0b3e3e9c21e4f9f83ae3e7c24f84c8933b1bcc6298963050226724b1c963096a2582469c8d30de63b44132899d933a12d44cd4ed19da2233a4a9ce1318a6198c13e827f1b8a254c77f89509f4f0a4c6294fa5940212d44fd4fa384c628227d0c0b101f13e7e24f81f3098e077a4a6c543129a15027cdc41b1b7e009c06283aa936b26d4131826b0f353e0613287ce936b3e043ce48e7936a09944734d7784d63dc253dcd7707c629ea7c6ca1b04d629fa6c4cd8913a53dc649084231f192536741827d084625326c4c9c7057226d2660cea5120d2db6590826b1ee20ae44744b2184d623ea54ccf9b13a9016e2958b6d00b63dc253cca9906c62aba03acca300ea3302372c6e507f510ae4d5842b1351252e13e827f129525e65908978943729e450d83e1147129e61f18a789aef2a641f08acc9a6b36246bb82951a693a8e469826b04c622f2469cea311a52dfe03e8b7e9f3b09fc13e89569f3709944844f99938e0d8c4da4a518846294274ece9d11a93e5e2da867c9f2b106c09d4345883a0d127c9c4170819263e132898f06c626427c8c9b706c627227becf351ef93e3e10b81931bbd3e364d18cdd1df13e2e50d836314513e2613289c49bcf23041b188c2934723a41b188fa932f09944cb89931bce268a7c3c391081d3e162818adc926b149c70989349f0709945024f8184ca1eea7bfc899050222a27bec8f71ef70d8c4724f7986d62a1c5344cdd99ba30827bbc26b14592db65b68a529eeb23047b9c443177112760d9849c80070c2c001449d863a12726accd4b1ab212546ad4f598886125a609c50b18252b461ba837315a13cc67988f588c3f12bc30f8dfc9ee328ec13589089edf09c447d4f6d85762e2a630c3dd156516660528598889f146c27b844f18c1304e3088dc506f610ac1df854501a2304a0e3c4af038d3bee2218efa966b140459a4c5b98b6115a333c6671d3d19161ee86449ed70acc7944f698f6609c43cc4f6784e224222e0c2150a1a170230bc6171659316e2c48c5a838f071c328862d0c822d8c0e58f5a9ecb))) (q (q (ReplayFast.packedGroup 6 0xe821dbc50d16aa37da00cc5fb00310d5e0288ed2840b027c102836f0af6172a12cc14d076e0962182c35706092b4e1a583b9060929660a08a589563025c02f4aaf81460df41df465f8836197a53cc41b01923c2252fc2170459296604a81571d02017251ac3e31bc127b62af8b988b43168426249eb9d063e5c6ef49a18c5a190458e899d9eb605c40d981de8efb37f43be8664932f110433d867d0cfe18b42df855f1c7d0d4e25381cf08c9057e25885031746111c24c8f2506a611bc0af898f813e2d2a4bcc45309150d1603e834492e3106c7ae4969895233f233cc4a50cf102461358ba68067024401947cf882e1f3a490c4131469234e0298e3a801b014c006487b862200c402e4875807e37e2439c62d08b921b617a8d9282ab055421e486587c60f9c53a485f8416079242bc4231bed21367c5887a8fbb0374123438789e6139412240b787060e1c08d40b5816e2992057c26511b9000e05a8003093e083405747bb84c609fc44b40758126328c6a88075034a358a057c0af03c104c60988a7e8dcb147c7a5408f8182023a22fcc7b1f0910ae7a18e32826309941f040ff84c6203205ac0b5026203fc42683d31f1a0b8476e42f387ce1e7a157c8fb038b09944e440ff81fe04c4001849f109a0b841a340ff81fe02d442b40ff81fe07120e8c53105e5071605a8ef6822309fc13e882681ff1f7407f81310006127c1a18003026203fc24f811108c60d1a088c131000602d421580ff02220abc24f84fb068e331422f81c510ca07440ba82671151074613387ba838b21940e283fb197607446a741c58a620714179cf8b0f6d071643282531a9a074465c411188ee127c088831d0685047e1af8013038a0bfa07fc0b51dee1b9405a811f08ee217c7d3841f1f263e9c07f853f05e5217e05a84770dca047c469841f1f26217a432cfaf1069217e2128d77109f09944ca484d816a1f746f3827110991f76135826304da20322e1c27b114d10ae2e181310855170e3ee81310006127c2e183428fbb07ac372801302622e1a3e7c1131f0d1ede1c48bd48dcb0abc19645d58dca2eba098c41b026202d47c64131816a107420b811f88ee3bdc4c7813110ae3e9c29f811e845709e46e440b5800602d424f841b0455170e1578332845713ec3e440b58006127c27d80b5045614f42e182110b8f38a414f45c3826e04ec74d85d48457000c115849f0422045e08b81e0845708ac2e38a7a8457107420b847704560a7413c85c28457107420b824b04561edc53c4631804218c205ac003093e13ec05a87c98a7a12565d6813683970aac013411f8de6108c08f81cb04ce20621f0c3e31f590cc6198844b0556119205ac41d082e127c00180b508ee125414e82790b8629ec53f811f07c1170e2e18131826237f443c86631b8a381c2118b6d04e21f3a24ac003092a29ec24f80b50b8f105c20e847714fe047c09844958006125424f80b5082e10742e1ca790a56199475085c30a9f099c2a7449584961252115c417083a08aa24ac49f000602d420b841d08ee08ae115813085d7248413289ea845708ac42742598146035205ac21103c9000e27d849f016a106c29e853109d6096433c832f000613ec24f841b0a7a13ac23280470cf20bac60c808285d7000c27d849f083614f434f801305fe0a5c1af84c70389096627d849f016a106c29e8df309da106c0968463075d04c624a82671f3102d6001849f023a09641758417083a04c409780b5098e2d3205ac49f08ee1194225844d098e02d410782a0898f08440dac1df022f07c414f40b586621a7c0e080b5052e3b1205ac29f098e07a4147824b016a03ec1e983fb0766045c3e485c7109e1f7424a81b502ea36246b6484f9b92314c08f8b6c8f931edc55788948f6f3cdc29286651d42170c133886c8b8f08ac3ee849502ea3be224ac85f10c908ae08f81cb0502099c4054117845601b408b84951932343c6928d5519d2332404a8349027a02944044117822e171c79b86728457331c6868d2319ce08ac64b80a50f91125624a884f04aa09c44244495823e09540e5c8ab06c622b208fc26504e235d441f842319b902d6125828f01a203bc05a811f14f629fc24a81cb07c309c41f041cb94f63cdc70988750cc60854788411f8f6e072c68e8ca91aca34dc08f8cd08397072c12a8f908f6f344c64d8d5f1a4e333408fc1a5023d072e3db81ca909f3e7c41141cb8396095440647b78396088c12a8d7519ad02d605a8a7b092a10ec6924495892a25e41408f98892b21d41f183e70502269a05acd4b1a8e35646658d11016a355a175c49f0d3e13ec29e84eb01b60bfc23282eb00260a5c1af8495026a03a43db41c583e207123dbc4e309da03d43db449585d6004c4398e9b1bb201f40e081c4837712540dd425988c61a7c24f84fb04b204c4096853d01b6138c27680f51ea61ede2a985e9879a29c212cc0030d3e096420e884f0a9708442a5829e8b8f3a842e182650f6e242447482b911f5170e4ea89ed136e17a44e4454b83f2195a12cceb1008a0a3c24f84c109f614f4298840106aa096401b85c7030a070c03e8211065e0d7c009854903ea0a9c19081351cfe21cc10380a10a96170a427c0450105000e001884f12d225c24bfce9d04d637924b8c41b093e13ec4bf846492d3000c20d884f008a25c40c08969025a) (ReplayFast.packedGroup 6 0x32b61a78e6096170d6423582fa95a7069c558400d801a0be2300c3030c01261e6eb8ad286af02641ab40878986021a4c2c06d1cc125861d5865f1615257e181830b195925461f18a3084db2e14133826d1151253e3ea8b3d0fe209f43e0427b92c227f413d898690b3261452a827b13e920d641a895f0502266241ac27f04fa253a414c96104fe09f44a84111822220a441a828110b10446088883304f6212a4b2c43519c902d64b280b499d311042384895912a0f8c4374ce7902633361328838970b09ac138826510690d0620e83408bb72fcc5c28bf10bb62da2626cb2f177e2cda61ac4fb02312fb60778b26979f04fc1dc80d8978f01b446945db8772001a178c04d05e1023604685da977f011c27d84fd055633323e3c5690ae600d23d5c7ab04ca1f1a404cbcb08763132016c4f909fa00b41ea83dd120d00b627d84f909fa0f541ee802c802b2024006801505f12ef64f0897d04f629223ebc79d0f0a1f5a5a6ca1504d6238258acb151c712af61b983d9073d2ace16d86488c3b0c7c30e840294b712a46e84a59894e07824c4c5fb0b0524ae61a8224913f12bc79c4775804a008c1104643894617b2289c37b063e144c3218496839f106417081cf0cf118be011838f022a18ba37bcf0b1781171e03e84a90422171c6e8468d868e0d0c159831d131117d60648b10822701f42548113004e082c75f8ba08bd3129c3bc430d894e0b9c67542cd889a060433c429786162fc208bc4fb09f2124a06bc099060d02c605180d6805b2af40bc87ee80331dd40bc86f6800f001c2f483d30172006407d84f9022e17a41f183d309f2001c00c80b90206094c2f4802d01621ec404a81a90876082c5e340b189f613e41f1892b0f6205dc411402d800e17a405c83d3003203ec27d8297005a02c214bc4f9022f03845d440bd809a17d4177402d87a602e400c8103000e17a401683d3017213e40818253073614dc1f180bd0416045a05ec4f90f62047427d8095017a2fbc2b08045031630ac0b28296817b13e43d8811d09f6011c0958bbd0ac2062c5e38165034e2efa04ac43b162500b61cd84f9005a0f8c394402d89f2094c05c853909f613f409d8b1100f202540168b2f162e17d417840078bd20e6c1e980b90032040c29c84f9017602f45f68253156633a409d8007059a2c4403c8094852f069c603409589f60a5c5f78bcf165e31940ed818b012a0a7c6158165061a07e4603889f18dd0a5e14784fb09fa14dc17882e9004a0c040c58a59052e1a32166c4fb0163061c673400787a603ec52d80e50a7204ec27c810304a613ec26e8007053e083c0f481ed1d7a122a003c21509f2094c5ee829704f205c405880d109ba138427c84fd0a6e107c0f881df03ea07e40b78007008e2d3401382cd076e29ea003cbcf180e31bc5978c65012a0c340d2800699d317a427c80bb07c609943a44bed81720f4c00c8103049603ec07085e909f20f8c1358a4695672acc2f44a59962e2ef452c8bec956713e41f1826512ad227e0d380068bd30f4c05c801901f6040c559889f0bd213f413289488bd313f407085e8913f13f447e80e1113d2ace1e984d909f213f426f8ab311fa241c1e38507083e149c3318dc51212381c14088ae95672acc27c84fd1d49339e21d8bbc956708541e980b9003203ec06885070a4e198c6fa8231045e09e455947eb8fd613ec27e8ce70f151fae27d84fd0fd52ace13884f90206089c129829f031e2acc5e184fd0cba1e2c0c9886a978713ec27c848a9567137426c81ed08e917a61258f76803300641cd843b07a6136427c84fd09be2f2c5e780eb062e17a200cc3d309b2137c00c8ab308762f2c07583cc956713ec27e87e9156605e447e401988760f4c27d84d909f213f426f8bcb177a03ac01f8b810316014c051815902ce2f0c0368bd3079a29c418b8bcf006e2b4c152801899cf05e44344cdb82ee2052668c2231dd906de0db8454999b0cfc1784ccb88823baa43dc09910f533262888f548c9b111c256864c998f06cc76a4cbb83f6163a303c4fd0c0d32e63bf86729947106417083a8909b2134013466f8502141c52f866f1c25103620a840c94bf064c52f4c9d86960d3c6c04203852a080a610c381021f147c087462189fa14c43104887884630822ffc41b110d0a9e15383250bfe0b1a041c03b0105326e420880d02f21e0a64cc5011dc92f165e283e51e152d761bd8b5c893312bc24c4c9788360eba324c3810c91296e29c813492c3296c4cd828112c1001e1ac80068b07050404e858298f71ff43d8817b0f2d317e0ba817712553016759871697ab148c2494baf8282336a5d6cb6103cd0d46154835105f52e9e18e840c97470994423423f847e08e414c4b3d9a723cba32ac4b1167a07fc32a455180a601541184541846203540298550884f12cc2138540820303840804b99884210f2333c3dd0ccd2e1e1b983d91b1a0e7a5b6c503096a150206ac22d0462052c06a4b598a62105c2f64b5589622dba4cec4af1dca0cdc7ac48879b7e0ea22ddc58d0cfd0e360a7888684bb0e341e6415f895e14042238e131b92337479c86650cd6053c320858d093211b402b825502bd058612e81610b76387a443c09f069a221a2c7c4430b12163c4ce8456845712bc115829f03f63c92578c04d03951df61ec877c8b9718b4750845d0446)) (q (ReplayFast.packedGroup 6 0x1bcc28585250cda167c2598b35051e1ae435d8227087a0db40a185a90516166c75c8113050d056e02e89111276142c2128109126e0dac4718481035d055e02e89110a0a0f7448e815b11ea1494332866d0bba167c6de8e5117320c7457d812309522dfc392411384d2055a02ec3c300ba0f8c13e405d821224dc31e8939022614c449d805d123a108c644836b0ab20c644714113877a2bec31e893900ba06f43928109126e093449d8dfd0cca3a842ee81cd123a0e247c98329083a103c31684a900fa082c0898ba103ca07cc0f7817103063af4493843f08ad073620e842306d6238c20281cc877b1eb431e8939021224dc49781bd0e4a093420e893b09623ce440f84a90a7a13ec245437d8a22297a126c8f502b704241b3893682132bec32e85d7021224440ad891d049a109449d424d95f6128c5ac89391a72240c08e810912220a3c05f415b84f20424488815b15f60ff42108657183212ac217837d127211f4580824d0f5a07dc4978d670326228a1bec879127504261be88e302120f0a1bec48912720df41f183c286fb2bec1088485124e175c2448939094611fc4978e09088219943168b1d08aa05c415981e500fa23d477e890306bb106c324410984fa0d7408489271762347a084c35d021219947048477125d0426291836311ea1774750835d06020df44818bb1124e24ec27d80030e4a042420a891d0f26049c6f6437d95f613f420c85c702110d761f3827d8c7a24e20dec11d0bad06767288123173102fe1b9850507c614a451a86650cc63a843088abd1bb60efc5578037027e02fc04e85850379017620f893b0a0201720adc3dd07b624e424488e282ab1284310405d80ba0ecc216893b0d721aec0ad8937033a238c0aa893907ba199c2ae86f30cc612cc258861105ba0fd413e42dd87ba157433186110de612c425986670d721aec1b388f515d609f648183730efa28d41de85830bf6066a0aac19d11c6056c49b893b07f2055446789e5035f121c49787ad132e249a0aac19d11c6056c49b805d076610b40d7867b0d023a842cf836702aa23d20d7c93b1e8232320aac28f035e240c1ea8b1902aa02e43928b1110a506be0d88758833b056c1b5893682b701741d9842d12761ae435d84c1035e238c1ed819d0e4a09f42cb859f1c56055421e8903119e05440a988b905ba24e433386f302b60a046568e4306f90b7647183db08fa0fdc128886d125d09f629886330cda1b6c49c848308fa249c49787ad088218545dc881f11ea128c20a85ec833b06bc47185311276105c0ce848308fa249c49787ad04fa18cc30a8643103d09f61ed85971c563804481837112e106be1d9893b091211fc2428939125e1eb449383dd0aba198c0d78dc51aad06c61c18a78833b24e41ee855d0cda24ec26083010006249c715890307061a4415986b90d762f5c0ad417d81960b741d6405d80ba24440ce893902fa18f45a88e6482fb24ec488805d02fa24bc0ce89390f5a151433e85b50c7a2d4446788a31f1e22e20cec19d12763374255865715f506be3798e090956199431686150cae207a0cec93b119e314c13e88b882fb130435c86bb08ce11fc23e88e31272056e1f38dfd0cda167c59a86f306ba10f42be858280bb244449d893700ba249c0ad893902fa398c497417d89621bcc1e983e3120634641b388f482b724dc2438e5e80bb244449b817d125e1eb402e83c2828306740b7405d926e24ec1b588e306ce23d41b0836d0d721aec2b8848112722cd43798dfd15f6130c332866b0cda3a843bf82370b3e0acc15b82c3087a1a840a087251cc204ac2b5839f00ba0de40d781b102b6388a2b8c3e3090224e20e6c603120505f649d8e470962265c2208d770cf619f433f83610c5a16fc2af8b1d08aa11bc26280390c02056c2f98571039a05f2582c509132f12c44cb8e468b0f0b3c1d4440586ea37b420280b90b0d279628a89e48213042439282750a7a12a440f4b0388823322580c52d1831159615f8ec91cd61152084c7250a622d842b288b9021224721e1c9031be2175a1bece0105ea0df406983c295f72e9440f4af995f22bec25a8b0095f312bc2588af895ff2bfc58284ad1605362622384b508dd050e0a181411669361e0ba81771251361624280029aef110472385bb0bc9091e20c83a8848b09140fa82469aeb11046984d6d810603e2311c5dd0c4604ac21e4d6581d20f32424c2651091358e2df8cc89ac320546afc26510750dbe1a5836e96a3093c5a84d5987ba37326abc911119e22e413e8e9e9aab09943e547c584ca1f126a8cf831279353e49f8265140d35364d9826511c90e9e06683a71e59352e46b8d47857e236269dc4af1eb504e60248045027134e625186208087010c0404bcd87de0f324adc94b12b52a1e7bc8a87154910261ee8408923718b42e78bcd08ad16ce48c87a71032185448d41ff8a4e07fc2d94d378a4e2f440d64d31857e1152693c4a903c934967af8aee9a47139c27a82449a3b0e0c2808959075e0f4c15986f69a330e046514d13894e1192176c2ed008e04ea2cec59d026934461ec8ec89a1f3b9415986a095fb136457e4d0d89522dfa19fc33f06552fee5fd811a945b0f741f18a2c99fb00c4188806099eb0d2c09f8309077233d4008801499eb0c2409f83b90019066e1a58303033533ae10e8f0f1e2d) (ReplayFast.packedGroup 6 0x19f20c2c34b060d05b60d18b1a828b324421c8ca4825b064c63640e788261dda06cc4a70c0d034e28184ad0b4102c603e8d26814f1c1c777881a81431c3413988208117022c4d283671365022e1b1836b138901660728d6c807f106c1d8401f87c62052006c00d07bd005625084c880230c0c11f400d83de00fc0b2889101ce00540a6808b01620c5c1808165007e07a4640822700220d3400f83bb001a036404f809d0b2634b40698d28803f007c04f823c803f0d340a680a70872342200ac08b0162039c01f8165031e02843db8c8118160162008c01f025a061452c818a801b0054008800c80b303c406885a9007e05c402c818b090a05b200fc0ad0236009c490801e814f01ac72440a1807e0594448808b01e202c407380d1062e00fc0b281e9190207bc0fa81f7039a16a411d8d99013e089c07880a1014e02b408d840b1a86100c6db40a7813e03440a281a1014e0d2c6cb40a780a6234c73080a71c8634845e78d0a834301b40358d16814303c40688387044e0ac43be8027014202b40a288d30862068211dc23b1b0508f604e8d2a834301b40358d1481a717ec18240b181e6022e04580b1047a1edc01f816503160164243848502e2063c0b640b1834205943db81f703de320401f818b08a6089c0fa81e901ce0c5c18080b11b0233546d08d711b56027c051839b006e052c3a380d30efa162c2bc82c905960a8c19a832c81630ee405889871b3a35f46b7814b013e01b41a58014816302c406c814b19a508f60b287b7190200fc07380d1186a08f20d0c1650f6e320407380d1007e30d40d0823d8a3e0f3461284ed09ea08f20d0c1650f6e320401f818b08a6089c0f480e7062e0c040b8818f00b2121c24281a10c660c8c142829b17a214920d0c1f703ea07bc6c18da519ae35cc6da834b013e052c051806d03410c8e0fa83230722052c1ac81ef098635a46678d7b00da028c01b82a50342034c1b4858b0af20b1a1c8c4c31af10c8e2618d7e853706b440042958a0a131a120c281133d08fe1528118847b1b94426423b8ef634ba0b6c633050a05b411d8d4f096a2eda11dcd37096212b4403416d9a6e1eaa08cc05706b23972073c0e7090a0462073c1650f6e32040b6851f0862146411d84e509ce039c0fb81f503de07a40458317060208f44908240847b122c218829500460ac408d832f0c4e0cd46518825047e08f403684351a061eb467f429583fe0906412881f047f10d467841ff81960eb20b6c0e702ca1edc640808b007e30d40c5846103fe08fc0b68391085d08fe2d48430847b33bc3a78cec83ff059401f87b703ea039c0c58485181607a40458317079207fc21b843b167a0a5467241ff82ca07dc0fa8c8103d200fc14d81ff091608f43198a4714ca1094682423d945a0f744908dbf194629245228a3d1486178450f41ff9a0633ec6808cf1098614fc53140e782ca1edc0fb81f5190207a40458317007e30d40b8818f01ce03ac120823d047e0374070818b0cd2009c243848507220c8c21981ff0c020a1451685250cc637143088859106a0dcc1bd8a2e90b329245228a41147a12c44434835877e3c9c52946018c6628e4523860107aa36e20ffcb3d1a6a2d0436d894f03fe274c56641ff850a07fa164c39b006e0b223dbc03f0f6d10de20f8835086e2592429c5051ab110ee66f843b19e10e462988390906b10e4671439189ee0e3e1c8838e904b3404679874f1a09207e67c874f19ed0e3e1c780268f6f059444847ad80ae021a3bec34b069e0d246d8477b880636023a7c4c30db51d1e0a58bc6823300fc08c4725849e14645c6464d8a06193237ec045031515f6766826b0af91b8e13482650e511b6e55a8ae107aa2b220a3cad9084a2bda0a2c147028a04fc0a58d06828f1b6c09e814719c11b6e5d78cd88d7729ac54d82bd15511ae61858c7e88b311040bc84588d03108c2108a80892f0cdc24b467f84e609c437e466782ee05e44124087869e021a099cbfb026518ce57c8afe8c5f1424756460194a22992019c0331c8a39b22f5c3e31bd9171e0b88d128b87094c07e45b583d63b1200fc023003e033a2d4c51f079a073669181f5039902ee45f874b017627522cdc5c3117d165e27982448b0b0f8c4dc457d84e61d3a1dbc41f01a20eda2b8c2730ef515ae41a88588823321c13282730e8d045608a84108abb0a0474f4555850237da2a2c90d04ca275a28dc51b116209a438e451b84e6099439e44c78a0e14044be44b389fa17aa22fc9df04ca2452065c0c30196009a22bc5091b11103e1eb8e2a880b146c5e64403813a33d2194c3290c5d05f61fa817c87870d2c300426d838609b21dac3ed18410c161da8304877b0fa437142858a460a121b6c4a3098d0d061a78f62861f03247ca42dd8a621eda142c50108bd09f610e8f1684ef29f42128a88849b061c0c5816716f106860d0822711a507362738554837b06f4184895e837b30f41878313195506be18b86a082b70afc1f18cb882af100c18e834082873854295405d80ba2d92089c4a30c0d04262da822c80bb0174488810907ba056c49c410980ba244449d842502b624e40848b350226228c1428281126e1bcc28585250cda167c2598157051e1ae435d836b087a0db447185a915f6070c16e827702560fd45c389028227042449b893b02b624e402e8911084a))))) (q (q (q (ReplayFast.packedGroup 6 0x2be3ea81b1015e148c463816b094a000c460807d0cc20dcc507836b14892306798836b1dcd05ae0578a2d0faa06c446387070a0e149433186110cd616343328ea106e605ac6ee8229144611dc49b416b925e230423b821502d62852463c523141a000c1b58a368fab06c40578fb10e0e0dcc23d87d506e6233425b816a8fab11ec10a826502d6266a2d6c485146e1f5423d8f57146506c628380af036228b407f85250cca19041e4807d095228c451f83730cc106c60578a2d1172141c29286651d4218b45b188c7044609944c985250cca3a841d68abd143d02be28380af1b7616b479482b3036218b42ee8bc1127102be28385250cca1774064892712b200fc15986f7015e24e67a8874d144228fc5c18a4a924f0fd4057c41b09fa148c057800312720b8425289530d2102be0648945015e249c5888dee815f148c05749458a0e149433285dd083603244a2892706c628824a2ca0f1426282c50e84251a3a2d74508493b983e03fa49cc92f06c624de1b58a26925f286450549278a0e1494332862d0836110c7728f7305661a441b880ff0bee307c461491d856602e401f44b7842a12da48ac2d900050bd6223819305ea11c2361cc570d85033606680c50cd124460fb84c883971a840e58d0c901f3c6449647d3915e0eb445647d184e63b2a1aecbc10566110c28387d106ba1f4c09288c302b623123e9c7d5075a1f4a3e8c4430fa204947ba88c28fa31f4c7b987d08f0b1e143eb8177101d231e46388c31a222312481c79d1da2332247fc9ef075a270a406c80d1d0624fa326c829119912de10b88a8893b3dcc2be44959c1a232a114c3730a0e08a21e4cdcd08861bdc17bc17105660b2a114c44702d60bd4238822900ed06ce22384b705ee11b2069c64d0366034a1d3c3e30791016e011805a807b14d424a403b8a6a00ec01e813a874b0e941d34345816e2582093c523024d0b2e165849d068923d6164875e84b72cc402e410d84b60432471ce13059219aa46fc90504ca2742469c8d3102a099c45748d384e2357a467c8cf1d6e2342467c26317bd22e632b899904ca232a406cc8300b91c4e40687130df122d61f187a2903f24041ec890e8e27099c389470584e61c1237dc273103e1bea452cad107391d5673482731d9d0c8e1918ee90ea9161e1f486d081970fd41d583f50b0e032a451c3e311fd226e75488cc90530994135899a8e030f8c380427b905209ea448c3e318c11d3e278874f0cd122261388267116921b6134884290b30f8c561484f87c624022a7c54f16492136426826704ca202a426c82704e2225a420c3e312f520d63db881b916a099c40d40ff970a09b407f880e901b09d4134880c90570fd44904825857e28aa40fc2711de520063bf87828c1f12a4307477d8efa1f6a3eec8a504ca255202ccdf1019204ec02c81348fb7208413388ba8f5b20c413389548e4f38e448f40a181421eb413a87268f6f099413888408f231e4413887a88e8f07bc3a34049808a012409d476385aa1d8a3d6c27101411e0e40e8267116d1dfe138826510851df61388ba28ef73b7c20f8ba68a5314a43328ea10b9e395411247779aaa1eba2e0c3e30b811d8e22482e704851d3e0628c968e9b0b6c794474783d2077a386c3dd13951c1e42788c68e030f7455c46e585ce19a2339c3ed1a31195e131826b11690b3e1678f9a8c4f222413389fc8c4b189413282710f0518963cd82670f01188e13287b28c2f1e3c3d3460984ca24b2300c4fd09ee14d41d5424389fa36fc59041b98372090a2e0c3dd0fd116a6555805c870b1ecc13587da85c710641c28dbf01960b8c1d8459383be1bf40f0458b84ce27e205fc425017d14fe496843384ca27d210fc21f0fb90c8e137827311950bb61c5844e839b3cfc53341318172325a093c0af180a09a409380af8d7a10cc09880af07a6032432f82ed09da12ca057ce8d1bfa198c6e28323039a0a0442b80af1a720da20e6ce8d135a26c4221850103990c8e4a283231a72099c41543239bfa198c6e2896b110e099c2558657105504c609884330d7a14fc7468323050221e4255826704ca195c408432388661af44d689a70b1607c40f583c9134a2e84191458b8cba0c8a219c8e71ca614fc2c583690866099447488e50b260f4c06484ce8b270a042c9443386d226b421988aa899f0bb403e8f94886716a405c8433099d16a6588808a8b17239c2c5826511d2239444d828114fe164e6a4805c8b170da44d689a71366251445589b70a1a09cc70987370cca0f8432083ad0efe26941598345063a26c42578f58859312bc16441cd839a22aa29fc89b04ca251228cc37b19950ce628c8339066e32f228ccd8f067632fa176c41b07560ec41c282ec880709942014387870e1ef2263c4c704e609d440844c78e2e09c438044558c72332221dc4370e9a09cc460443784d609bc38b443591c209cc3b141b3836607ec5d0443382f21ef2205c4d11a61100e138883687930afc0ad84cb099a2e2422a43b98cd627b414f43ad9dfa19ca1c8c179181d0da61b48322870f09943cf436984ce09944084323906e09c445541278e6e09cc45541238842049c6f686250c12048c30b4127824e188c59642cb895201f40f142c98abe32ec26242b184ca017214dc0211e8908f64d3826511b108ee13288de839b04943de41a18b82) (q (ReplayFast.packedGroup 6 0x3492160cc15188108865458a92839f393464a419987c60f9c53b410785c21d3a07ec57f0a4d034e316864117823d1c7ac40c181622e843508d0d02ce2bc43e7819880eb01d41a9403f807e030444c82651285030613580af84c6225a052c4d1074100fe01f85a88123102c2e54077839e0b8416680758306263201fc0ff00ea0244283803f0a4e198c6e280fc80eb00fc03b8075012209ac13188bb01a622dc23d836b0d79024604886ff0e3a0292048c077007e029429189150121029607f807580ee00fc04885071a1e22e201fc0ff0d8601dc20e80af007e14c42f4403f818200fc03b8107015e08842918673014a11ec50d825300e90306283803f00ee02bc110852707a6030458842218ce63ec2057c077020e02bc28384951b8212a429388f50cd502be01f80770a0e0884057422988863b9417b8b62814b141c2938663095202940698eab1499088628385270cca190425b88b908863b941e483970cb502be6f880af1461041e07f81070a4636143614107845201dc1108507020e12543a883e31b9a1f444544229807e01dc11083ed08320e041d482b30c06141c24a843b07ce1bda110c20d016205c428385270cca18b45b188b8821b111c25a8cc881fb09ac69e8f3d0ebd030e23d88e8814b28dc4688a4f05b2295a03bc07701fa1bfa03bc0fd0386029401f85070afa01dc137826b04c6149c1f383e30cd610dc3a8858d01861c8423d8755090a1ba47ab8d3c8187141c29386650c8218b4342845308863b945b182f505820ad4171407781fa15f4052803f0a0e0f9c1f1843b0ea20e040be8077092a0ef416d847b044202e406187550a4e19942e78641021a0c7c76f875e80ef03f405283e30ea20f4c28385270cca041c77282b3124201da083c265193d01de2be82b50c5a2d8c01c81c30fa219042ee87150d4a232418f807706fe041c6e540fd814a00fc6f8822901f90d761f188ea84530f8c131826b115d03f6052803f1be2141c07e85271be2148c50d83e30cd616346f885ac81fb141c4a883e3015f3c1446240a581fe02bc05280fd04d615f41b38d3d090a08a207ec0af0386029407e803e85eb0fb42838921056609ac7728c8e81fb370c33286410c5a141c137826b04c615f4191849d0d0a110c07e86f71b9a0fbc1598039056a2484171c71f063e3d8403b42d9888e0dd477540af815e02946e1866b0b1a09ac16c82e311ee3cd423d88c085c70b64052875705b2029413580af1b86198c6e2847b06ce203216cc71d015f029401f82d904c609ac05788ac85b3098c1358df1115d02be28383ad0cad029607f80af0afa0294114c363087506c62538620814b02bc28385250cd61634052847b090a06c2110c413156502be28385250cca3a8433180a5007e02bc25b814904360dd471c8557088e193423d86bd0572230c132899084373a5c4644149894e0f42060c66b0b1a199475085cf09f602e406080c707460e7c6f682b306e2134408685310cd2344c0b881810442113c7488903119904364648e910cd2171a057cdf11f61029607f803f0a0e0294057849501fb1d441d6857c815f22e428385250cca18b41ae40a5838600fc6f885070afa149419186650dee18b4159849d1056141c37b82b51b9a00e429286650c82110c33180a504e609a435288c9063e01dc1bf821b0aad029628386f7056a373401c85250cca1904221868b0e2a1d4c13285f7063e0dfc03bc64f0b7218ea01fc67500ee00fc05782b707ce3ccc3a686ec80ef00fc05782f500ee19d428385270cd6163469e826f06d61c5c23d87231eae1ba203bc07705c600fc07f852304a60b641fd807580ea118c350407580fa070c08e80b10d4207a403a407785ea02bc03b826b0fa501de17a88c70a460b8c1fd811d0a0e02bc29386630c221994750867504c61f544078ddb06e62af405c822908ce094c07e80d101ca01dc1df8d1b03360524052810c8453141c3ea85270cca3a84407822906ce377447248c785ea00fc057826b08f6098c45d85070a4e19ac2c68367118323cc7ab87a0901f23b41b389128fab23ac3adc36712090bd63ea803f0a0e02bc293866b0b1a19d43ad847704de0bd438b47d58e3a00fa114c5070a4e198c308866b0b1a23ac47688d7045223ca3adc485007d1c762918d8485c719d401f80af0e3a1d6c3ea826f0dfe34f4171836b07ea1c5a3eac75b05c2106449d475b8eb61f4e69e83670af91d6e3a6875784c6022a38ec675007e02bc29182190ead0bd638e872305ea1ba23abc26f0a0e149c3318dc50e3a3c6439542198e9a000a01fc0af007e086413582b787c60f7447e4219807e02bc15b8675191e141c29386650c82110c37b8dcd0c9e00e428385270cca3a84331826f0ea21a1410c871c856f1d5c45c421986e60adc55e82190aad1d5e01f8507015e149c332826b1b9a05c437b82b30c82110c13180ff05961f4a33ac26b015d19867948bd4807f02bc330809107a6141c29386631b8a032401f82b31dca19d2330c0af0122141c29386631b8a198433ac26b101e2432330c0c90a0e149c3318dc50dee0acc13586611e521a44073837112163c6433a830311d11bb613783dd0e391986131826b116106c6330827303622342171c2cd05c6328a057c0af0d85127621d849d06451986376875b1eae1d5a0d8c79d1eae23320b5c2811a91) (ReplayFast.packedGroup 6 0x213437f82710dde2e6a06cc1f9053d031e45182710bed023e3168c1d08ba1b9c13a886c809f013c22481cd094e036428e821d03be07b40cf8474809f04040cc81cd009e0b6c1a9404f82020734253819901b2013c0e684a7018e036c06c87470332023c1e980dd01c60b7c1688f8b173e19a40df816e81c7147c071825c81bb2ad451687010b8209ac18b408f82020734253819901b20524027cd130e8e13ac2f48d1309ca13cc27884a7009e19a406e808f049204bc0f881e28293073408080c7056605240b5852a818f12140cc407981c60912027c079018e013a0e6c0db01fd066608085231b0a1242081c38107da07fa080cbb301b7036c23d80db02021d341e840cd89e2033464b410181b20f4406d81cd05aa129c0818279067a07ec0a48101043e0acc19882850a4a199433586631d42157c6e28198843f129c125846503d2139410f875483330a141738e391bb6229456a8b09159d040612583ef0a3e0384080859703310cc655a870107921704132831780ba057c40f42e78746131446f42d58662073624280da83330c5c232410397b6036206dc0db07a60364291833d07a2000c08184a7184638740e682e705aa0f840eb8f9b004215f2081c0db07a60f44291800301b203e4291819910ca08ac53d40f98496032418780830205036e1e880d90a46000c06d8499094e308c70e84b901f115f63aa80270282124207cc24b0192253444680f88973129c61182d505ce13ec298805b07061d54590849081b7148c1e88003067a07ec27d8499094e308c159885f00e202cc06d89a304ca3e42179cb4700b9036e6fe86650b563a84179861f01b5126629183d100060cf40fd877d0a9e187c24ac70500b90f86253885e87a31934105833c843b14740f781f308e9050610e8140838307040f98cea86630cc43be439d86d60da219ece2f01b107361e98a710203092c080416b8cca073475082650739036606c871b0fba19d4132857c81b7017419e82651385036601f80db01b20f44260816b08f60f821e8c36d0eed0cf62608a9085e706641e8833d15220c7c543416b892a099402e87b305e605aa24ac7bf06ca1ef21f0c7ab092a2d54311439d8ece1d5a198c72f0e2907363328ea10e4e19fa06dc62501b3141c36186ed039a1d4406d839d094e0cc429386631bea03621cec74d04e20f741f38df110b5036e3a886c3039a1c6c37685070a4a198c6fa871d094e0cc406cc0db01b10d4e20d8d13019a0d4a0e6c71b0dda073413283e0839b1cb438d86ed039a344c224839d04ca169a1cec5070a4a199437682150e5a0734689843f0cb611243a884b906ea0d9c551849d1541073625c87510e5a141c38d8093073a126423d81cd06d6299a0e6c365039912662918491097e0e8c18a85a1196e06a46ad439d8566149433286411d42129c1ce8e3909a20d9c5518aa70c3e331c24c44b98e5a1bb43a8871b0a0e149433282150ebe0acc689843f089212e432d475f8a0e14943328ea10ebe0f4225cc5070a4a19ac2c6877b06ea2b2c25c8a9e8ef72bbc576810d15d10f461e88aa48ebf141c29286651d421d7c335858d097238e4576810d15d21da623d8a868973141c292866b0b1a2b140868ac108f63cfa06dc4eb0026344c13c8093156e036c74384b906bd1d9e3328ea106ce26f471c89b88ebf2bbc71c8aca8eaf27a471c89d087c30f8423d83e30b4d1d56253866900f2217a3a8c7510e591d4e13283c88ea30524361472f84e21cba3a7c265107d1cbe1b38ccc8e5b1bb413886ed0e5a00fc132854f04562112396c71b17461bb238ec271199a09c41b38ba28e371c74361470584e22e6a377c5070a4a19ac2c686ef0a9d1bb602e87050dda1c1402e83670a0e149c335858d0e3611ec7bd46ed91ee12743768f348e4f0d9c38fc72712091c6e49f810d12611c561b387139026099c456470d9032099c4594705807e0db423b86ff80ba24d4335854f0f06163408646c397661b0c37f836d0e251bfe361848504ca09cc39b83630e711bbe086877e8d87104437786c304e619d2377c6c306ce1cba361c6c30a0e149c139866b0b1a0d9c37787691eae1d9c23d836b0ec11bd613287428d871b0c1b387188d870174368849d04d21b0c79a46ed88f623ca368c3670f411b0e23d88b68d4b09cc132872c8d171044139826506ce1ce2342c6e90d0309a43cd467f91d638e4477467586ce2272339c2730de9195e13286ea8c9b19fc389463b8e0a1c6a310c27504e6204a308c49d106517de1f188688b970fb436845c786ce27022dcc367138516b61b38a9c8b4f27344e789d1093a25222bfc7c102b61efa2bec367128d14364c08977074e25ca25bc8ff139d12765ba857f1ead12563e5845586ce1efa227c443134211521eac5c10fee0f543f7443783fa1682205c77b1dfd0f4671c8a9e854f0dac15343c987c61c321dfceff096a268433d43a3874638f455f43bd877a2ef2084c50d0a86042433e43bd92b60a044a5899487472b2c6ea8ac685070dac1d141e79e6e149a09ec13d027e079c70c828287472a541b38a6e85eb0cac0098ed71c51091e6df824684430bd411043978f2e1e34791879886ff32bc1818cb28097012c17742778d0209da17acc7505e90b06200830309b5005e160801685ef12bc2568adc85eb2a3454b42e386c62ab216ccf5f0b4e))) (q (q (ReplayFast.packedGroup 6 0x28c25085b51bc5049e3a982b6814701640b8814903220f4c09380a3045e05246e78df1052908be26585270cca246c48e88728147049c0c882650b0a049c02c8171014608bc26585270cca024410e422f99620b42093c19107a601640b8814917b2149c332862d08ba0acc43b80a30322049c1b3835c832301640b880a30a561994316845d03220acc0a484530cc1064602c817108a614ac332819118b6132c132862d16c612da0dfc0251c09064602c811b82e214ac332862d01f72d8c02e40a38292114c051805905da002469c811b1299028e26082f30422016414f817104f206fc22985011c26372462986650cc60d6c31685cf1bea2d8c07d805d0a1a085455b8e911dda373c22e8551045e064401b80a3088a12f43258e430a9a096437083ad0db906fe0df825c85e7114c176c18700b105260a48bb2803309cc00c42c9833a04020a4c2c902920672173c2730e650b2608081498c9a384c33581490952175c164841102920b7e254816e85ab10943b642d19b9e316c283884084b7008c1764149829209cc0a4827502e209a412d8507112d0526168827502e20522168c7110a0e09d40b8825a858b064c49242b5857e0e8213ac0591765097648483a711f5091e15d8a72848b0f3c314831a843f0b8412341b38a1e06ca0fec1a703f90506228814083ff03141d241fd86961ae2056c137027602b408d41c586ce26fa093c12711ed05260a485270cca18b40cccb630bad052628386a4825f04bc5dd40dd84e6195a02cc0dd009e01640cc814908663e040bc826505e6214c6f889e08293016406e8149037f071413283a713a9067613982650e95052602c80dd009e10ca02cc0dd00b2070c147804f1c2619943168199029207fc0df8367033906fe70986650c5a1ddc10f81fd037d087e7c48e130cca18b41b182650eee26cc0bc8f6b08b908761b388de83ff07fc13289be83ff0d9c75341fd9c261994280809104ca15fc70589ce839b2cec61b81a917e5066606e868b01ba066413982650dd61ce41b181790e6e3bb423f87428333066406e419d833a06fe1328179033f2d8c4e1419d9c26198c6e285010fca1f8c34a869316123d241c68e0e812318b40484199809e04be13282730e81037606e8059009e24b447d812f074e24244a68df1020a245c32289231a720d9c49f412f81ba04063958269117d03ee3f183a70fd9037606e80590386384c332862d0c8204040a4805d17822d8c01c812f072a03ec47b8e0f095e108c1b582c51eb103ee70986650c5a2f04159864108863dcc07d8f2911c904be70986650c5a2d8c3318dc50c82140409787a10d5623dc0b984271c1e34ec5848f49029e09544c7414980b20844251829f04f23aba080ce130cc6371433286410c5a14040e1805d16c6066408087a10d561c6447b817304d2383c69d8f49084e0522080c62d00ba2f0422181008333384c33584a302df08445f0858e82d722dc134872282b72f844434149885208045a5412f86ce049e1d389048203190420880fb895e125a07cc2111c5d037602788f1009e01641b683671251016602c854e818f09c4132884a80b3031c02c80dd01f609c4666864d04e204041b180f90f0d040632682711c261994316826502f2117415d80f9106d03ee06e80591c26199431680c701f6049c08087a0824f1934093836301f21e7a093ce130cca18b4080cb6700b903ee40983631022193407cc3f501f103767098665018e0374138810104e2384c332862d04ca05e422e883b057e20e206ec50101ba03ec3d0815b0f4503ee709866504ce18b45c588af057e1c4a072c8f3057e240206ec5011026056c40a40c7809e37fc027888880b3189402c854e810709c413388be80b3013c41a850100b209c477d805c80b3339c02780590c9a106c6f880c9061e020c09a80e501f60fd41b18126811f05e44104059809e01647b48e130f22199408082710f420e9c3d14059809e0164786808f1ece0e9c7b7408f90ce0e9c4374059809e016414785011c261994097808f023a031c13881771b9e037421f814911d611fc47b81fd1e722f94255818f1d7a02fc476414984e21404709866502ee03740ad847f0eb5031e2808d6102b6339a047ce130cca18b428080c70c76023c0ad8620825f2224431836710fa0d8c23f885c820318b43c487810f16024615f809081c7149c1388bd881bb18b4138845d01ba3b8447540dd9eda351a06dc2bf08b9031e70986650c5a029c1388b8b04ea18ec15f8718811f1b9c381845c80b3189402780591e1a199c776862680b3031c04780db01c6016406e40e3818e106c32640db818e013c071841b014d023e063804f0a46023c07180db01bb384c335858d0cca173c06e86fb04e205e41398e9119a21c2206ec62d01ba2074405810d0e15038e0278523014e036e6f880c9061e04d404180e501f60fd4247408f9c2619943168f370836104c053808f01b609c406ec6151de1036e06d817904e63bb438440db8566384c336859f0cc63714335858d0cca177431685b30df2207440586990d2e204c31788870882064c1b182b5097611c426383f501b60f7440b85cb01e20c6a06dc19d12ba262417c40c79e6e013c06d8b29018e037400fc01f07c622d4138878a81bb117458e884f10b2384c332827112360e6c435401f82ee05e400f40db8c4a) (ReplayFast.packedGroup 6 0x180c00982750572049c16842b99be22eca009c01305b60e040be84fd0be2145c6f883b505b60b440c8812e80270fa430183810a66138c27584ef0a6a18043248df10026010c5be40138a620cac00981eb05710f260f88bb28773049c5d9439588963d320e0c1c100690d560b286fc85ff109417f412784a2049a112cd3109a20ad2052c179057e08942e885d30b120292187c26513b102a618780a912190c3e0bc830e868f08542888df51dd608c41b880d107990d06190803b8076019a19fc2730de904561968114824f13fc29740b7816e049a187c17510e102de1e9833f061e106c05b865e867f0324187c3dd0a350bfe210877085eb0a0479d42d38a0a2f12160c11b12790ae629882f4852b09ac3e8423b847626b2137c52b06d2385c4694077883201da12fc4b11e49096e33c804e84670c3c5b1422b845601720f8c4831b09078e701805c83af12d408685bb1d050726514826f0ed506ee77f85bb08ad06e677a87ff110205d449641a396d2001c5f94085883a12a4042415d92ea0d9c4c5411b8fb6046c49f8e130cc6371402d8887123d046e49f8e130cca3a8408d815d120a016c12c847b11ca0f9438f82b911ee042e1d2841080b722ec0ae890507c6046c085804f0efa14ac33286410302060c1c7805d0a6213ec291826304d2104402d8027127e02fc48981a3083e3e4c18e8edf126211ec12d85d50ee9068e0ae890507c614ac3318dc500ba042c47b811b16da0d8c0dc89308287105425285310ef1046e0ae890507c624a41d3852b11ee1994320811b02860acc02e84430efa0b2c208414382ba24141f181431251046e0ae890507c6046c494415d882224fc0ae89290346042c47b8f2306c609640dcc47b1a9905760ae81a39be2244a0aec10b11ee057415982bb1e5235320aec50502433b9402e410b882224fc70986650c8218b4280805d021624a45b18229011d042e1d2877c81fb140c07e846e81531e940bb8816813b05740dd409386ce3532044c2b70529021603e868c80af0f5c60d40118a6a129c008805708c607641a3405780220e945b0869d09de13ac27184ed094e0e541698093175a0bfc02b81e51006311202bc1ef0642015429881c3067e075c009835f0346015c0fc855a80af12ac261834109921fec08587ca802313ac4b48531074a129c00881e3010a048419f80931889004629a84a708c60d1c1d2856109de138c008829f00ae04f434f800d037211ec2428487015200fc3194057874a15840e18011053e015c04e8e57011202a627784e30d3e06e423d8485090e00fc25f80b518c502265d683550392022426d832104be0d2c7b2409d83ee00342ad40578ac2118c5b0869d00ae0ee40068401175a0d540e482c10112136c12f823303e1015e255835f18622f2461680a91852003402b82a50606160c60085fb16150046231856116c21a740fc818d03ea0f246188bc91c9e30b4600846b013a00421e4c18d0ac22d841dc8e7d027a03ac1508bb2827b04f414443b988c6395c5b0869d066a0ee434f8301010d0ee61608086874b107427d807d094e1f221d0c3a113f5029622d859501490e8e58a885687430994499439b8a1612bc790439589f6119429984f6871b0ff4216437d98f60df462f8f1510450df63fe8c5f10fd0cce75d805c861f05c402c42ad85020df214dc8db04ca26a2013c1830302009a12ec8e104ca26ba0f8c06d047d06560d1819483830cec0c4c3030aee15ec2ba85ef1cb60a940cd829b058e119c2608978828309743eb88cb02ea2142012c1910a3a0094064818908a607041e9852b0cca18b40f882b3028107c620d83af016f02dc09a41c188fe133a0c4c453030e016407f414188ba2f040b8805d00b2047e13581790fb100960aa81c10ce2114c0c880250966050423f8d0d00ce0624622811e82831a4419f830e804b13f4012827d0666004c68681f10281070627e845309da13d40c882ad09423c4c6df84ed09fa34340e08141830e05021b7c4a51ab90a6e181836e82d30a6c0b4437f8f6a1ee21b6c05100ae32821aec42d097e088413b8d9a80eb0d4c20d80c900e90b5621182d480f3147c7c58079004d0d6e1bf830b062236a21a9c4a7089a0604232434589e20c346df41578566055a19ec3830a6213f47838f1e86631b9406642e585a60b947c543178d423434159831d08550be60bc8cda811f0be4047879485f305dc0bd87ae85e7185c3c7817710310bb615e88ea85c70dcc1eb8eda85a31b8c45e82730e910b3e167882304ce22f2167c27110910a661b9850f09ad0a565d48906848f114c35d82bf048d0a0e14182e315290976229878484b338dc02e422f8d3e0d1a0d7c2cf0bfd064600f803e80f7107403d8d4481c720a444d40a393ee099c441401f8292028c00f85f501c6007c6f8814881c70524051841d003e032409a8295016e0d141d783d305661bdc24a407382ee189200fc1490146007c03981f103d62e82039c1490146007c039852308a6038c1e981270322082c14c4191883a2c4425480e91ba62bf41e640e380fa070c08e8493035e0c040c8855301c6296a0c8c3150d41038e59d802b16b501ce108865d03e22e8200fc191092a1df400f827900e6153a00fc1910efa1254291822f003e199470980e31129007e316801f16c508be221852b18b60ee42578ef48323)) (q (ReplayFast.packedGroup 6 0x145427c8277085a31446a98009037e05a41c9887503163294022802b1985048e09280930d7a094423e863d0536091409383d311d223642128f7d034223742168c510376107409187168377090c2f681248343049412184f901661ab2089c085142d026e23c8124812700ec5a68093047600ec4b6809b007610d4092863d00762a3c09284f9048602cc541842314e6049c1e98113085a09442ef8c5104f23c6c12383a2813709140924093824a120c04d8093022700ec21a812504a2090c27c80b306b9026e092863d01272d3401dce53012600ec1b4809b18321af204dc24f0249024e2338369091a0e9412d403b88ce026c25f8221012600ec2ad40938486049474282430226026c6a68e8d0376181c0498a6d14d2235c533844708460dd40d08e4683af285c50885e1141506ee1218b590249044e04d8d4d1d1a090c09284f912de0a9c4b385e1016625aa04dce8d048604945ac81bb12d6108c092824306d22d640dd896b1d1a044c25a8483047611042848bb5077e0c7c04d8f1b12cd06ee7468113096a04941b48387090608ec1218b590326113c0eb81bb0422108c5084113824a119c1b48387090608ec121826f16b225bc54281930682044c53a837507220172153cd4d1d1a0da41d280850475090e1b481250a6614ec32184a904b5049612181251ca5090e47382a7032201ac332862d11d22a4c1218b62824b049415388e7032201ac332862d06662f0415985010c820da411488d7049a26746a6869109da044a092c2a711ce0ccc2218501024a0e1a153ce5306d208ec1d286bd017e096e04582651ef9055e1ba842302ae38e2121c179070d084e1098604847f22e4081cdeb074e020e0418102843f0d9c081421386c20a9a0f3c9b904ca23aa0cac36b1ca5063e1ce877c82ab26fc13288f0825707b406c411588260e0c08a40fd85fe0b543b740f5817e0f22070c06b03cd030e17388a6817f129c10884c903f2197205dc30f121d01d604f834d057100462588441044e01ac07e8e6704be3bb46e4866b032a163474485e50696027c176400f8022099423d801100ea02ec007806b0cda0e94138840311a620f4207854e8177003c23d801100d619b413280bb134a26e44dd840f139102ee008806b0cca0994007847b1d420d9c23b89d113ba37746a64075801e11ec008806b0cca3a8433682650e76394c28d8abd081e02ea007c0750c9a0044132847b001e106423b808a801f112412d818100ea05c4008851d00d619942e78345018613bc298800f00d6099405b866b046e02fc0d6818f00d6099433182730e7a1cfc609874a817f09cc3754075817e112412d846300e9030e22484fb0a3a1d8c03b84f6817f004423b806b0892096c132851d0cc6371419e827102aa20f442288470736153a03bc4f504262e441d7401188f6038479a8449017e01ac3318dc508321294170822f073a0c3416683a500ee004410f824301ea0ca402e890b085a3cac6c88ca5062223a205fc0bf0a8e092c05fc0bf08f611dc07f83a502360dac21d40bf856e01ac3328ea1018602fc070c477023502fe336859f0cc637143328ea101c23a7c6d38367052623ac05f812b163103861b388ec8187245c48488fb1bba030a035c06b076a038429583d30a4e140c709852314f621645b98e8f071210ba087c38b021d015e02b823e8233015c08c433980ae0d5a043c057010d0cae02b85408647015c2f3400580ae0012176c05707810a2e02b828a8577015c73042b980ae160215ac05710c1029615f8179014a134c26a845b1cd60ad214ec0f5002d09be640874680db122c036848c84830904531426d94aa209451d424d9a960aec176424587ee049a0f5c9e700b907260aa870c838f247c13289e882fb3a6474a415584e21d3a0a8c2651355041e0278cc5020e096a0a4c5c500c504563878631022901be1b7804e80db0fe4093406982a210a421e405780ae01a4709814880d702dc295406980da01a433281c702a901a627d86650bba01ac03781c909f6199413280690bba01ac03786c1080e05f435941c98daa1b6424f84070d9602cc76141c78c82193c0e4406d80da191c02e806d8292015c037806d0935015e02b81c683930ac436941c78d1e1a9c13186a282ab1b3c13286b48293071c36c40578292055402b86b304ca1b2a02bc12707ee0fe431e805704ca07aa02bc1c90c3616dc30686b10d521abc1bd84211e06015c64241eb8392186c2db860d0d8e1b24362837508423c0c02b86cf08f219620e4c06b00de18dc6de86de82fb02cc0be41c784ca1b020bec2690d0d05260a481558d7e099436b414989f2052403480b31d8105262c884f901661a22081c8c304c622b2041c26504d6264202dc08304da016c02c81c308a6061a02dc05b0386193202dce130cc6371413881030386016c13388b3110e01740e384b511760094400405b84e2040c0aa814900b5040e0e18523010609c4709866504ce234c1f1862d04de040c1608149838e0172081c79b0c2a11fc45b4043876a37c402140819d6a0792021c75d02920c8a009c3e90c060e046f8817d002619242c3882b065e02040e4810306a614ec0218ed70499010e02181e4839314ec1ca81bf048a0792040c38102fa180c6f8808107d2004c2c3882b065e0ed418d80f10ada07ac14e803f06720722009cdf107d2) (ReplayFast.packedGroup 6 0x13ec27c847f08e600ac01880358ffa3c8c3ff403189f213f401887ef05c62012018c4d909c213f40c8824904f221e43f882d3100d00be00e806d0a6e132427d84f909fa00bc23f8473005601c43f987f70fd21fd43fc82bd193100be27c8bdd00da13ec27e802f0fe61fdc3d287e9050a09cc1d686f10fbe09c4058878c805f01b427c84fb091e014c5ee853700e207bc0ef802f062a00c458b8bf517ce2fc45f78099029a0d344c28e5b078500c627d80a8805f01b40e6402980da026404f8b22803b00c403684fb09f22f0c2338029006a00745918c1717fe026401c8e70803b00d40148bc3006200bc00e804c807338c42b3806100c5007604c803b005614dc03684fb030e164c0ac801d03c206fc004846700c6159c718819700710136014853700da13ec01781870b2605640f084f9006a2f0c23380311636065c2d784930bf60c04043403580522f0c233803109f613e40388035009a2c6c5938b1f00aa124c02b8b330566027c1a5819b0636396c0778985161a017e09f8b1280af2cbc18a80951675013629b806d09f6061c2c9801d03c206fc00484f90132069c24980398602119c01c8c0710f6159c713819b181100e627d84fd177e0bc46048c0d00fa392c06785fb00722daa01ac0290a6e01b427d803100e2061c2c9801d03c206fc0048bc308ce13e427e8b230132124c1808035185630bc5df82f1186601f472580cf0bf62dc401cc56f01bd00d6233806d030a30ba014c06d09f600e40c381671d62070c30c804d00522c8c5a98035185500a602b803902ce186402684fb030e070c75880310052069c5a78c07006b0cec188808c805300e4758809f02ce1864026802909f6061c0e184f90069015e01c8eb102ce1864026802909f6061c0e18bc3006213e402b809f00be00d65838b2f006a0cec0c48b3280bf119c02f8c0703fa319202fc46719fa159c2b48e270ae6066c01a8b5680af01b45918b5318561f1c67e403980da00bc5f4803117fe2c8c04c84f900e22f0c23384fb09260c0402f402f89f200c40388bc308ce01b427d853700ae00bc58d8bf70b5e124c01c85fb06020794043cb3306a2066c626402f978613e4018807100ae119c03684fb0a6e0264017849300720c040f28c090c26159c7138e4b033630345df8c06805f2f0c018807100ae00bc2338bf71c62159c01d8ad280af119c018805680e301c40438b17034e2f8a043c1a902d901c60368b2317d206945ff40399786119c27d84f909260c04018806d0eee00e45918be917fe026402fc6130ace38c45fb403988ce130c01c8057962e2f8c0fe8bf08073027c27d84f906fa06e46e48cdd069a053c1918b1b005e0ce2018c4fb09f2122c02f84fb09f200c40c38039162e11cc5a184c305821ddc047817510f900e601d803100be015c01c40618602124a02bc473005613e427d818708ce0c5402b84c317f2322c0d4802f06fa018463e83d905f9018627e87eb0f45015e3bb81a917e6026c27c84fd0db500e627d803101fe0a3c0c3805f08e600e404c846709f613e4249830100ae31f46378bf9033617f4093405789f2130c160877703522fc45f7819b0bf2172413882068063070c02f846700da13e429b803108e62d0c26182c100c2130c599809f165e066c2fc85c904d6081a018c05f006211cc63e84c30eee06a40928bf0806311cc0e1805f08ce13ec27c8493060201c402b8c6f0062066c2f985fb0ae615bc01a812716be0d545fc40578696026402f846700ae0c1c623405780da13e402b825303ea0a7a02bc34b046a08e402b83071725015e1a580e900a2052c043811900ae0c9c19a82a3065a31a2038c06d0a6e01860a8806080bf01b429b8b23013230bc0b2805f00c307bc0ef405f80da119c5918c2f08e630fc0388b53013205945f48c9d09f613e407f837d00b206e419a805f01ae30ac5df8c331c9607bc2f98c171ce6027202fc06d164600bc617830b005602642338061062a30ac152819b0be617ec2bc856f058e05dc02f406180da2c8c617830b005613ec233831b177e30cc72582a90be6018476c8d87113e0c92038c06d013205945f4830b09f613e429b807103ca03fc1be8059066a074c046416580da13ec27c8151186a0d540c38c2b00522d4c0e181c082a3013461a412783522ac2089c06d185e31645e9820316ad0186017830108ce01b403085671c4e38c417d8bf706b22ffc2398c3e80c30c04030403982262cbc01c8b16824b01b427d853702ca07bc2c9818682470c2c0154113806200bc5f740e996560c1c62a406d81d213ec26e84d9041e07a40f6847500d903a60f480ff03da136426e84fb09f2083423a848a811313ec27c84fd01120f54016817911222b6a05aca09140a12bc500409b97d60ecc27d84f909be124c20283ef01d2068a049c0b5032215aa022c4fb09f2123a01dc301022d00ae01d802b0e4a049201dce8d047a011404d815101360da4092803b04ca394c049812707a60c5c04540938076353404d8369012608ec022826b0226075a01dc03b08fa049204dc3690076024c11d812508fa22ac6a68f7d04d21c5c042805c8127026c01dc03b04b90116121812509f202cc729402b8486049427c809308fa35340918273005614c405985ed082a0d9c3b0402b8246049404986bd04a211e411d8387048a09cc13881790c7a)))) (q (q (ReplayFast.packedGroup 6 0x6d2024c53500ea14d4298811d051e0a7c0fa80ad085e01f41978049051204f41af83210ab2152473f8055169202aa024c5350a620a7c05681d91c5e10bc1508e9304f2012400384e30a6613b403380eb01e20f2c09a81051d3601fc2c9812b017e11ec0c6863304c2191417b8ae280eb076c33b813680e30f5c015404b87120fbc73b83b7080900460e28609009612bc5b7400982aa20d403586631b8a089c00489f50d9a12bc2808f4919ba150c21482910021002613482650e42099400481fb1e9224b2004c07d095202040f2807b0012072a032c4c300c900160028c4a80db00140594063800a296a030c00505b9017e00281d080af001413e4053800a13da026c74b1dfe1d0a025c2651141011e16b8f290c9a001416b83f51056106425483a909ea13b427384e8808300142988bfc807301041ef80410072118c015804707da06f2023c03b0056011c216835b06d60b62023c02b12420a74073404581723a42020c039009e01041d2803b031d0106015836b082200ee01c803b0a46000c326403b81ea00e60c88035917200e401a801f0f6d00e601a802b007200ec00f827306c61d9201dc02b006a00e41f3801f1c8237f43318dc5095209cc398803b000e215c1b582790cba1dca01dc0051ad500e601a801f086600ac1f38dfd0cc637140198bd4806b007c0158bd5000a24b470986631b8a00d410884a302b6001c298853d082a0d8c4784035925a384c3318dc5014e24b440d8033800a0844251815b0166001e003817c805f0d8c0154007961e001a00bc017005500a61b5802a80230a1c0768074800f0044003821a8023098c13588b2800f0bac73a8029003e001c00881c705d600a400f80f90065001e01c802f05d600a400f806b0cca18b4003803500b205c45b18aed15ce2a8c0128091157500d601a82eb0052007c03586650c8218b473a8501000e08a40f54039806a00bc1758029003e03e448f403585d600a4019c035003d00be0178032806b01ac332862d05e62d8c78e80fa805f00e41758029003e01ac332862d03aa279a014c0290392001c1d2802f006a1f8201cc2eb045639d2017c2eb1cea00bc00383a5017e00d4551815f0ed22a8201ac367005d00ce3d382650f8500be05f81c6805300a44f1402d83f6107c060402984ca246200ec3650055005615e802a801b11ec0154007800e099473c40078e7e09cc4594005803a00a41e98007000a01b427d84dd09b213e429b84df002a03c4264848b079a11d4044800d0bb50076016800501d60072016c00700da14dc0164029800e01b429b84c9000e00a4645806d186e001427d84dd09b213e429b84c30582122c3bb8475001a2fcc0f7817502f2077c43e402d8992045a003c005002a001c07880eb001a136427081f9049200ca003c015000a03dc01a802f000e02e400a800501d600b42ed402f805e01b427d84f90a6e2fcc01c837c806b005401d800501ee00d201dc015000a136426f83d301d603c41e6808916d100be01780b90066005400280eb09b213840fc81f7049100ce002801501d603dc03684f901b2170a017c015000a03ac014801500662dec017841f09fa12ac26c84df19ba0f3438040298052005201ac0f116f500ce0788004805f00545a2802981ee001200ac015003b001418c8808802b312401580150606311a00ac0050a7213ec27e853700820ba417782ab0d3e0d0a002c01d00da14dc26481f9006600bc01484e109f2001462e8014800b01b40198c2700522cac04b8035000a0c0400e84c1051e05241044033805e00a42708c5d00da0a7c019402f886200ba019c4fb09f2024a014c01d00da14dc488401584a6310a002c00500560c4c002802b06122cca002c005166600ac00a8303165d00560028b3b002a2fb45864015808a13ec27e82e9000a00a401980bd00da00740388473002900a623384fb09fa01b4591801d0a6e011c5df84c905de2cdc2398029069206fc58d8b1700be0c8a019c4fd09f60ba419a8005017a2c1c0368b23003a13040198b1680630c440154005805600141888031005500160918c7700da30bc27e8537005e007427c84c907f60ecc1e28b95007631cc1a481f71812001409f8bd2807713f400e806d0a6e1324617802b09f60aac5df804b1e022d5c5bb829717a607e409481a9022500d60368c03034e309a017c02f006a2e7421c8b80806b2d140778c4f08722f2a018cc6506162cba017c0d118ce2f7400e806d0a6e132427d802f030e07dc018803509f2117a01ac4fb0a8a0344255803510f20644035806d0a6e19ac2c78ade806b1364270827904920642018c06d003a14dc26484fb005e061c0e181f717ba12ac26084f909fa00c459f8c3b18f23044185834b034e07f4102803b08d200d42b287ee807713ec27e85050a4a19943168cdd0fe235d43ff403180a605341dd801d098201b46178b33181200a41a681a7056900be5ee801d00da14dc26484ab09f613e4017803100e207bc0ef803b06fa06e437983bb185e06a4599403b97ea0eec5f8403181a201b429b84c90956130429c84fb09f213f4018848f060200d401d87ef0f620e8428784410aca1f9c40280d30c7211b40d983bb18762fd40bd8204807701b429b84c9095600d40368537099212ac27c805b072e00e60f981de806b13ec27c8034806301b429b84c90956) (q (ReplayFast.packedGroup 6 0x57c010833e8047148c160805d0592057c0b5802188f60652008c02d0496004200cc523058201741b3803f055d00460048011003233140278183004100660048011004602dc1e9810f0031008e1f3802b089a01bc0c0802187c6234a00cc01100f202da008c0110032008c00d80210f9e01e42184019802200b408e803500d61994750828f0012000c0038059004e0e9401980430bd638e401b801900a9009e003806b0cca1774750800911a6153c318804f094a055a008c11d006a01ac335858d0cca3a84016828f0012000c008800700b2009c469803b0a9e38e401b801980d619947508e3906ea198c6e285dd003200cc5d58423066e3cac1094027897e001c08e806b0cc6371414783a5009e00cc01382a300950166004847b0056001c1b5811d006a00b4147803382360994503803313a1004601a800900060164224800f08f60184015801106d6046c132808a8023002429184a5074a0b946118cc50021016602c877d0a9e20040af8f4f1d15016620b806b0cc637143328641074a013c0c08183004e0e3c02c811b176e353c132840b13f10166151806b097e198c6e2804b809601561b382ae80971404213804b04b212c4257826513ed012e280836b1b32168466e8f2300560c64100842906da365c63582ba8087237c54c83670b5a00fe0af805a80773a84469839f09a213342a7877d1002097c0af805d00ca14a201ac02d001202fc0f8864c80670f8c03586650bba3a841138ded04c216643c9402d805a0f24004402d801203fc4678bb3074a087c1d2826504d62ce2012c4ad086d0046230852309221c3c02f800e8017002c0a180088017104c29880090bd20024291800b04321a6c16d818e8017002408a804e8013002400c812e8003054c709866b046e00641398269050e178c75c85a5051601540288001001605fc0d640098032002402e826513dd00260128011003200b4132800913e100b600c8523058200261b380088023006441a80190022000c01a803f006627ba008c019006a00fc01280030076384c3318dc51e563d240168010807700ec4f8403f803214fa01dc0191c26198c6e289830502085c2aa866f04c2051c57a804b000d004600c80108067384c3318dc50032260414082170cde215c2ae8af3000e012c56b4025806600ec07c80248077128c00c803f042201b4003829f0a7e09e41304033803220d2012c0191171000e00c80330f8a00cc06e80250a46010c001803b0eed010e01d84850eed00ee019826508a900ce291803300761a1410c87770086011c0144043807600cc291868504321b443bb403b80321ea2019c0190f5200ec3d0803306ce1dda019c7b3116a37f43318dc50d021ba44da80330c4900ee34086e9004b0e94312401f890a00ea00cc19100d619943168019003e01cc13a401f832201ac332862d0086009420d8059003e03ec48d80b900ea077409d401f82e201fc2d4819100d61994316801f00863dcc5e08f6b0055016602c84ed0c0e010a03ac05900860e0420d819100d619942ee862d0706001c1b880fb123609ac05c807f0e0e10842ce40598322006403d82750086032403a8043003201ec13a805900d619943168c9705662f0408f805c80f7016403586650c5a010c0b8845d05661a445d9407580d61994316845d0566010c5b1805901f6246c098875880b301ac332862d0086006402c817108ba0acc03a8c9701f602e448d407580d61994316801900b201ce0b88198803f020c00f806b0cca18b400c805902e22d8c03a404383220064229806b0cca18b4750807b00e6020404382251a22036c11180431161021e04080838032020a040c07b00d61994750862d0102089415f8d3101b6132c11181208103006402c801900d61994316807302e2067a03fc01900b101ce03d807300d6198c6e286650c82006403f80810a02021c0448263144e2c2412a8d3a8113098c512408780d6199415f80910241020603f8a6100fe006403586650c5a114c5e0826304d901fe158806b0cca18b400c823280f701ec00c81e680f70874039c01900e6040a03ac2b1138501ce07c802480b7270413288f28033006403a801900b601cc0c8806b0cca18b403f407580ea016e039819100d619ac01282df0bad00660c8807300b601ac332862d00f600640ea85d6803301cc02d819100d6199431680250952114c3398b6311c6006203fcb630eb101ee039805b032201ac332862d0eee05e45b1857080eb01cc14a805a80e70094588802500b60644035866500fa02e448d8171171e018a02dc19100d619ac01284a900ba016c0b7819100ba0094254811b11c601ac02e80250cca18b45e082b301f605c432084430596040202dc19100d6199431680fb02e2190402e802508862f0415982cb1765009603d80ff003e01ac332862d08a62d8c0dc805b00ea001c07f801f00d619943168b6300e6198c6e285dd08a6326c13486e704ca221c13087811c22095c012879305f101d603980ff003e01ac332862d16c605c402c84a100da1932039c0ff003e01ac3318dc50cca19043168227051e01cc03a807b08862d8c0b880591dea14042578e0f1a762c247ac841f029e058418e855706e20ffc206800680f701cc745407580e6211c132811a80e703fc00f806b0cca09c4316807301f5010e2918043047d012629980490416) (ReplayFast.packedGroup 6 0x18ac02f8c1c801f0dcc043808f0036110410a850900c20d1c238862b0c7e158c116800f00a611640364061832601b202fc06f00a7010c01380150021011600a844100e20a6201dc62b0c6a14642d1804500b500b6258826b014a02c4132803a800303c4000401b80c2000200cc02d0003014c00d80190862014c01b800100be048c0a2405f8872365202cc029005e0202003c0070009006e0298013006e03cc033801b0d3e04ca029c08f00bd00ae0158053084202a2015c06500b200ac653401f803e166c03940659952048c6cf400180ca0164091800080a7014c659802b1969014e02c81231b65012e132804a8003014c000406580ca0002058c4830001003e0078240815b003c07140ab801e0dfa054c00f0779029e0078828814b003c45c40a3801e233a050c00f01fd027e007856a813b003c13d409b801e044204cc00f12fd025600781408127003c4b1409192e20002047c4ff0001023628b800081170fcc0004089801e2642043c00f0e0d020e0078a228103003c513407f801e0a3203dc00f119901e600788d080ef003c3ce4075801e232a039c00f11a901be0078a5c80db003c3ec406b801e295a034c00f11310186296800080bf14bc0004057801e2142027c00f10a9013600787348097003c4a14047801e22a201fc00f133100ee007899e80730b14450403787f2000201ac0c9002500ce2438000805b093c0004023801e26d2010c3f70001007e00787bb1efd00661f88000802f003c1c24013801e2eca008cdeb001f2c3c000400d88f20002005c4810001002620d83b9000300dc00480010096099403040098002012c0148012800300040238017001e012c0068043001200d4005847b007e110c132803b0021005e0008017000629e40194017806a012c005826501160004020860e801f003c00b84a90069005e025804f06ce00e2007c04b0002010c0078017007e092c011802d009a00841b88003003e0064027404d809a0002016c0010086010400f838d18a1008600680570096003c01680cb00010066004844300be187200bc00f0096003423d802c801f000420c8047001e0b84117824b002d003e00080470096124a006c0350002152c0058491008e0994034800e800300d40058033000202e4007803504ca2c440344001801a00d4007826500420004035803f014a0064042800880d7003c1d2806986ce0062032c1cf0056324a030c0290581013620d8032808737c401980610d06010c0268e6e80c30e0428b83eb1aca15b2011c0230581017e132803a80b7000c02183aa803f108c210801e80570c240154059862600aa02ac3db005501361fe842e800f105c00340438826001a020c531000d00962888de8801f013401c400b80160134160400b804a001c007800b001100961b380410049008e1b38024801717840128023074a010c0054023807e1784012802304d2021400540539a6614b469f402789120132008c0190022144c013404f80320994012404d806e012e2a580348093012423e80348093152c23e8036808709a4011400d84ca0032000c001198100fe00089f28077000405a40398002354201bc0011d4500d600082ce80670004168402d80020a0a013c00113bd009600088f88047000445e40218002282200fc00115c9006600089c68027000450240118002255a007c0011281003600087cc8017000439440098002078a001c383000d00060068009000200441da800e800300340058009001a00042918219000e0044004800d0002041c03586650836198c6e285dd0006007c09c802103020e9400c801304ca0dec20484210b3a022c18e80c5035e0cc40ff40218a9e221c12c826504e238d4011401f800e0044006806b0cca17740018523020a394400980470921004e00c8265076a02ec4ee89e102be276a000c001001a00240d880010012004c0a1804e80270034004814302290006164800700260044035866d0b3e198c6e28227001a00b414780030c9a070c1da80b704c2221c4ae834f00d20002009c64d002201ac3318dc5001a00b400480bf076a03f466e825904ca01343a24011801a00b400480030a4600e416d8047009e05c4008801f017e004c019852101c219942e7868b0092106c03b8353019a0d14029401f8012003401c874d0022002400680390006121401040118012003423d8038801b0024008800d0012004423d8009005a007c0128265017e042c015836313890096004801f0a4600b405f82c1001a0042011c60b00b9007e00f8011001200361b5800c803f002400884770ef9004600880090006008c012801f01c2198c05186271b8a009c2c58884804f227c257884305ea20b2012c023004e00241d2833f02d5008e0138011005a00240018023017e0e9420880250bad008e79b801f01c219ac331858d1bea00dc01d8023006a20c415688928077222c447882f16aa211201bc03704ce27fc7a78a02806f0384335858d1e6e008c3d68267006d009e00880090006007c01340359096043441340278066099401d8027006900ee01d8954804f009c2dc403b81c219ac2c68035007616e45db403b804e00de0868a06806b171c4fc40338a460b0402e836711e6009e0af849d02b900960af849d0185008e012815f0c2100862a788010e16057c050401180220b240018009006a004401184110bae))) (q (q (ReplayFast.packedGroup 4 0x2405880491249000e00180b10146007c01440038006119c004892d000a0064450803904fe008200fc033003d008674181090cfa134c6b1401f814a002605080090146026402e801f010a004a00fc001003e026402e84af0886000c6fd86510c8234ec00486530b7e31c40b982630386006c126800b097e008432a8b050bca0a4c70f85bd0bf20c146a040218002039200fc099000601742578bc1172e37ea004c0091bca000a004c0190002012c0018027009200b4741867b0cfa18b42df8b03120200545e0805c800f0104003400380e6002400f807b0092000c03c401f80ea01dc002801900d22c0c31f8563055a011a004c0b100f200cc0144003801600a2000c0190002010c1c6800280030004001c0030122004a000c001001600cc03f8043001202a404f809d06f6007c0558391007500260458b3c80030084000803500b500060008e1d00860e3403f802a8003002403f804307520ec40018001071a2cf40548055084232d40188dac8097012400280ac8077003c016c0af00d1003e135804a800b12d4002801908ce30e40494005800a12d402e400584d600b400283910045001600d802d08a612c41b8800f0022010c004808707520dec1598041183a00ec05180050129003e047801b005a110425a84b106e6021c007846b068e) (ReplayFast.packedGroup 3 0x40028227013500160028215032627ac096827100ae02c402740018002004400180070032003a003c003000e00dc01184410722064c1b9800908b218ac1358087011a0d1a004c39106e60ddc1bc819302f2144410a844105860e64748892b1236173402885b10bb218e40d5802501aa08c41958b0319d2025c721814b02c60d644c240078006003400a846708a612340038009000a144410a84410cf63a0c04381b7011e006c1b886b7078d001e00b839106ea031c003819c801b000c10a80448007000c01140098c5a3072001c00900060034019800b12490036001801f001a02b200fc009003e00a4494401f8006)) (q (ReplayFast.packedGroup 2 0x4001800b014d00160008005000e002c0354007804e00160008059005e01240414001800e0014000800304ca00fa002c007000a004c05883a500660162003c26b00050016002827100050016002877d0002000c13580290066015a002c0050002000c0588432800b189400280191099001600182710006) (ReplayFast.packedGroup 1 0x609ac00080a1000a018c03e803c800b000c139826500990006000800304ca0222000c005003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24156 : (runProg 6 (evenMask 217) (s24156,get4 s24156 0) p24156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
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
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h48 h64 h76 h80 h84 h87 h90 h93 h99 h104 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u112 := (R u48 Z2454 48)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s24156 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5184 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1201,(R (R Z5582 u93 93) u117 117),Z1201,Z1201⟩,⟨Z2310,Z6408,Z2310,Z2310⟩,Z3672⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z5302 u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1566,(R Z5679 u127 127),Z1566,Z1566⟩,⟨(R u116 Z2700 116),Z6660,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3885⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5377 u90 90),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1818,(R Z5869 u117 117),Z1818,Z1818⟩,⟨(R u57 Z3019 57),Z7287,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4925⟩,⟨⟨Z897,(R Z5495 u117 117),Z897,Z897⟩,⟨(R u121 Z2112 121),(R Z6174 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3388,(R Z7717 u99 99),Z3388,Z3388⟩,(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5205 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5602,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u48 Z2402 48),Z6480,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3756⟩,⟨⟨Z387,(R Z5321 u90 90),Z387,Z387⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5727,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2812 126),(R (R Z6841 u28 28) u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4239 u117 117)⟩,⟨⟨Z654,(R Z5395 u90 90),Z654,Z654⟩,⟨Z1885,Z5984,Z1885,Z1885⟩,⟨(R Z3069 u127 127),(R Z7382 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4946 u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5519 u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6232,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3477,(R Z7781 u99 99),Z3477,Z3477⟩,(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5229 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1387,Z5620,Z1387,Z1387⟩,⟨(R u57 Z2509 57),Z6532,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3803⟩,⟨⟨(R u76 Z467 76),(R Z5340 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1731,Z5780,Z1731,Z1731⟩,⟨Z2878,(R Z6997 u28 28),Z2878,Z2878⟩,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨(R u7 Z713 7),(R (R Z5417 u90 90) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1971 u104 104),Z6020,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7485 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4973 u93 93)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5537 u93 93),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2213,(R Z6300 u80 80),Z2213,Z2213⟩,Z3545,(R (R Z5105 u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5257 u127 127),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1473 u61 61),(R (R Z5649 u117 117) u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u116 Z2590 116),Z6592,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3854⟩,⟨⟨(R u76 Z529 76),(R Z5358 u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1755,Z5814,Z1755,Z1755⟩,⟨(R u121 Z2953 121),(R Z7193 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4575 u117 117)⟩,⟨⟨(R u1 Z828 1),Z5438,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6100,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z3337,(R Z7588 u28 28),Z3337,Z3337⟩,Z4991⟩,⟨⟨(R Z1126 u94 94),(R (R Z5558 u93 93) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u48 Z2253 48),(R Z6348 u80 80),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3598,(R Z5140 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5191 u84 84) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1207 u23 23),(R (R Z5586 u93 93) u127 127),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6422 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3707⟩,⟨⟨(R u7 Z315 7),(R Z5306 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1577 u23 23),(R Z5686 u127 127),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u116 Z2709 116),Z6692,(R u116 Z2709 116),(R u116 Z2709 116)⟩,(R Z4067 u93 93)⟩,⟨⟨Z609,(R (R Z5381 u90 90) u127 127),Z609,Z609⟩,⟨(R u40 Z1823 40),Z5956,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u57 Z3029 57),(R (R Z7300 u80 80) u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4932⟩,⟨⟨(R Z913 u84 84),(R (R Z5505 u117 117) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2121 121),Z6184,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3422,(R Z7737 u28 28),Z3422,Z3422⟩,(R Z5062 u84 84)⟩⟩,⟨⟨⟨Z35,Z5209,Z35,Z35⟩,⟨Z1355,Z5606,Z1355,Z1355⟩,⟨(R u48 Z2411 48),Z6500,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3763⟩,⟨⟨(R u1 Z404 1),(R (R Z5327 u90 90) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u1 Z1672 1),Z5738,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2818 126),Z6852,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4267 u90 90)⟩,⟨⟨Z663,(R Z5405 u90 90),Z663,Z663⟩,⟨Z1902,(R Z5992 u28 28),Z1902,Z1902⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7436 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4950 u90 90)⟩,⟨⟨Z982,(R Z5523 u93 93),Z982,Z982⟩,⟨Z2183,Z6248,Z2183,Z2183⟩,⟨Z3501,(R Z7800 u99 99),Z3501,Z3501⟩,(R (R Z5082 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5233 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1393,(R Z5624 u127 127),Z1393,Z1393⟩,⟨(R u121 Z2535 121),(R (R Z6542 u28 28) u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3809⟩,⟨⟨(R u76 Z479 76),(R Z5344 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1736,Z5786,Z1736,Z1736⟩,⟨(R (R Z2928 u104 104) u128 128),Z7086,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z4387 u93 93)⟩,⟨⟨(R u7 Z720 7),(R Z5421 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6036,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3318,Z7503,Z3318,Z3318⟩,(R Z4977 u93 93)⟩,⟨⟨Z1079,(R (R Z5541 u93 93) u127 127),Z1079,Z1079⟩,⟨(R Z2237 u99 99),(R Z6308 u80 80),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3550,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5271,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5655,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2629,Z6606,Z2629,Z2629⟩,Z3861⟩,⟨⟨(R u76 Z575 76),(R (R Z5362 u90 90) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1759,Z5829,Z1759,Z1759⟩,⟨(R u121 Z2957 121),Z7206,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u65 Z845 65),Z5444,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z2046 40),Z6114,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3352,Z7639,Z3352,Z3352⟩,(R Z5008 u117 117)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z5563 u93 93),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2270,Z6358,Z2270,Z2270⟩,Z3613,(R Z5148 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5196 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1223,Z5590,Z1223,Z1223⟩,⟨Z2346,Z6438,Z2346,Z2346⟩,Z3716⟩,⟨⟨(R u7 Z337 7),Z5310,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1608 30),(R Z5702 u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u116 (R Z2717 u84 84) 116),(R (R Z6783 u28 28) u80 80),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z625,(R (R Z5386 u90 90) u117 117),Z625,Z625⟩,⟨(R u40 Z1831 40),Z5968,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u57 Z3033 57),Z7316,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4937 u90 90)⟩,⟨⟨Z919,(R Z5510 u93 93),Z919,Z919⟩,⟨(R u121 Z2128 121),Z6200,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3428,(R Z7745 u28 28),Z3428,Z3428⟩,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5219,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1365 u28 28),Z5611,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R Z6508 u99 99),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127)⟩,Z3780⟩,⟨⟨(R u65 Z424 65),(R (R Z5331 u90 90) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1706 u99 99),Z5753,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2830,(R Z6865 u99 99),Z2830,Z2830⟩,(R Z4279 u90 90)⟩,⟨⟨Z696,(R Z5409 u90 90),Z696,Z696⟩,⟨(R (R Z1922 u69 69) u117 117),Z6000,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7444 u28 28) u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4960⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5528 u93 93) u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2188,Z6264,Z2188,Z2188⟩,⟨Z3509,(R Z7822 u99 99),Z3509,Z3509⟩,(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5241,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u76 Z1439 76),Z5630,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2548 121),(R Z6560 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3827⟩,⟨⟨Z493,(R Z5349 u90 90),Z493,Z493⟩,⟨Z1741,Z5793,Z1741,Z1741⟩,⟨(R u57 Z2945 57),Z7141,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4403 u93 93)⟩,⟨⟨(R u48 Z762 48),(R Z5426 u93 93),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u7 Z1990 7),Z6052,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3323,(R Z7527 u28 28),Z3323,Z3323⟩,Z4981⟩,⟨⟨(R u30 Z1090 30),(R Z5548 u93 93),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R Z2241 u99 99),(R Z6320 u80 80),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3568,(R Z5115 u84 84)⟩⟩,⟨⟨⟨Z247,Z5279,Z247,Z247⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5663,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2637 u52 52),Z6628,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3866⟩,⟨⟨(R u76 Z586 76),(R Z5367 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1763,(R Z5837 u127 127),Z1763,Z1763⟩,⟨(R u121 Z2961 121),Z7244,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4912 u84 84)⟩,⟨⟨Z864,Z5452,Z864,Z864⟩,⟨Z2083,Z6126,Z2083,Z2083⟩,⟨Z3372,(R Z7672 u99 99),Z3372,Z3372⟩,(R Z5035 u127 127)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R Z5574 u93 93),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u76 Z2278 76),(R Z6374 u99 99),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3642,(R (R Z5156 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5200 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1250 57),Z5595,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2391 126),Z6452,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3735⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z5314 u90 90),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5707 u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6797,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4191 u90 90)⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5391 u90 90),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u116 Z1864 116),Z5976,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z3048 121),(R Z7353 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4941 u90 90)⟩,⟨⟨(R Z942 u23 23),(R Z5515 u93 93),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2145,Z6212,Z2145,Z2145⟩,⟨Z3447,(R Z7765 u28 28),Z3447,Z3447⟩,(R (R Z5072 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5224 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1375,Z5615,Z1375,Z1375⟩,⟨(R u48 (R u40 Z2463 40) 48),Z6520,(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,Z3786⟩,⟨⟨Z440,(R (R (R Z5336 u90 90) u93 93) u117 117),Z440,Z440⟩,⟨Z1723,(R Z5760 u127 127),Z1723,Z1723⟩,⟨Z2839,(R Z6949 u28 28),Z2839,Z2839⟩,(R (R Z4297 u90 90) u117 117)⟩,⟨⟨(R Z703 u94 94),(R (R Z5413 u90 90) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u40 Z1928 40),Z6008,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u126 Z3205 126),(R Z7458 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4968 u93 93)⟩,⟨⟨(R Z1044 u23 23),(R Z5532 u93 93),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2198,Z6284,Z2198,Z2198⟩,⟨Z3521,Z7850,Z3521,Z3521⟩,(R (R Z5101 u84 84) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5246 u127 127),Z141,Z141⟩,⟨(R u30 Z1452 30),Z5645,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6574 u99 99),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3833⟩,⟨⟨(R Z518 u12 12),(R Z5353 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1750,Z5804,Z1750,Z1750⟩,⟨(R u121 Z2949 121),(R Z7173 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨Z811,Z5432,Z811,Z811⟩,⟨(R u7 Z1996 7),Z6080,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3328,Z7553,Z3328,Z3328⟩,(R Z4987 u117 117)⟩,⟨⟨Z1108,(R Z5554 u93 93),Z1108,Z1108⟩,⟨Z2245,(R Z6334 u80 80),Z2245,Z2245⟩,Z3574,(R (R Z5123 u84 84) u117 117)⟩⟩,⟨⟨⟨Z290,Z5290,Z290,Z290⟩,⟨Z1553,Z5670,Z1553,Z1553⟩,⟨(R u116 Z2694 116),(R Z6642 u99 99),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3881⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5371 u90 90),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1787,(R Z5864 u117 117),Z1787,Z1787⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7256 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4921 u90 90)⟩,⟨⟨Z879,Z5471,Z879,Z879⟩,⟨(R u57 Z2093 57),Z6148,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3382,Z7701,Z3382,Z3382⟩,(R Z5050 u127 127)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R Z5578 u93 93),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u76 Z2288 76),Z6398,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3649,(R (R Z5164 u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5187 u84 84) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1203 u23 23),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6414,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3677⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5303 u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1569,Z5682,Z1569,Z1569⟩,⟨(R u116 Z2703 116),Z6664,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3886⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5378 u90 90) u117 117),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u40 Z1819 40),(R (R Z5871 u117 117) u127 127),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u57 Z3020 57),Z7289,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4926⟩,⟨⟨Z909,Z5496,Z909,Z909⟩,⟨(R u121 Z2115 121),(R Z6176 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3390,Z7729,Z3390,Z3390⟩,(R (R Z5059 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5206 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1305 30),Z5603,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u48 Z2404 48),Z6484,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3759⟩,⟨⟨(R u1 Z389 1),(R (R Z5323 u90 90) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1659,(R Z5728 u117 117),Z1659,Z1659⟩,⟨(R u126 Z2813 126),(R Z6844 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨(R u30 Z655 30),(R (R Z5396 u90 90) u127 127),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1893,Z5986,Z1893,Z1893⟩,⟨Z3071,(R Z7399 u80 80),Z3071,Z3071⟩,(R Z4947 u90 90)⟩,⟨⟨Z971,(R (R Z5520 u93 93) u127 127),Z971,Z971⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6236 u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3489,Z7791,Z3489,Z3489⟩,(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5230 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1389,(R Z5621 u117 117),Z1389,Z1389⟩,⟨(R u57 Z2512 57),(R Z6534 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3805⟩,⟨⟨(R u76 Z470 76),(R Z5341 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1732,(R Z5782 u127 127),Z1732,Z1732⟩,⟨(R u40 Z2888 40),(R Z6998 u28 28),(R u40 Z2888 40),(R u40 Z2888 40)⟩,(R Z4371 u93 93)⟩,⟨⟨(R u7 Z714 7),(R Z5418 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1974 u104 104),Z6026,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7487 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4974 u93 93)⟩,⟨⟨Z1076,(R (R Z5538 u93 93) u117 117),Z1076,Z1076⟩,⟨Z2214,(R Z6302 u80 80),Z2214,Z2214⟩,Z3546,(R (R Z5107 u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5262,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5651 u127 127),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u116 Z2602 116),Z6600,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3858⟩,⟨⟨Z535,(R (R Z5359 u90 90) u117 117),Z535,Z535⟩,⟨Z1756,(R Z5815 u127 127),Z1756,Z1756⟩,⟨(R u121 Z2954 121),(R Z7198 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4603⟩,⟨⟨Z833,(R Z5439 u117 117),Z833,Z833⟩,⟨(R u48 (R u40 Z2041 40) 48),Z6104,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z3339,(R Z7593 u28 28),Z3339,Z3339⟩,Z4997⟩,⟨⟨(R Z1127 u94 94),(R Z5560 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u48 Z2254 48),Z6350,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3609,(R (R Z5144 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5193 u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u87 Z1210 87),Z5587,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2336,(R Z6424 u99 99),Z2336,Z2336⟩,Z3708⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5307 u117 117),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R Z1579 u23 23),(R Z5698 u117 117),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6698,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z4069⟩,⟨⟨Z615,(R Z5382 u90 90),Z615,Z615⟩,⟨(R u40 Z1825 40),Z5960,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u57 Z3030 57),(R Z7306 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4933 u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5507 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2123 121),Z6188,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3424,(R Z7740 u28 28),Z3424,Z3424⟩,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5210,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1358,(R Z5607 u127 127),Z1358,Z1358⟩,⟨Z2413,Z6502,Z2413,Z2413⟩,Z3775⟩,⟨⟨(R u1 Z405 1),(R (R Z5328 u90 90) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u65 Z1692 65),(R Z5747 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,(R Z6856 u99 99),Z2825,Z2825⟩,(R Z4269 u90 90)⟩,⟨⟨(R u30 Z664 30),(R Z5406 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5994,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7437 u80 80) u99 99),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4951 u90 90) u127 127)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5524 u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2185,Z6252,Z2185,Z2185⟩,⟨Z3503,(R Z7802 u99 99),Z3503,Z3503⟩,(R (R Z5083 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5234 u93 93) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u76 Z1426 76),Z5626,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2541 121),(R Z6548 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3821⟩,⟨⟨(R u76 Z481 76),(R Z5346 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1738,(R Z5787 u127 127),Z1738,Z1738⟩,⟨(R u57 Z2939 57),Z7091,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4391 u93 93)⟩,⟨⟨(R u7 Z722 7),(R Z5422 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6040,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3319,Z7508,Z3319,Z3319⟩,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R u30 Z1081 30),(R Z5542 u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2238,(R (R Z6310 u28 28) u80 80),Z2238,Z2238⟩,Z3551,(R (R Z5112 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5272,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5658,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2632,Z6616,Z2632,Z2632⟩,Z3862⟩,⟨⟨(R u76 Z580 76),(R Z5363 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1760,(R Z5831 u127 127),Z1760,Z1760⟩,⟨(R u121 Z2958 121),Z7232,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R u65 Z847 65),Z5446,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u48 (R u40 Z2047 40) 48),Z6118,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z3353,Z7654,Z3353,Z3353⟩,Z5010⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R Z5564 u93 93),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2271,(R Z6362 u28 28),Z2271,Z2271⟩,Z3620,(R Z5151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5197 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1235,Z5592,Z1235,Z1235⟩,⟨(R u126 Z2380 126),Z6440,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3719⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z5311 u127 127),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u30 Z1609 30),(R (R Z5704 u117 117) u127 127),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u116 (R Z2718 u84 84) 116),(R (R Z6786 u80 80) u99 99),(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,(R Z4145 u84 84)⟩,⟨⟨Z632,(R Z5387 u90 90),Z632,Z632⟩,⟨(R u40 Z1836 40),(R Z5970 u80 80),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u57 Z3034 57),Z7339,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4938 u90 90) u93 93)⟩,⟨⟨Z926,(R Z5511 u93 93),Z926,Z926⟩,⟨Z2131,Z6202,Z2131,Z2131⟩,⟨Z3430,(R (R Z7750 u28 28) u99 99),Z3430,Z3430⟩,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5221 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1369,Z5612,Z1369,Z1369⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z6510,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3782⟩,⟨⟨(R u65 Z427 65),(R (R Z5332 u90 90) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1712,Z5755,Z1712,Z1712⟩,⟨Z2833,(R Z6866 u99 99),Z2833,Z2833⟩,(R Z4283 u90 90)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5410 u90 90),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6002 u99 99),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3197 126),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4965 u127 127)⟩,⟨⟨Z1023,(R Z5529 u93 93),Z1023,Z1023⟩,⟨Z2189,(R Z6268 u99 99),Z2189,Z2189⟩,⟨Z3512,(R Z7827 u99 99),Z3512,Z3512⟩,(R (R (R Z5087 u84 84) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5243 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5631 u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2560,(R Z6568 u28 28),Z2560,Z2560⟩,Z3828⟩,⟨⟨(R Z514 u12 12),(R Z5350 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1744,Z5794,Z1744,Z1744⟩,⟨(R u57 Z2946 57),Z7144,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u48 Z773 48),(R (R Z5427 u93 93) u117 117),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u7 Z1992 7),Z6058,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3324,(R Z7528 u28 28),Z3324,Z3324⟩,Z4983⟩,⟨⟨(R u30 Z1093 30),(R Z5549 u93 93),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2242,(R (R Z6322 u80 80) u99 99),Z2242,Z2242⟩,Z3569,(R Z5116 u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5284 u127 127),Z267,Z267⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5667,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u116 Z2646 116),(R Z6630 u99 99),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3868⟩,⟨⟨(R u76 Z587 76),(R Z5368 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1764,(R Z5853 u117 117),Z1764,Z1764⟩,⟨(R u121 Z2962 121),Z7245,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4915 u84 84)⟩,⟨⟨Z868,(R Z5460 u117 117),Z868,Z868⟩,⟨(R u57 Z2086 57),Z6128,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3373,Z7684,Z3373,Z3373⟩,Z5044⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),(R Z5575 u93 93),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2282,Z6386,Z2282,Z2282⟩,Z3644,(R Z5159 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5202 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1251 57),Z5596,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 Z2393 126),Z6460,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3737⟩,⟨⟨(R u7 Z342 7),(R Z5315 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5712,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6825,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4199 u93 93)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z5392 u90 90),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5978,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u121 Z3058 121),(R Z7358 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4942 u90 90)⟩,⟨⟨(R Z943 u23 23),(R Z5516 u93 93),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2151,Z6220,Z2151,Z2151⟩,⟨Z3469,(R Z7767 u28 28),Z3469,Z3469⟩,(R (R (R Z5074 u84 84) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5225 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1376,(R Z5616 u127 127),Z1376,Z1376⟩,⟨(R u48 (R u40 Z2472 40) 48),Z6522,(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,Z3787⟩,⟨⟨Z459,(R (R Z5337 u90 90) u93 93),Z459,Z459⟩,⟨Z1724,(R Z5764 u117 117),Z1724,Z1724⟩,⟨Z2842,Z6955,Z2842,Z2842⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u40 Z1937 40),Z6014,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u126 Z3207 126),(R Z7464 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4969 u93 93)⟩,⟨⟨(R Z1046 u23 23),(R Z5533 u93 93),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2207,Z6292,Z2207,Z2207⟩,Z3522,(R (R Z5102 u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5249,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u30 Z1455 30),(R Z5646 u127 127),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6576 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3835⟩,⟨⟨Z519,(R Z5354 u90 90),Z519,Z519⟩,⟨Z1752,Z5805,Z1752,Z1752⟩,⟨(R u121 Z2950 121),Z7179,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4531⟩,⟨⟨(R u1 Z814 1),Z5434,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1997 7),Z6086,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3331,Z7563,Z3331,Z3331⟩,Z4988⟩,⟨⟨Z1114,(R (R Z5555 u93 93) u117 117),Z1114,Z1114⟩,⟨(R u48 Z2247 48),(R Z6336 u80 80),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3575,(R (R Z5126 u84 84) u127 127)⟩⟩,⟨⟨⟨Z291,(R Z5291 u127 127),Z291,Z291⟩,⟨Z1554,(R Z5671 u127 127),Z1554,Z1554⟩,⟨(R u116 Z2695 116),(R Z6644 u99 99),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3882⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5372 u90 90) u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1788,Z5866,Z1788,Z1788⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7261,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4922⟩,⟨⟨Z882,(R Z5472 u127 127),Z882,Z882⟩,⟨(R u57 Z2095 57),Z6154,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3384,Z7708,Z3384,Z3384⟩,(R Z5051 u117 117)⟩,⟨⟨Z1182,(R Z5579 u93 93),Z1182,Z1182⟩,⟨(R Z2289 u112 112),Z6400,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3651,(R Z5169 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5188 u84 84) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1205 u23 23),(R Z5584 u93 93),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6416,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3689⟩,⟨⟨(R Z298 u69 69),Z5304,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1572,(R Z5683 u117 117),Z1572,Z1572⟩,⟨(R u116 Z2704 116),Z6672,(R u116 Z2704 116),(R u116 Z2704 116)⟩,(R Z4057 u90 90)⟩,⟨⟨Z599,(R Z5379 u90 90),Z599,Z599⟩,⟨Z1820,(R Z5872 u127 127),Z1820,Z1820⟩,⟨(R u57 Z3021 57),Z7291,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4927⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5498 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),Z6178,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3415,(R Z7733 u28 28),Z3415,Z3415⟩,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5207 u90 90) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5604 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u48 Z2407 48),Z6492,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3760⟩,⟨⟨(R u1 Z392 1),(R Z5324 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1663 1),Z5729,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2815 126),(R Z6845 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4261 u90 90)⟩,⟨⟨Z657,(R Z5403 u90 90),Z657,Z657⟩,⟨Z1894,Z5988,Z1894,Z1894⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7402 u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R Z4948 u90 90) u117 117)⟩,⟨⟨Z973,(R Z5521 u93 93),Z973,Z973⟩,⟨Z2166,Z6240,Z2166,Z2166⟩,⟨Z3491,Z7793,Z3491,Z3491⟩,(R (R Z5079 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5231 u93 93) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1390,Z5622,Z1390,Z1390⟩,⟨(R u57 Z2515 57),(R Z6536 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3806⟩,⟨⟨Z473,(R Z5342 u90 90),Z473,Z473⟩,⟨Z1734,(R Z5783 u117 117),Z1734,Z1734⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7079 u80 80),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4375 u93 93)⟩,⟨⟨(R u7 Z716 7),(R Z5419 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1975,Z6028,Z1975,Z1975⟩,⟨(R (R Z3234 u61 61) u64 64),Z7489,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨Z1077,(R Z5539 u93 93),Z1077,Z1077⟩,⟨Z2222,(R Z6304 u80 80),Z2222,Z2222⟩,Z3547,(R (R Z5109 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5266,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5652 u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2611,(R Z6602 u99 99),Z2611,Z2611⟩,Z3859⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5360 u90 90),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1757,(R Z5816 u127 127),Z1757,Z1757⟩,⟨(R u121 Z2955 121),(R Z7199 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4707 u127 127)⟩,⟨⟨(R u65 Z840 65),Z5441,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 Z2042 40),Z6108,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3341,Z7601,Z3341,Z3341⟩,Z5006⟩,⟨⟨(R Z1128 u94 94),(R Z5561 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2256,Z6352,Z2256,Z2256⟩,Z3610,(R Z5145 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5194 u90 90) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1212 87),Z5588,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2342,Z6426,Z2342,Z2342⟩,Z3710⟩,⟨⟨(R u7 Z335 7),(R Z5308 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5699,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6700,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,(R Z4121 u84 84)⟩,⟨⟨Z620,(R Z5384 u90 90),Z620,Z620⟩,⟨Z1827,Z5962,Z1827,Z1827⟩,⟨(R u57 Z3031 57),Z7308,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4934⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5508 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2125 121),Z6192,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3425,(R (R Z7741 u28 28) u99 99),Z3425,Z3425⟩,(R Z5064 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5217,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1363 u28 28),Z5608,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z6504,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3776⟩,⟨⟨(R u65 Z418 65),(R (R Z5329 u90 90) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1703 65),Z5750,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2826,Z6859,Z2826,Z2826⟩,(R Z4271 u90 90)⟩,⟨⟨Z683,(R (R Z5407 u90 90) u127 127),Z683,Z683⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5996,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u116 Z3117 116),(R Z7440 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4952 u93 93)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5526 u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2186,(R Z6256 u28 28),Z2186,Z2186⟩,⟨Z3505,Z7812,Z3505,Z3505⟩,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5235,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1427,Z5627,Z1427,Z1427⟩,⟨(R u121 Z2542 121),(R Z6554 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3823⟩,⟨⟨Z484,(R Z5347 u90 90),Z484,Z484⟩,⟨Z1739,(R Z5788 u127 127),Z1739,Z1739⟩,⟨(R u57 Z2940 57),Z7114,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4397 u93 93)⟩,⟨⟨(R u7 Z723 7),(R Z5423 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6044 u80 80),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z3321,(R Z7512 u28 28),Z3321,Z3321⟩,Z4979⟩,⟨⟨(R u30 Z1087 30),(R Z5546 u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2239 u99 99),(R Z6316 u80 80),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3563,(R (R Z5113 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5275,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5659 u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2634 u52 52),Z6620,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3863⟩,⟨⟨(R u76 Z581 76),(R Z5364 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1761,(R Z5832 u117 117),Z1761,Z1761⟩,⟨(R u121 Z2959 121),Z7234,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4908 u84 84)⟩,⟨⟨(R u65 Z851 65),Z5449,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6120,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z3357,Z7659,Z3357,Z3357⟩,Z5021⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5565 u93 93) u127 127),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u76 Z2272 76),Z6366,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3633,(R (R Z5153 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5198 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1239 57),Z5593,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2382 126),Z6448,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3722⟩,⟨⟨(R u7 Z339 7),(R Z5312 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1614,Z5705,Z1614,Z1614⟩,⟨Z2735,(R Z6789 u80 80),Z2735,Z2735⟩,(R Z4147 u84 84)⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z5388 u90 90),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u116 Z1858 116),(R Z5972 u80 80),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z3046 121),Z7340,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4939 u90 90)⟩,⟨⟨(R Z938 u23 23),(R Z5512 u93 93),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2136,(R Z6206 u99 99),Z2136,Z2136⟩,⟨Z3443,(R (R Z7751 u28 28) u99 99),Z3443,Z3443⟩,(R Z5070 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5222 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1372,(R Z5613 u117 117),Z1372,Z1372⟩,⟨(R u48 (R u40 Z2459 40) 48),Z6512,(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,Z3783⟩,⟨⟨(R u65 Z430 65),(R (R Z5334 u90 90) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1718,Z5758,Z1718,Z1718⟩,⟨Z2836,Z6878,Z2836,Z2836⟩,(R Z4291 u90 90)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5411 u90 90) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1924,(R Z6004 u99 99),Z1924,Z1924⟩,⟨(R u126 Z3198 126),(R (R Z7449 u28 28) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4966 u93 93)⟩,⟨⟨Z1032,(R Z5530 u93 93),Z1032,Z1032⟩,⟨Z2194,Z6272,Z2194,Z2194⟩,⟨Z3517,(R Z7829 u99 99),Z3517,Z3517⟩,(R (R Z5088 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5244,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1449 30),(R Z5642 u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6570,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3829⟩,⟨⟨(R Z515 u12 12),(R (R Z5351 u90 90) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1746,(R Z5795 u127 127),Z1746,Z1746⟩,⟨(R u57 Z2947 57),(R Z7157 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4411 u93 93)⟩,⟨⟨(R u48 Z774 48),(R Z5428 u93 93),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u7 Z1993 7),Z6060,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3326,Z7533,Z3326,Z3326⟩,Z4985⟩,⟨⟨(R Z1099 u54 54),(R (R Z5550 u93 93) u127 127),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u48 Z2243 48),(R (R Z6324 u80 80) u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3570,(R Z5117 u84 84)⟩⟩,⟨⟨⟨Z268,Z5287,Z268,Z268⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5668 u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2665 u99 99),(R Z6632 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3875⟩,⟨⟨(R u76 Z588 76),(R (R Z5369 u90 90) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1773,Z5854,Z1773,Z1773⟩,⟨(R u121 Z2963 121),(R Z7248 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4917 u84 84) u117 117)⟩,⟨⟨Z875,(R Z5463 u127 127),Z875,Z875⟩,⟨(R u57 Z2089 57),Z6136,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3375,(R Z7688 u28 28),Z3375,Z3375⟩,(R Z5046 u127 127)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5576 u93 93) u127 127),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u76 Z2283 76),Z6390,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3645,(R (R Z5161 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5203 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1276 121),(R Z5597 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2394 126),(R Z6468 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3738⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z5316 u90 90),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5713 u117 117),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6839 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4211⟩,⟨⟨Z652,(R (R Z5393 u90 90) u117 117),Z652,Z652⟩,⟨Z1871,Z5980,Z1871,Z1871⟩,⟨(R u121 Z3059 121),Z7366,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4943 u90 90)⟩,⟨⟨Z958,(R (R Z5517 u93 93) u117 117),Z958,Z958⟩,⟨(R (R Z2157 u46 46) u58 58),Z6222,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3471,Z7775,Z3471,Z3471⟩,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5226 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1381,Z5617,Z1381,Z1381⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6524,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3789⟩,⟨⟨Z460,(R (R Z5338 u90 90) u93 93),Z460,Z460⟩,⟨Z1726,Z5777,Z1726,Z1726⟩,⟨(R Z2848 u23 23),(R Z6993 u28 28),(R Z2848 u23 23),(R Z2848 u23 23)⟩,(R Z4303 u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z5415 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6016,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7465 u80 80),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R Z4970 u93 93)⟩,⟨⟨(R Z1049 u23 23),(R Z5534 u93 93),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2210,(R Z6294 u80 80),Z2210,Z2210⟩,Z3524,(R (R Z5103 u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5252,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1458,(R Z5647 u117 117),Z1458,Z1458⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6580,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3837⟩,⟨⟨(R u76 Z522 76),(R Z5355 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1753,(R Z5810 u127 127),Z1753,Z1753⟩,⟨(R u121 Z2951 121),Z7185,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4539 u117 117)⟩,⟨⟨(R u1 Z817 1),Z5435,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z6092,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z3333,Z7572,Z3333,Z3333⟩,Z4989⟩,⟨⟨Z1121,(R Z5556 u93 93),Z1121,Z1121⟩,⟨(R u48 Z2248 48),(R Z6338 u80 80),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3579,(R Z5136 u84 84)⟩⟩,⟨⟨⟨Z293,Z5300,Z293,Z293⟩,⟨Z1557,Z5672,Z1557,Z1557⟩,⟨(R u116 Z2697 116),(R Z6650 u99 99),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3883⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5373 u90 90),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1790,(R Z5867 u127 127),Z1790,Z1790⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7262,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4923 u93 93)⟩,⟨⟨Z885,(R Z5480 u127 127),Z885,Z885⟩,⟨(R u57 Z2099 57),Z6168,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3385,Z7711,Z3385,Z3385⟩,(R (R Z5053 u117 117) u127 127)⟩,⟨⟨Z1195,(R (R Z5580 u93 93) u127 127),Z1195,Z1195⟩,⟨Z2295,Z6404,Z2295,Z2295⟩,Z3663,(R Z5181 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1206 u23 23),(R (R Z5585 u93 93) u127 127),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6418,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3696⟩,⟨⟨(R u7 Z304 7),Z5305,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1574 u23 23),Z5684,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u116 Z2706 116),Z6690,(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R Z4059 u90 90)⟩,⟨⟨Z606,(R Z5380 u90 90),Z606,Z606⟩,⟨Z1822,Z5954,Z1822,Z1822⟩,⟨(R u57 Z3022 57),(R Z7298 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4931⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5502 u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),Z6180,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3417,(R (R Z7734 u28 28) u99 99),Z3417,Z3417⟩,(R Z5061 u84 84)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5208 u93 93),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1341,Z5605,Z1341,Z1341⟩,⟨(R u48 Z2409 48),Z6498,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3762⟩,⟨⟨(R u1 Z398 1),(R (R Z5326 u90 90) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1666 1),(R Z5731 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2816 126),(R Z6849 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u30 Z658 30),(R (R Z5404 u90 90) u117 117),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1897,(R Z5990 u28 28),Z1897,Z1897⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7430 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4949 u90 90)⟩,⟨⟨Z976,(R Z5522 u93 93),Z976,Z976⟩,⟨Z2177,Z6244,Z2177,Z2177⟩,⟨Z3498,(R Z7799 u99 99),Z3498,Z3498⟩,(R (R Z5080 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5232 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1391,Z5623,Z1391,Z1391⟩,⟨(R u57 Z2518 57),(R Z6538 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3808⟩,⟨⟨(R u76 Z477 76),(R Z5343 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1735,(R (R Z5785 u117 117) u127 127),Z1735,Z1735⟩,⟨(R u116 Z2911 116),Z7083,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4383 u93 93)⟩,⟨⟨(R u7 Z719 7),(R Z5420 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1976 u104 104),Z6032,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7497,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4976 u93 93)⟩,⟨⟨(R u30 Z1078 30),(R Z5540 u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2236 u99 99),(R Z6306 u80 80),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3548,(R (R Z5110 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5267 u127 127),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5653,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2613,(R Z6604 u99 99),Z2613,Z2613⟩,Z3860⟩,⟨⟨(R u76 Z574 76),(R Z5361 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1758,(R Z5828 u117 117),Z1758,Z1758⟩,⟨(R u121 Z2956 121),Z7203,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4904 u84 84)⟩,⟨⟨(R u65 Z843 65),Z5443,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z6112 u80 80),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z3351,Z7627,Z3351,Z3351⟩,Z5007⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5562 u93 93) u117 117),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u48 Z2259 48),Z6354,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3611,(R Z5146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5195 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z1217 87),Z5589,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z2344,Z6428,Z2344,Z2344⟩,Z3713⟩,⟨⟨(R u7 Z336 7),(R (R Z5309 u117 117) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1606,(R Z5701 u127 127),Z1606,Z1606⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6708,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R Z4123 u84 84)⟩,⟨⟨Z623,(R Z5385 u90 90),Z623,Z623⟩,⟨(R u40 Z1829 40),Z5964,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u57 Z3032 57),Z7311,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4936 u127 127)⟩,⟨⟨Z917,(R Z5509 u93 93),Z917,Z917⟩,⟨(R u121 Z2126 121),(R Z6196 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,(R Z7742 u28 28),Z3427,Z3427⟩,(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5218 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1364 u28 28),Z5609,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R Z6506 u99 99),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127)⟩,Z3778⟩,⟨⟨(R u65 Z421 65),(R (R Z5330 u90 90) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1704 65),(R Z5752 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2827,Z6860,Z2827,Z2827⟩,(R Z4275 u90 90)⟩,⟨⟨Z687,(R (R Z5408 u90 90) u117 117),Z687,Z687⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5998,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R Z3120 u128 128),(R Z7443 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4955⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5527 u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2187,Z6260,Z2187,Z2187⟩,⟨Z3506,Z7814,Z3506,Z3506⟩,(R (R Z5085 u84 84) u90 90)⟩⟩,⟨⟨⟨Z87,Z5236,Z87,Z87⟩,⟨(R u76 Z1430 76),Z5629,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2547 121),(R Z6558 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3825⟩,⟨⟨(R Z491 u90 90),(R (R Z5348 u90 90) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1740,(R Z5792 u117 117),Z1740,Z1740⟩,⟨(R u57 Z2941 57),Z7124,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4399 u93 93)⟩,⟨⟨(R u7 Z725 7),(R Z5425 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6050,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z3322,Z7518,Z3322,Z3322⟩,Z4980⟩,⟨⟨Z1088,(R (R Z5547 u93 93) u117 117),Z1088,Z1088⟩,⟨(R Z2240 u99 99),(R Z6318 u80 80),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3564,(R (R (R Z5114 u84 84) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5276 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5661,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2635 u52 52),Z6626,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3864⟩,⟨⟨(R u76 Z582 76),(R Z5365 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1762,(R Z5836 u127 127),Z1762,Z1762⟩,⟨(R u121 Z2960 121),Z7237,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4910 u84 84)⟩,⟨⟨Z859,(R Z5450 u117 117),Z859,Z859⟩,⟨(R u40 Z2053 40),Z6124,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3359,Z7666,Z3359,Z3359⟩,(R Z5028 u127 127)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5573 u93 93) u117 117),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u76 Z2277 76),Z6370,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3635,(R Z5155 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5199 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1248 57),(R Z5594 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2384 126),Z6450,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3733⟩,⟨⟨(R u7 Z340 7),(R (R Z5313 u90 90) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1637,(R Z5706 u127 127),Z1637,Z1637⟩,⟨(R (R Z2740 u54 54) u61 61),Z6794,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4189 u90 90)⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R (R Z5389 u90 90) u127 127),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u116 Z1860 116),Z5974,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z3047 121),Z7342,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4940 u90 90)⟩,⟨⟨(R Z940 u23 23),(R Z5513 u93 93),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2138,(R Z6208 u99 99),Z2138,Z2138⟩,⟨Z3446,(R (R Z7753 u28 28) u99 99),Z3446,Z3446⟩,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5223 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1373,Z5614,Z1373,Z1373⟩,⟨(R u48 Z2461 48),Z6518,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3784⟩,⟨⟨Z436,(R (R Z5335 u90 90) u93 93),Z436,Z436⟩,⟨Z1720,Z5759,Z1720,Z1720⟩,⟨Z2837,Z6880,Z2837,Z2837⟩,(R Z4295 u90 90)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5412 u90 90) u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u40 Z1925 40),Z6006,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u126 Z3204 126),(R Z7457 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4967 u93 93)⟩,⟨⟨Z1041,(R (R Z5531 u93 93) u127 127),Z1041,Z1041⟩,⟨Z2196,Z6280,Z2196,Z2196⟩,⟨Z3519,(R Z7831 u99 99),Z3519,Z3519⟩,(R Z5089 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5245,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u30 Z1450 30),Z5644,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6572,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3830⟩,⟨⟨(R Z517 u12 12),(R Z5352 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1749,(R Z5803 u117 117),Z1749,Z1749⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7169,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4415 u93 93)⟩,⟨⟨(R Z779 u12 12),(R Z5429 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u7 Z1995 7),(R Z6074 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3327,Z7535,Z3327,Z3327⟩,Z4986⟩,⟨⟨Z1105,(R Z5553 u93 93),Z1105,Z1105⟩,⟨Z2244,(R Z6328 u80 80),Z2244,Z2244⟩,Z3572,(R Z5121 u84 84)⟩⟩,⟨⟨⟨Z270,(R Z5288 u117 117),Z270,Z270⟩,⟨(R u30 Z1521 30),Z5669,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u116 Z2693 116),(R Z6638 u99 99),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3880⟩,⟨⟨(R u76 Z592 76),(R Z5370 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1782,(R Z5861 u127 127),Z1782,Z1782⟩,⟨(R u121 Z2964 121),(R Z7253 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4920 u84 84) u127 127)⟩,⟨⟨Z877,(R Z5469 u117 117),Z877,Z877⟩,⟨(R u57 Z2091 57),(R Z6142 u99 99),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3380,(R Z7693 u28 28),Z3380,Z3380⟩,(R Z5047 u117 117)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5577 u93 93) u117 117),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u76 Z2284 76),Z6392,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3647,(R Z5163 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5204 u90 90) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1277 121),Z5599,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,Z6472,Z2401,Z2401⟩,Z3739⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z5317 u90 90),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5714,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2809 126),(R Z6840 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4231⟩,⟨⟨Z653,(R Z5394 u90 90),Z653,Z653⟩,⟨Z1879,Z5982,Z1879,Z1879⟩,⟨(R u121 Z3060 121),Z7367,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4944 u90 90)⟩,⟨⟨(R u87 Z961 87),(R Z5518 u93 93),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6224,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3472,(R Z7778 u99 99),Z3472,Z3472⟩,(R (R Z5076 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5227 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1384,Z5619,Z1384,Z1384⟩,⟨Z2507,Z6530,Z2507,Z2507⟩,Z3792⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5339 u90 90) u93 93) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1729,(R Z5779 u117 117),Z1729,Z1729⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6995 u28 28),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R Z4307 u90 90)⟩,⟨⟨(R u7 Z710 7),(R (R Z5416 u90 90) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1957,Z6018,Z1957,Z1957⟩,⟨Z3231,(R (R Z7470 u80 80) u99 99),Z3231,Z3231⟩,(R Z4971 u93 93)⟩,⟨⟨(R u87 Z1050 87),(R Z5536 u93 93),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨Z2212,(R Z6298 u80 80),Z2212,Z2212⟩,Z3534,(R (R Z5104 u84 84) u93 93)⟩⟩,⟨⟨⟨Z164,Z5256,Z164,Z164⟩,⟨Z1461,(R Z5648 u117 117),Z1461,Z1461⟩,⟨(R u116 Z2589 116),Z6588,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3840⟩,⟨⟨(R u76 Z523 76),(R Z5357 u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1754,(R (R Z5813 u117 117) u127 127),Z1754,Z1754⟩,⟨(R u121 Z2952 121),(R Z7191 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4555⟩,⟨⟨(R u1 Z823 1),Z5437,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 Z2036 40),Z6098,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3335,Z7574,Z3335,Z3335⟩,(R Z4990 u127 127)⟩,⟨⟨(R Z1124 u94 94),(R Z5557 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2250,(R Z6340 u80 80),Z2250,Z2250⟩,Z3591,(R Z5139 u84 84)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5301,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1560,Z5678,Z1560,Z1560⟩,⟨(R u116 Z2698 116),(R Z6652 u99 99),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3884⟩,⟨⟨(R u76 Z596 76),(R Z5376 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1791,(R Z5868 u127 127),Z1791,Z1791⟩,⟨Z3018,(R Z7274 u99 99),Z3018,Z3018⟩,Z4924⟩,⟨⟨Z889,(R Z5487 u127 127),Z889,Z889⟩,⟨(R u57 Z2102 57),Z6172,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3386,(R Z7714 u99 99),Z3386,Z3386⟩,(R Z5055 u127 127)⟩,⟨⟨Z1200,(R (R Z5581 u93 93) u117 117),Z1200,Z1200⟩,⟨Z2306,Z6406,Z2306,Z2306⟩,Z3665,(R (R Z5182 u84 84) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24156 ok24156)
