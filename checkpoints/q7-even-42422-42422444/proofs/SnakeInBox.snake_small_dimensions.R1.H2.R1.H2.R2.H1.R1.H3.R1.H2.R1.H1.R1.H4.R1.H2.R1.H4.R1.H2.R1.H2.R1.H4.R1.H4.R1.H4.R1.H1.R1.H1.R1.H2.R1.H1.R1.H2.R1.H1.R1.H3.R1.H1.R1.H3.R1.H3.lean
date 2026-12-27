import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s24794 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567329038380) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 917590) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827885064449117683724) (lf 7010438364923710062604) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 8121147495)) (node (node (lf 1663115) (lf 13690830872) (lf 1663115) (lf 1663115)) (node (lf 12349489316) (lf 9150422830154240180278) (lf 12349489316) (lf 12349489316)) (node (lf 12544308438262509879316) (lf 101166478606356) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3162391)) (node (node (lf 1237015) (lf 125354795368476) (lf 1237015) (lf 1237015)) (node (lf 106115691405487) (lf 918839884214009920) (lf 106115691405487) (lf 106115691405487)) (node (lf 17248821471) (lf 909823886718533664) (lf 17248821471) (lf 17248821471)) (lf 3293511)) (node (node (lf 53328528744465) (lf 11543593004) (lf 53328528744465) (lf 53328528744465)) (node (lf 7822338331541218279556) (lf 125351842627684) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136904835915977) (lf 3473789))) (node (node (node (lf 1204359) (lf 102262098051083) (lf 1204359) (lf 1204359)) (node (lf 792728653582860428) (lf 16643981424) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854107422429315212) (lf 882782497342226444) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16712130745)) (node (node (lf 253969) (lf 837769590141796376) (lf 253969) (lf 253969)) (node (lf 105015642841255) (lf 9150539923744552026166) (lf 105015642841255) (lf 105015642841255)) (node (lf 16644735176) (lf 1044943972181000212) (lf 16644735176) (lf 16644735176)) (lf 3359011)) (node (node (lf 18143619751945) (lf 7084369465202851627036) (lf 18143619751945) (lf 18143619751945)) (node (lf 1441187618913386528) (lf 9150611991234194735176) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 57731139018789) (lf 1044949469739221024) (lf 57731139018789) (lf 57731139018789)) (lf 3391829)) (node (node (lf 11476983971) (lf 109963645616186) (lf 11476983971) (lf 11476983971)) (node (lf 1035937878814244998) (lf 7010438362724686807048) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7584194661) (lf 10470121500))) (node (node (node (lf 9463472261) (lf 116557561593940) (lf 9463472261) (lf 9463472261)) (node (lf 11879702695) (lf 8265006130714777223212) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 8560081960708442816524) (lf 13893198023) (lf 13893198023)) (lf 210014640521278)) (node (node (lf 1433759) (lf 109958276907032) (lf 1433759) (lf 1433759)) (node (lf 34638576050203) (lf 864793388808405050) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321693) (lf 8560081966206000955414) (lf 6510321693) (lf 6510321693)) (lf 3211569)) (node (node (lf 18143888187405) (lf 7822320292945868685340) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 1008918474234003532) (lf 15235326147) (lf 15235326147)) (node (lf 7047274567) (lf 909828291207708714) (lf 7047274567) (lf 7047274567)) (lf 3506533)) (node (node (lf 1026915284114751620) (lf 126456722931776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512069) (lf 7305766411889671651336) (lf 13490512069) (lf 13490512069)) (lf 876647) (lf 12885426187))) (node (node (node (lf 79791760533807327459983364) (lf 136348770959472) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105564995960976) (lf 1116987273641639980) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322191048) (lf 747682203089190932) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3211529)) (node (node (lf 14026940557) (lf 123152416636952) (lf 14026940557) (lf 14026940557)) (node (lf 4094124061) (lf 1026922976333447226) (lf 4094124061) (lf 4094124061)) (node (lf 6510338135) (lf 765696601867157530) (lf 6510338135) (lf 6510338135)) (lf 3350935)) (node (node (lf 4228112407) (lf 1008892085552283676) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853827) (lf 1035944469642133588) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108012517094375590) (lf 1044942878038360132) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359091)) (node (node (lf 58826892337187) (lf 125358016593996) (lf 58826892337187) (lf 58826892337187)) (node (lf 15638012041) (lf 76967961591820) (lf 15638012041) (lf 15638012041)) (lf 811091) (lf 16643981323)))) (node (node (node (node (lf 155659) (lf 918834388870463542) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651596) (lf 15033253984) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082885) (lf 7674521151578461880332) (lf 114912724082885) (lf 114912724082885)) (lf 974903)) (node (node (lf 81000834017446539126980612) (lf 15301640216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 8486367065097252634678) (lf 1499191) (lf 1499191)) (node (lf 120960574963908) (lf 936845484885409812) (lf 120960574963908) (lf 120960574963908)) (lf 3162395)) (node (node (lf 47832447049751) (lf 136349911810076) (lf 47832447049751) (lf 47832447049751)) (node (lf 7084410014100092207262) (lf 8412724209487914467392) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1859683) (lf 104465953177632) (lf 1859683) (lf 1859683)) (lf 3244363)) (node (node (lf 87046201075363972919787536) (lf 105565330604086) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412670172896167501956) (lf 76973665845260) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 136355080093896) (lf 3383707))) (node (node (node (lf 1335443) (lf 1008911876090232843) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 7084387488397454164012) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 8560027917512914272268) (lf 5436465223) (lf 5436465223)) (lf 16712016057)) (node (node (lf 647199) (lf 1116992771199516696) (lf 647199) (lf 647199)) (node (lf 135801968320663) (lf 1116992771199778870) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967005387) (lf 693636808134836246) (lf 14967005387) (lf 14967005387)) (lf 3227943)) (node (node (lf 87421711769747) (lf 7379535384781250838556) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115624272048) (lf 1117002666804641864) (lf 106115624272048) (lf 106115624272048)) (node (lf 107598678076773038304034852) (lf 7231979450987862016036) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3424599)) (node (node (lf 15235113123) (lf 123157785346106) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 792708304429383688) (lf 44535120453701) (lf 44535120453701)) (lf 7315693613) (lf 85769020735499))) (node (node (node (lf 13221601413) (lf 9329000534) (lf 13221601413) (lf 13221601413)) (node (lf 12819226791) (lf 864785693971841068) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 7674701295563557027852) (lf 1712209) (lf 1712209)) (lf 141303889002688)) (node (node (lf 1187857) (lf 1026932871938015256) (lf 1187857) (lf 1187857)) (node (lf 11584834534455803985946) (lf 864793390553235514) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1843421) (lf 7231979443291280621590) (lf 1843421) (lf 1843421)) (lf 3359031)) (node (node (lf 14765236378) (lf 8265060165114212745244) (lf 14765236378) (lf 14765236378)) (node (lf 14161633475) (lf 9150611993433217990732) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 882806693846089776) (lf 128108608643271) (lf 128108608643271)) (lf 3359083)) (node (node (lf 10847144907794593103878) (lf 112163608428616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107132035271) (lf 7453367386077380771848) (lf 128107132035271) (lf 128107132035271)) (lf 7584161873) (lf 14227767307))) (node (node (node (lf 900799099506311300) (lf 900805692213133336) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3691405347) (lf 1026915280557473836) (lf 3691405347) (lf 3691405347)) (node (lf 1008921229187940496) (lf 891797393312530452) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3326217)) (node (node (lf 1204243) (lf 1117018059967332376) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 1008908578226700346) (lf 1564735) (lf 1564735)) (node (lf 12913153249393488019486) (lf 936833390257373210) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3473729)) (node (node (lf 12819095707) (lf 1035913683316555804) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 125351439925334) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273498697) (lf 7674728344649111994430) (lf 57731273498697) (lf 57731273498697)) (lf 3408249)) (node (node (lf 90068884532267569981440010) (lf 136353133035596) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291179273090748661770) (lf 792710503452540940) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023651) (lf 837764092583575563)))) (node (node (node (node (lf 548883) (lf 1035927979182309430) (lf 548883) (lf 548883)) (node (lf 130304007577771) (lf 15301689444) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301381) (lf 828747003226963980) (lf 121510062301381) (lf 121510062301381)) (lf 16712130791)) (node (node (lf 95118293049477) (lf 16643981336) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091763) (lf 8412634131997808754742) (lf 105015777091763) (lf 105015777091763)) (node (lf 12618104422856248672278) (lf 882809985133166612) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3391773)) (node (node (lf 84023517546408279781031942) (lf 7822194192156302082076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864796144030826654) (lf 9150611986836148224064) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181459491) (lf 127555697704992) (lf 7181459491) (lf 7181459491)) (lf 3391821)) (node (node (lf 2886000675) (lf 12214517814) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 7453115184498247565320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7181459499) (lf 3539327))) (node (node (node (lf 1089541) (lf 109958276907019) (lf 1089541) (lf 1089541)) (node (lf 401455) (lf 8412553061706957799468) (lf 401455) (lf 401455)) (node (lf 6375989323) (lf 828755799320117260) (lf 6375989323) (lf 6375989323)) (lf 761917)) (node (node (lf 1302673) (lf 102261695397912) (lf 1302673) (lf 1302673)) (node (lf 9076653868811560468630) (lf 9150593966940080570422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060556353738) (lf 855766396733489174) (lf 122060556353738) (lf 122060556353738)) (lf 3162411)) (node (node (lf 12550643867) (lf 7379562406379015110684) (lf 12550643867) (lf 12550643867)) (node (lf 1597507) (lf 954875278705459276) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 7231979452087373643814) (lf 128108474179749) (lf 128108474179749)) (lf 3408225)) (node (node (lf 10773348923200854310916) (lf 12483166266) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453641) (lf 1044909887320227848) (lf 44535120453641) (lf 44535120453641)) (lf 15906480301) (lf 85771236016156))) (node (node (node (lf 188423) (lf 123152819290123) (lf 188423) (lf 188423)) (node (lf 11215908654132681342992) (lf 918828889097732140) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192777) (lf 693636807732150292) (lf 62128917192777) (lf 62128917192777)) (lf 3318163)) (node (node (lf 2214731785) (lf 1026937269984591896) (lf 2214731785) (lf 2214731785)) (node (lf 105015911276699) (lf 918836586081779770) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305045) (lf 7453367393773962166294) (lf 15101305045) (lf 15101305045)) (lf 3359035)) (node (node (lf 1302559) (lf 9150503880653881835548) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 1117004865827848268) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 7674701315354766327856) (lf 128108608413863) (lf 128108608413863)) (lf 3162479)) (node (node (lf 127005875298467) (lf 125357748158536) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595147913) (lf 8191246156226359771144) (lf 128106595147913) (lf 128106595147913)) (lf 62129722695729) (lf 15435874315))) (node (node (node (lf 1138699) (lf 85769020735512) (lf 1138699) (lf 1138699)) (node (lf 1466531) (lf 94565517049900) (lf 1466531) (lf 1466531)) (node (lf 1745107) (lf 12348293140) (lf 1745107) (lf 1745107)) (lf 3326221)) (node (node (lf 12013723795) (lf 100066027552796) (lf 12013723795) (lf 12013723795)) (node (lf 35738356211743) (lf 1026922977138868282) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 936849887898239002) (lf 1843297) (lf 1843297)) (lf 3178821)) (node (node (lf 14966841503) (lf 105564659515436) (lf 14966841503) (lf 14966841503)) (node (lf 125908377215173) (lf 1117019159478976598) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642341) (lf 8560226103384309628990) (lf 66528037642341) (lf 66528037642341)) (lf 3506553)) (node (node (lf 783720904639398026) (lf 126458065109076) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13758980291) (lf 891789696731086860) (lf 13758980291) (lf 13758980291)) (lf 1859763) (lf 954857688331354156)))) (node (node (node (node (lf 1204357) (lf 918836583665713163) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 15435956326) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 7674539165976971395084) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1693419988264583272)) (node (node (lf 6346382602072256233604) (lf 1008900880973791256) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135802505339063) (lf 8265096208204882935862) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711852233) (lf 1044939574134423572) (lf 16711852233) (lf 16711852233)) (lf 3522845)) (node (node (lf 819742003734659206) (lf 774704904928591900) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356162593) (lf 918844282260521032) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 936856480001851424) (lf 15504007363) (lf 15504007363)) (lf 3211601)) (node (node (lf 11208532131) (lf 12214681654) (lf 11208532131) (lf 11208532131)) (node (lf 127007486189767) (lf 936823494652624904) (lf 127007486189767) (lf 127007486189767)) (lf 7584194667) (lf 94560952975371))) (node (node (node (lf 2483134469) (lf 112157702848523) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 9150422824656682041388) (lf 4228243495) (lf 4228243495)) (node (lf 778319) (lf 8560054939110678544396) (lf 778319) (lf 778319)) (lf 1941725)) (node (node (lf 1433739) (lf 1026926274868150296) (lf 1433739) (lf 1433739)) (node (lf 16711688377) (lf 9150620988537844842550) (lf 16711688377) (lf 16711688377)) (node (lf 122059885199514) (lf 7010510428015306260502) (lf 122059885199514) (lf 122059885199514)) (lf 3309867)) (node (node (lf 1286173) (lf 8486367050803601473564) (lf 1286173) (lf 1286173)) (node (lf 6644359235) (lf 112157702930508) (lf 6644359235) (lf 6644359235)) (node (lf 1044961022799544484) (lf 8560226090190170095654) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3539297)) (node (node (lf 11611185285) (lf 116561118134336) (lf 11611185285) (lf 11611185285)) (node (lf 57729259970569) (lf 882806691161735176) (lf 57729259970569) (lf 57729259970569)) (lf 7584178255) (lf 12214951990))) (node (node (node (lf 1237127) (lf 125351842578443) (lf 1237127) (lf 1237127)) (node (lf 106114751783085) (lf 8412670155297269645356) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553901350691461298454544) (lf 855766396733407252) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3514795)) (node (node (lf 5436088337) (lf 7114244120) (lf 5436088337) (lf 5436088337)) (node (lf 104466155389082) (lf 954865382698156090) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832803997) (lf 7674755344256643710998) (lf 14832803997) (lf 14832803997)) (lf 3522875)) (node (node (lf 6375612447) (lf 9150539909450900865052) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021381) (lf 1117009263874195540) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108013067185963174) (lf 936853188446388286) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3342703)) (node (node (lf 1035927981061849222) (lf 136352864600136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 8560226073697495678984) (lf 128106595131529) (lf 128106595131529)) (lf 958563) (lf 917511))) (node (node (node (lf 614411) (lf 12214255640) (lf 614411) (lf 614411)) (node (lf 12282388627) (lf 837769592020877366) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 114354578259988) (lf 1728659) (lf 1728659)) (lf 3260687)) (node (node (lf 945853788618670227) (lf 112160655638556) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4228309039) (lf 7822320312737077985344) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348640) (lf 999892582073188384) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3162439)) (node (node (lf 35736342732825) (lf 11543429164) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747289221) (lf 1035951066711900256) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282160193960349040712) (lf 8191291226307494019142) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375485)) (node (node (lf 1417261) (lf 15033172054) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 1044912086343385100) (lf 44535388921869) (lf 44535388921869)) (lf 958565) (lf 94565113888779))))) (node (node (node (node (node (lf 155653) (lf 1116987274916986924) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 16643981398) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 7231799293808627335180) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8121147479)) (node (node (lf 42334217805837) (lf 14227767320) (lf 42334217805837) (lf 42334217805837)) (node (lf 1507506) (lf 7379562420672666271798) (lf 1507506) (lf 1507506)) (node (lf 12544308438262509764628) (lf 855780690384781332) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3227927)) (node (node (lf 47830433718291) (lf 126454307012636) (lf 47830433718291) (lf 47830433718291)) (node (lf 106115691405471) (lf 9150503900445091135552) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305041) (lf 936845484885409824) (lf 15101305041) (lf 15101305041)) (lf 3342663)) (node (node (lf 53330676293657) (lf 11543642156) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412634141899923931268) (lf 1117018059967430756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136355080093924) (lf 3506557))) (node (node (node (lf 1204363) (lf 102263910432826) (lf 1204363) (lf 1204363)) (node (lf 1062946280693907596) (lf 6863008545114027376684) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898083468) (lf 891789696731185164) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17249018089)) (node (node (lf 385041) (lf 864791188308672536) (lf 385041) (lf 385041)) (node (lf 100617327796375) (lf 1035927976699150390) (lf 100617327796375) (lf 100617327796375)) (node (lf 16644833480) (lf 936859778536783892) (lf 16644833480) (lf 16644833480)) (lf 3195173)) (node (node (lf 1269787) (lf 819740901605031964) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 1035937872572366920) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076773038304280644) (lf 8560054952304818077732) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424597)) (node (node (lf 12013854883) (lf 112162668904506) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177416278150) (lf 7674521149379438624776) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7584194637) (lf 774704907143184412))) (node (node (node (lf 11074084997) (lf 1117009265149542484) (lf 11074084997) (lf 11074084997)) (node (lf 12819243183) (lf 8412580083304722071596) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 855785093665898508) (lf 14966972619) (lf 14966972619)) (lf 17249018081)) (node (node (lf 1695903) (lf 109958679560216) (lf 1695903) (lf 1695903)) (node (lf 32439015923739) (lf 8412580091001303466042) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820749) (lf 855785094336987158) (lf 6241820749) (lf 6241820749)) (lf 3244337)) (node (node (lf 85837127663781805736280076) (lf 8412616103305648078876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13624729795) (lf 9150593979034708475980) (lf 13624729795) (lf 13624729795)) (node (lf 7047274535) (lf 1044936280029069354) (lf 7047274535) (lf 7047274535)) (lf 3228009)) (node (node (lf 1368103) (lf 12885770304) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 7674701293364533772296) (lf 128106595147973) (lf 128106595147973)) (lf 876623) (lf 12886040640))) (node (node (node (lf 9740205138888510980100) (lf 10469212184) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105564995944592) (lf 8412724198492798189612) (lf 105564995944592) (lf 105564995944592)) (node (lf 941365585509941392) (lf 765696601867108372) (lf 941365585509941392) (lf 941365585509941392)) (lf 3227913)) (node (node (lf 11879456905) (lf 123152819290136) (lf 11879456905) (lf 11879456905)) (node (lf 4362575917) (lf 102261695627322) (lf 4362575917) (lf 4362575917)) (node (lf 53332690001951) (lf 855768595756744730) (lf 53332690001951) (lf 53332690001951)) (lf 3375425)) (node (node (lf 6375596055) (lf 1008892085954936860) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 1035944470044786772) (lf 125907571876035) (lf 125907571876035)) (node (lf 1908841) (lf 1044946176573243466) (lf 1908841) (lf 1908841)) (lf 3391859)) (node (node (lf 58827831877675) (lf 126457528238156) (lf 58827831877675) (lf 58827831877675)) (node (lf 8560226109437932765320) (lf 738667307118788620) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 811059) (lf 16644137080)))) (node (node (node (node (lf 286731) (lf 954863185889493046) (lf 286731) (lf 286731)) (node (lf 90673421238057828838834188) (lf 15033303136) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323595) (lf 8559964867118130970636) (lf 130306155323595) (lf 130306155323595)) (lf 7986798679)) (node (node (lf 95118293082253) (lf 15435874328) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307581975) (lf 9150449851752004452406) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470487) (lf 1044931877552914452) (lf 52232641470487) (lf 52232641470487)) (lf 3195163)) (node (node (lf 84022336846697872777953286) (lf 6862963500321660567580) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864796144299327662) (lf 1008911877164236864) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6913040483) (lf 107764488110112) (lf 6913040483) (lf 6913040483)) (lf 3293515)) (node (node (lf 1335331) (lf 109963377180726) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 765696606900404250) (lf 1630279) (lf 1630279)) (lf 136355080077512) (lf 3408255))) (node (node (node (lf 1597587) (lf 105560230330379) (lf 1597587) (lf 1597587)) (node (lf 3288719403) (lf 7379535393577343860780) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 7010510422517748121612) (lf 6376005711) (lf 6376005711)) (lf 1153058410315186360)) (node (node (lf 81605370723245044590002182) (lf 864793387331960856) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651925158) (lf 8486511180285328752694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967005339) (lf 6272586621870053474326) (lf 14967005339) (lf 14967005339)) (lf 3260711)) (node (node (lf 10671595675) (lf 837755299711893532) (lf 10671595675) (lf 10671595675)) (node (lf 140750441922744) (lf 8265096220299510841420) (lf 140750441922744) (lf 140750441922744)) (node (lf 130307497681061) (lf 7674701308757696561188) (lf 130307497681061) (lf 130307497681061)) (lf 3490135)) (node (node (lf 8338730055520019054755) (lf 125356808634426) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259987013) (lf 101164196823048) (lf 57729259987013) (lf 57729259987013)) (lf 7315497005) (lf 85771235967004))) (node (node (node (lf 13221798021) (lf 7516897291) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 7822338316140471222316) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 8560145011103226118156) (lf 53331750395977) (lf 53331750395977)) (lf 3187075)) (node (node (lf 2214731789) (lf 112157300195352) (lf 2214731789) (lf 2214731789)) (node (lf 11584825526706189451290) (lf 9150449853951027707962) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1810645) (lf 7305766419586253045782) (lf 1810645) (lf 1810645)) (lf 3408183)) (node (node (lf 120956816408716) (lf 8412634117704157593628) (lf 120956816408716) (lf 120956816408716)) (node (lf 15235375299) (lf 1035940071595622476) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 909828291610361904) (lf 128108608643239) (lf 128108608643239)) (lf 3391851)) (node (node (lf 10847144912193109417990) (lf 116561655005256) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455614601) (lf 7674728314962298044424) (lf 114912455614601) (lf 114912455614601)) (lf 7584161841) (lf 15033171975))) (node (node (node (lf 109960357789828) (lf 918820090991050776) (lf 109960357789828) (lf 109960357789828)) (node (lf 3959840787) (lf 9150611975841031946284) (lf 3959840787) (lf 3959840787)) (node (lf 1728595) (lf 936833390257324052) (lf 1728595) (lf 1728595)) (lf 3178765)) (node (node (lf 1543675923) (lf 126450951569432) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244535) (lf 1008908578629353530) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321423) (lf 7674611231267590848538) (lf 15101321423) (lf 15101321423)) (lf 3506497)) (node (node (lf 14966579355) (lf 85769424027676) (lf 14966579355) (lf 14966579355)) (node (lf 117111747322053) (lf 125351842578518) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642343) (lf 8560172060188781084734) (lf 66528037642343) (lf 66528037642343)) (lf 3424633)) (node (node (lf 102816082665643) (lf 14227783764) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175328513094859710474) (lf 101164465160204) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 2023635) (lf 864785690750451723)))) (node (node (node (node (lf 548899) (lf 100064887128118) (lf 548899) (lf 548899)) (node (lf 95119232770189) (lf 15301738596) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 7010456379322219577356) (lf 130306155323589) (lf 130306155323589)) (lf 16712130743)) (node (node (lf 112710479093893) (lf 864785690750451736) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107957927) (lf 918834386655871030) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419007622332438) (lf 891817184522125332) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3440925)) (node (node (lf 86871553228934) (lf 8264916049926136627228) (lf 86871553228934) (lf 86871553228934)) (node (lf 860289795624386718) (lf 105560633327680) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504023779) (lf 882809985133166624) (lf 15504023779) (lf 15504023779)) (lf 3457357)) (node (node (lf 3422871587) (lf 123157516910646) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768226848774) (lf 7674476113383164837896) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7181262891) (lf 85771235328024))) (node (node (node (lf 2483101701) (lf 112155958018059) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 8486340038001930223660) (lf 3154468903) (lf 3154468903)) (node (lf 647243) (lf 7305676342096147333132) (lf 647243) (lf 647243)) (lf 1711431637323710524)) (node (node (lf 1433745) (lf 102262098051096) (lf 1433745) (lf 1433745)) (node (lf 12953526455) (lf 1026920777712959542) (lf 12953526455) (lf 12953526455)) (node (lf 122060556353690) (lf 936831191234117654) (lf 122060556353690) (lf 122060556353690)) (lf 3195179)) (node (node (lf 12550660251) (lf 7822284264148849655836) (lf 12550660251) (lf 12550660251)) (node (lf 4765294659) (lf 9150539935839179931724) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 7674701309857208188966) (lf 130307497435301) (lf 130307497435301)) (lf 3440993)) (node (node (lf 11611185315) (lf 136351925076026) (lf 11611185315) (lf 11611185315)) (node (lf 57729259986953) (lf 7010555456314998652936) (lf 57729259986953) (lf 57729259986953)) (lf 130307430383788) (lf 11543085063))) (node (node (node (lf 319495) (lf 1117015862219309152) (lf 319495) (lf 319495)) (node (lf 11216124826914795126800) (lf 918828889500385324) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553310987325458780586000) (lf 82465519747092) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3350935)) (node (node (lf 3288473609) (lf 116555346771992) (lf 3288473609) (lf 3288473609)) (node (lf 105015911211163) (lf 9150503897146556252218) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 7674728322658879438870) (lf 15101305037) (lf 15101305037)) (lf 3391803)) (node (node (lf 2214846491) (lf 8265096193911231774748) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 1026937269984608340) (lf 55530505183301) (lf 55530505183301)) (node (lf 127008828350631) (lf 8560145030894435418160) (lf 127008828350631) (lf 127008828350631)) (lf 3244399)) (node (node (lf 127005875364007) (lf 126457259802696) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035269) (lf 8560181037701221892104) (lf 128107132035269) (lf 128107132035269)) (lf 62129454063665) (lf 1106026))) (node (node (node (lf 106507) (lf 85769423388696) (lf 106507) (lf 106507)) (node (lf 1466515) (lf 7084387493895012302902) (lf 1466515) (lf 1466515)) (node (lf 14295916739) (lf 104457765650452) (lf 14295916739) (lf 14295916739)) (lf 3162383)) (node (node (lf 14161207443) (lf 102265050841116) (lf 14161207443) (lf 14161207443)) (node (lf 4362592311) (lf 9150611983537613340730) (lf 4362592311) (lf 4362592311)) (node (lf 53332690051105) (lf 7674701303260138422298) (lf 53332690051105) (lf 53332690051105)) (lf 3195205)) (node (node (lf 999903581552459926) (lf 109962706092076) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111478853765) (lf 7517061206) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129454227529) (lf 7674737355146901635140) (lf 62129454227529) (lf 62129454227529)) (lf 3539321)) (node (node (lf 837765199746654346) (lf 14227947604) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 927853687049044106) (lf 909804095509004300) (lf 927853687049044106) (lf 927853687049044106)) (lf 1728691) (lf 94563771711499)))) (node (node (node (node (lf 1335429) (lf 102260353220619) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 136354877866086) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 765688905285763084) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1693419988264583272)) (node (node (lf 7526974222789667537028) (lf 1026915279751708696) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101717107859607) (lf 8412670160794827784246) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950537) (lf 909834881834975252) (lf 16711950537) (lf 16711950537)) (lf 3178785)) (node (node (lf 18143619768341) (lf 774704905331245084) (lf 18143619768341) (lf 18143619768341)) (node (lf 1441187619047702576) (lf 8412670170690432434248) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15504007331) (lf 936857579513495584) (lf 15504007331) (lf 15504007331)) (lf 3244369)) (node (node (lf 11476967587) (lf 12214730806) (lf 11476967587) (lf 11476967587)) (node (lf 127007486173379) (lf 1044909887320129544) (lf 127007486173379) (lf 127007486173379)) (lf 7315742821) (lf 94567328481304))) (node (node (node (lf 4630618117) (lf 116554004594699) (lf 4630618117) (lf 4630618117)) (node (lf 385063) (lf 7379562415175108132908) (lf 385063) (lf 385063)) (node (lf 14027448523) (lf 828759097855049740) (lf 14027448523) (lf 14027448523)) (lf 17181802716)) (node (node (lf 1695883) (lf 105560632983576) (lf 1695883) (lf 1695883)) (node (lf 136352328261814) (lf 100063075188790) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810525) (lf 7674593214670058078230) (lf 1810525) (lf 1810525)) (lf 3391789)) (node (node (lf 18143888236565) (lf 864776897476165660) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 1117004865827684428) (lf 13356277955) (lf 13356277955)) (node (lf 1062975421309026468) (lf 828759099868315690) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3391845)) (node (node (lf 15369347237) (lf 12885606464) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874249) (lf 936849886690279432) (lf 57729796874249) (lf 57729796874249)) (lf 925799) (lf 12482723847))) (node (node (node (lf 1368199) (lf 7517061131) (lf 1368199) (lf 1368199)) (node (lf 864788446912544912) (lf 954857686116761644) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912858317001) (lf 936831191234035732) (lf 114912858317001) (lf 114912858317001)) (lf 3547567)) (node (node (lf 5436219409) (lf 7516897304) (lf 5436219409) (lf 5436219409)) (node (lf 102816283967642) (lf 954865383100809274) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832738461) (lf 8191291199919214952470) (lf 14832738461) (lf 14832738461)) (lf 3244351)) (node (node (lf 2080595991) (lf 85769423863836) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 1008922871877861460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1044962122311188646) (lf 999903583229689918) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3408241)) (node (node (lf 1035927981531652230) (lf 116561923440716) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15638077641) (lf 8560289124092278980616) (lf 15638077641) (lf 15638077641)) (lf 974947) (lf 1106032))) (node (node (node (lf 1155211) (lf 12482723864) (lf 1155211) (lf 1155211)) (node (lf 12550824099) (lf 8412553067204515938358) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 127550328406036) (lf 1744981) (lf 1744981)) (lf 3293455)) (node (node (lf 46730922074131) (lf 116558702215196) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228309023) (lf 900825484362317888) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600452128) (lf 855780690384781344) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3211591)) (node (node (lf 53328528777241) (lf 123156845821996) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311429) (lf 123152819372128) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282196226605860044872) (lf 8560226107782356140102) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3391869)) (node (node (lf 26941055131685) (lf 15301640278) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132458688581) (lf 5682272791614206427148) (lf 51132458688581) (lf 51132458688581)) (lf 958549) (lf 94567328989228))))) (node (node (node (node (node (lf 286725) (lf 837769590141796363) (lf 286725) (lf 286725)) (node (lf 33538393350157) (lf 125359358771296) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939107644646129676) (lf 7305586270103599759372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8121147447)) (node (node (lf 80999653353768227677749252) (lf 704536) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1458340) (lf 7822284278442500816950) (lf 1458340) (lf 1458340)) (node (lf 14295916741) (lf 882802288551657492) (lf 14295916741) (lf 14295916741)) (lf 3277079)) (node (node (lf 30238650343447) (lf 10469851164) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911309487) (lf 954868681233039424) (lf 105015911309487) (lf 105015911309487)) (node (lf 17248821457) (lf 999895880608120864) (lf 17248821457) (lf 17248821457)) (lf 3490121)) (node (node (lf 87045020344130017658339344) (lf 136350985551916) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412670170696942895236) (lf 126451354255462) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 128108541542600) (lf 3539325))) (node (node (node (lf 1335435) (lf 918839882200645643) (lf 1335435) (lf 1335435)) (node (lf 1062944631225090188) (lf 7084369473998944649260) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695823) (lf 936825693675978764) (lf 1695823) (lf 1695823)) (lf 141303956185273)) (node (node (lf 647185) (lf 1026920777309929496) (lf 647185) (lf 647185)) (node (lf 105015642742935) (lf 100062672371766) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354475966664) (lf 999913472794427412) (lf 136354475966664) (lf 136354475966664)) (lf 3162407)) (node (node (lf 10404098780955983101962) (lf 9150404801462079504412) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 141300197744825) (lf 1035937872975020104) (lf 141300197744825) (lf 141300197744825)) (node (lf 107598678076773038304280612) (lf 8560081973902582349860) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490133)) (node (node (lf 15235080355) (lf 116560715481146) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 8559964864919107715080) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7584194605) (lf 819740903416971292))) (node (node (node (lf 13221568645) (lf 125351037157387) (lf 13221568645) (lf 13221568645)) (node (lf 11745452199) (lf 8486367059599694495788) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 7305766414088694906892) (lf 14966972615) (lf 14966972615)) (lf 17249018049)) (node (node (lf 1695919) (lf 954875276826345496) (lf 1695919) (lf 1695919)) (node (lf 11584834534455804051498) (lf 8486367067296275890234) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6241820701) (lf 882806692101259286) (lf 6241820701) (lf 6241820701)) (lf 3309873)) (node (node (lf 85837127663780156267462668) (lf 900805694897848348) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161600707) (lf 1026932872340865100) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 8191210146121038413866) (lf 57731273252903) (lf 57731273252903)) (lf 3309929)) (node (node (lf 56628540203047) (lf 12885819456) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 8560145008904202862600) (lf 110514274869385) (lf 110514274869385)) (lf 876591) (lf 13690830855))) (node (node (node (lf 9740205143287027277830) (lf 774704900767711256) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1466419) (lf 1008900882047959084) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 855768595756695572) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3260681)) (node (node (lf 14026940553) (lf 125351439925272) (lf 14026940553) (lf 14026940553)) (node (lf 4362575901) (lf 102262098280506) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 882790193923620890) (lf 6510338079) (lf 6510338079)) (lf 3408193)) (node (node (lf 6375858207) (lf 9150593952646429409308) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 116555749605460) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454243941) (lf 1044949475108126800) (lf 62129454243941) (lf 62129454243941)) (lf 3252619)) (node (node (lf 90067113590792198824411146) (lf 13691076684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 747674506507747340) (lf 1663051) (lf 1663051)) (lf 679987) (lf 819749693805658123)))) (node (node (node (node (lf 548875) (lf 100064886964278) (lf 548875) (lf 548875)) (node (lf 97318390292645) (lf 136354475212896) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 6125012663782550487052) (lf 114912724082829) (lf 114912724082829)) (lf 7986798647)) (node (node (lf 112710479126669) (lf 868376) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512784544503578662) (lf 7822338321638029361206) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641372183) (lf 104465953177620) (lf 52232641372183) (lf 52232641372183)) (lf 3277083)) (node (node (lf 84023517438318590189256710) (lf 7084324429206577840156) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 864796144299327646) (lf 1026926275271098432) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7181475939) (lf 108863999754272) (lf 7181475939) (lf 7181475939)) (lf 3342667)) (node (node (lf 2617548835) (lf 112162400469046) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 630578715964833800) (lf 56630687899719) (lf 56630687899719)) (lf 59930565173323) (lf 3441023))) (node (node (node (lf 1597603) (lf 105562445267008) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 7822257251347178405932) (lf 3288719399) (lf 3288719399)) (node (lf 663631) (lf 8191102043237306908684) (lf 663631) (lf 663631)) (lf 893021)) (node (node (lf 1187979) (lf 918836583665713176) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925142) (lf 1008906379203444790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14966939803) (lf 792716001010778134) (lf 14966939803) (lf 14966939803)) (lf 3309863)) (node (node (lf 102814874558611) (lf 837755300114546716) (lf 102814874558611) (lf 102814874558611)) (node (lf 140750441922736) (lf 8412670172889455689804) (lf 140750441922736) (lf 140750441922736)) (node (lf 125909316706469) (lf 7010555472807673069606) (lf 125909316706469) (lf 125909316706469)) (lf 3277151)) (node (node (lf 1351717) (lf 126456320278586) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 855758700152094728) (lf 40136939708425) (lf 40136939708425)) (lf 15906676941) (lf 85769423388679))) (node (node (node (lf 882795696314450053) (lf 123152416636939) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 62126769446957) (lf 918828887755554860) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 7453367388276404027404) (lf 62127843418185) (lf 62127843418185)) (lf 3195139)) (node (node (lf 3288473613) (lf 112157702848536) (lf 3288473613) (lf 3288473613)) (node (lf 11584834533905444192282) (lf 8412634134196832010298) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1810637) (lf 7674701301061115166742) (lf 1810637) (lf 1810637)) (lf 3424567)) (node (node (lf 120956816408716) (lf 918820093004709916) (lf 120956816408716) (lf 120956816408716)) (node (lf 1613893) (lf 1035940071998275660) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 7231979457584931782704) (lf 135805324288199) (lf 135805324288199)) (lf 3441003)) (node (node (lf 88859811120685952352403462) (lf 13422477384) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638012103) (lf 8560172030501967134728) (lf 15638012103) (lf 15638012103)) (lf 7583965233) (lf 15033171979))) (node (node (node (lf 109960827576454) (lf 954848888546885656) (lf 109960827576454) (lf 109960827576454)) (node (lf 1499315) (lf 1035922479409578028) (lf 1499315) (lf 1499315)) (node (lf 5839167571) (lf 93461307195412) (lf 5839167571) (lf 5839167571)) (lf 3195149)) (node (node (lf 1812127763) (lf 7517061144) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244511) (lf 9150593969139103825978) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321375) (lf 828759098794573850) (lf 15101321375) (lf 15101321375)) (lf 3522881)) (node (node (lf 12819095703) (lf 100067101294636) (lf 12819095703) (lf 12819095703)) (node (lf 125907840344261) (lf 1117018059967332438) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243913) (lf 7674737351848366751806) (lf 62129454243913) (lf 62129454243913)) (lf 3449251)) (node (node (lf 102815948431523) (lf 123159530176596) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175328513094792527882) (lf 855760899175251980) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2023603) (lf 918828891312324652)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100063074762763) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 136354743648356) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 7231817308207136849932) (lf 130306155323533) (lf 130306155323533)) (lf 16577781943)) (node (node (lf 112711552835717) (lf 918828887084204056) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091751) (lf 918834387058524214) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101239497) (lf 909831583300042772) (lf 15101239497) (lf 15101239497)) (lf 3473693)) (node (node (lf 100065692762246) (lf 8412490002516081475612) (lf 100065692762246) (lf 100065692762246)) (node (lf 1581121) (lf 1116998268758081600) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 936853181466918944) (lf 15369789635) (lf 15369789635)) (lf 3490125)) (node (node (lf 6644097059) (lf 125356540198966) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768159698950) (lf 792708304429285384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13355929156955920744490) (lf 1105944))) (node (node (node (lf 4630585349) (lf 112157300195339) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 837764095804915756) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 7453250294686092181516) (lf 6375989319) (lf 6375989319)) (lf 2105581)) (node (node (lf 1695889) (lf 1116994970222805016) (lf 1695889) (lf 1695889)) (node (lf 16711622839) (lf 1026920778115612726) (lf 16711622839) (lf 16711622839)) (node (lf 122060556288154) (lf 1044917583901622294) (lf 122060556288154) (lf 122060556288154)) (lf 3244331)) (node (node (lf 12550627475) (lf 864776896133988380) (lf 12550627475) (lf 12550627475)) (node (lf 5033730115) (lf 1026932871938097228) (lf 5033730115) (lf 5033730115)) (node (lf 1062977070778040516) (lf 8560145025396877279270) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3490145)) (node (node (lf 125905692565667) (lf 109964048269376) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874309) (lf 8560081958509419560968) (lf 57729796874309) (lf 57729796874309)) (lf 7584178279) (lf 11543863340))) (node (node (node (lf 581639) (lf 125351439925259) (lf 581639) (lf 581639)) (node (lf 91882494649641645491191824) (lf 9150503889449974857772) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 101553901283135817486237712) (lf 792716001010696212) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3449251)) (node (node (lf 5435957257) (lf 116555749425176) (lf 5435957257) (lf 5435957257)) (node (lf 104466155454634) (lf 954865381355978810) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101304989) (lf 8560172038198548529174) (lf 15101304989) (lf 15101304989)) (lf 3473723)) (node (node (lf 2214846487) (lf 954848890023739420) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 116555346788436) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805189808295) (lf 882809992917844030) (lf 135805189808295) (lf 135805189808295)) (lf 3285391)) (node (node (lf 819750800901554310) (lf 13422641224) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638012101) (lf 7674755336560062316552) (lf 15638012101) (lf 15638012101)) (lf 13577312604388730732592) (lf 868363))) (node (node (node (lf 221195) (lf 1116978477548142616) (lf 221195) (lf 221195)) (node (lf 12550856883) (lf 7379535399074901999670) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 107756703186964) (lf 14295916691) (lf 14295916691)) (lf 3211535)) (node (node (lf 12013756563) (lf 105563585773596) (lf 12013756563) (lf 12013756563)) (node (lf 4362592287) (lf 102262098444346) (lf 4362592287) (lf 4362592287)) (node (lf 53332689952801) (lf 7674755346455666966554) (lf 53332689952801) (lf 53332689952801)) (lf 3227973)) (node (node (lf 35736342749209) (lf 112161729380396) (lf 35736342749209) (lf 35736342749209)) (node (lf 125907571875973) (lf 136347495776342) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500738633) (lf 8560181070686570725444) (lf 66527500738633) (lf 66527500738633)) (lf 3187075)) (node (node (lf 837764100167843978) (lf 14227996756) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1679437) (lf 936825693675880460) (lf 1679437) (lf 1679437)) (lf 135255098540210) (lf 94567328825388)))) (node (node (node (node (lf 1597573) (lf 102261695397899) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 917610) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 792710503452639244) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 206716307161204)) (node (node (lf 7527046280383705464964) (lf 94565113888792) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802102669479) (lf 954863183674900534) (lf 135802102669479) (lf 135802102669479)) (node (lf 15034122440) (lf 936856480001851412) (lf 15034122440) (lf 15034122440)) (lf 3244321)) (node (node (lf 13745439023113) (lf 9150359765465805717532) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187619047702560) (lf 8486529204579442917448) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1035953273856082082) (lf 1044946171204288544) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342673)) (node (node (lf 12013838499) (lf 136351656640566) (lf 12013838499) (lf 12013838499)) (node (lf 927851487757353094) (lf 6493929528659879837704) (lf 927851487757353094) (lf 927851487757353094)) (lf 7315742797) (lf 102258473893899))) (node (node (node (lf 4630683653) (lf 116555346771979) (lf 4630683653) (lf 4630683653)) (node (lf 516143) (lf 7822284272944942678060) (lf 516143) (lf 516143)) (node (lf 14027448519) (lf 7010555458514021908492) (lf 14027448519) (lf 14027448519)) (lf 974911)) (node (node (lf 1433735) (lf 918844280247222296) (lf 1433735) (lf 1433735)) (node (lf 1531963) (lf 7379562422871689527354) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 7010555464011580047382) (lf 6510321749) (lf 6510321749)) (lf 3457325)) (node (node (lf 18143888236557) (lf 864776897878818844) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 8412724216084984234060) (lf 13624713411) (lf 13624713411)) (node (lf 1062977070777794724) (lf 8560081977201117233194) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3424613)) (node (node (lf 125905692565637) (lf 123158187999296) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532530700077023300) (lf 1044936277747367944) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 925775) (lf 12482723851))) (node (node (node (lf 1630343) (lf 9329049706) (lf 1630343) (lf 1630343)) (node (lf 105564995961004) (lf 954857686519414828) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085556937) (lf 1044917583901540372) (lf 123709085556937) (lf 123709085556937)) (lf 3383707)) (node (node (lf 9731940489) (lf 1026943867054456856) (lf 9731940489) (lf 9731940489)) (node (lf 4362575931) (lf 9150539925943575281722) (lf 4362575931) (lf 4362575931)) (node (lf 1826911) (lf 8560226081394077073430) (lf 1826911) (lf 1826911)) (lf 3277119)) (node (node (lf 4228112411) (lf 1116978477548617756) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 1008922872280514644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076843046387410583718) (lf 1044939579503476798) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457393)) (node (node (lf 8486322024707295297670) (lf 13690912844) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399305) (lf 675616911396077580) (lf 14027399305) (lf 14027399305)) (lf 974931) (lf 917515))) (node (node (node (lf 1269899) (lf 12885426200) (lf 1269899) (lf 1269899)) (node (lf 12550824083) (lf 8486340043499488362550) (lf 12550824083) (lf 12550824083)) (node (lf 51132995625029) (lf 855774093314916372) (lf 51132995625029) (lf 51132995625029)) (lf 3326223)) (node (node (lf 46731190542357) (lf 10469687324) (lf 46731190542357) (lf 46731190542357)) (node (lf 96111964126363120197550110) (lf 8412616123096857378880) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401323032608) (lf 882802288551657504) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3227975)) (node (node (lf 53330676293661) (lf 125355869110316) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 1035953266137808996) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835916005) (lf 8560289158177139441734) (lf 136904835916005) (lf 136904835916005)) (lf 3416479)) (node (node (lf 33538393350187) (lf 15435874390) (lf 33538393350187) (lf 33538393350187)) (node (lf 42336231399437) (lf 6124994649384040972300) (lf 42336231399437) (lf 42336231399437)) (lf 2023543) (lf 94565516541959))))) (node (node (node (node (node (lf 548869) (lf 864791188308672523) (lf 548869) (lf 548869)) (node (lf 33538124849165) (lf 126458870415456) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114897932) (lf 7453160222693544607756) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 974935)) (node (node (lf 81000833945388945089052676) (lf 15033171992) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1507492) (lf 864791189785149494) (lf 1507492) (lf 1507492)) (node (lf 14832804037) (lf 891809487940616212) (lf 14832804037) (lf 14832804037)) (lf 3293463)) (node (node (lf 47832447000599) (lf 10469900316) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911309471) (lf 9150539929242110165056) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214564942032) (lf 1044931877552914464) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195211)) (node (node (lf 87046200935750735069642768) (lf 102266795671606) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412670172895966150788) (lf 1117019159479058534) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1117020816129425608) (lf 3359103))) (node (node (node (lf 1597579) (lf 105558888153099) (lf 1597579) (lf 1597579)) (node (lf 1062946280693858444) (lf 819749697698054188) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465227) (lf 1044912086343483404) (lf 5436465227) (lf 5436465227)) (lf 17249018041)) (node (node (lf 253963) (lf 100062672109592) (lf 253963) (lf 253963)) (node (lf 135802505322647) (lf 100063075024950) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967087259) (lf 1044949469739221012) (lf 14967087259) (lf 14967087259)) (lf 3211559)) (node (node (lf 10404224882845061103626) (lf 7084387479601361141788) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 141300197695665) (lf 9150620998433449492552) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076771388835266596) (lf 855785095276511268) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359063)) (node (node (lf 12013887651) (lf 12482953274) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 693629111553441800) (lf 1646665) (lf 1646665)) (lf 7315693645) (lf 918820090991050763))) (node (node (node (lf 11074117765) (lf 7114244107) (lf 11074117765) (lf 11074117765)) (node (lf 12819226795) (lf 864785693569187884) (lf 12819226795) (lf 12819226795)) (node (lf 999913480378728646) (lf 7453340366678639755276) (lf 999913480378728646) (lf 999913480378728646)) (lf 17248821441)) (node (node (lf 7600842271574581133446) (lf 1008918473160097816) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11584834534455804051482) (lf 864793390150582330) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241755165) (lf 1044936278686892054) (lf 6241755165) (lf 6241755165)) (lf 3326257)) (node (node (lf 10537353356) (lf 7822338307344378200092) (lf 10537353356) (lf 10537353356)) (node (lf 15235342531) (lf 1026932872743518284) (lf 15235342531) (lf 15235342531)) (node (lf 6912794663) (lf 855785096081817648) (lf 6912794663) (lf 6912794663)) (lf 3342697)) (node (node (lf 10846928735012479320070) (lf 136352327729216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027399367) (lf 7305793433487435923464) (lf 14027399367) (lf 14027399367)) (lf 13503521123394619293742) (lf 14227767303))) (node (node (node (lf 79174032212100) (lf 864776894657298456) (lf 79174032212100) (lf 79174032212100)) (node (lf 3959873587) (lf 1026915280154820652) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322158224) (lf 882790193923571732) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3293449)) (node (node (lf 14027202705) (lf 125351842578456) (lf 14027202705) (lf 14027202705)) (node (lf 4094009373) (lf 1116994970223034426) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 891797393312579610) (lf 6376054863) (lf 6376054863)) (lf 3440961)) (node (node (lf 10671579287) (lf 1026906484061798428) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 123152416637014) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755045) (lf 7305793463174249873470) (lf 66527500755045) (lf 66527500755045)) (lf 3375481)) (node (node (lf 90068884478223274941366282) (lf 13691125836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175202411205714526218) (lf 765688905285664780) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 13651122103079349665842) (lf 819749699509993516)))) (node (node (node (node (lf 286739) (lf 1008906381418037302) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 126459138850916) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871693) (lf 6272586616372495335436) (lf 130305886871693) (lf 130305886871693)) (lf 7986667575)) (node (node (lf 112711552868493) (lf 917528) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544503578646) (lf 8265060179407863906358) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12618104422856248672326) (lf 127555697704980) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3375389)) (node (node (lf 84023517546408279848181766) (lf 7527046286976412385308) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 864796144299262110) (lf 1026926275673751616) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181492323) (lf 114361557975072) (lf 7181492323) (lf 7181492323)) (lf 3375437)) (node (node (lf 2885984291) (lf 116560447045686) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 7231754255613330292744) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 59930565173291) (lf 3506559))) (node (node (node (lf 7158066364012550996100) (lf 105560632983563) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228259887) (lf 837764094462738476) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 6494019602851450667020) (lf 5302214727) (lf 5302214727)) (lf 892989)) (node (node (lf 1187975) (lf 1026922976333217816) (lf 1187975) (lf 1187975)) (node (lf 9076626847213796245654) (lf 1008906379606097974) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14161633435) (lf 101165136347158) (lf 14161633435) (lf 14161633435)) (lf 3326247)) (node (node (lf 10537361555) (lf 9150422815860589019164) (lf 10537361555) (lf 10537361555)) (node (lf 140750441873584) (lf 954875278302806092) (lf 140750441873584) (lf 140750441873584)) (node (lf 130307766132901) (lf 855785095410728998) (lf 130307766132901) (lf 130307766132901)) (lf 3318163)) (node (node (lf 1315075282931302404) (lf 12483117114) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57729796874311) (lf 936823494652723208) (lf 57729796874311) (lf 57729796874311)) (lf 15906676909) (lf 85769423388683))) (node (node (node (lf 73735) (lf 123154631311456) (lf 73735) (lf 73735)) (node (lf 62126769446929) (lf 8412634126500250615852) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192781) (lf 8191246158425383026700) (lf 62128917192781) (lf 62128917192781)) (lf 3252619)) (node (node (lf 5435957261) (lf 1117004865827602456) (lf 5435957261) (lf 5435957261)) (node (lf 105015911276715) (lf 918836585679126586) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810589) (lf 8560145016600784257046) (lf 1810589) (lf 1810589)) (lf 3522871)) (node (node (lf 14765236364) (lf 918820093407363100) (lf 14765236364) (lf 14765236364)) (node (lf 55531042021443) (lf 112157703094348) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805324288167) (lf 7305766433879904206896) (lf 135805324288167) (lf 135805324288167)) (lf 3457387)) (node (node (lf 127005338427555) (lf 123158724870216) (lf 127005338427555) (lf 127005338427555)) (node (lf 13490512009) (lf 7674737322161552801800) (lf 13490512009) (lf 13490512009)) (lf 62129722695761) (lf 15301959780))) (node (node (node (lf 109960827576452) (lf 1026906483658555416) (lf 109960827576452) (lf 109960827576452)) (node (lf 1532083) (lf 1035922479812231212) (lf 1532083) (lf 1532083)) (node (lf 5839151123) (lf 96760244731924) (lf 5839151123) (lf 5839151123)) (lf 3244301)) (node (node (lf 10403111059) (lf 94568469331996) (lf 10403111059) (lf 10403111059)) (node (lf 4362592315) (lf 1026922976736215098) (lf 4362592315) (lf 4362592315)) (node (lf 123160269275294) (lf 7674638252865355120666) (lf 123160269275294) (lf 123160269275294)) (lf 3547567)) (node (node (lf 14966579351) (lf 102266124582956) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342661) (lf 126450951569494) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500755017) (lf 8560181067388035842110) (lf 66527500755017) (lf 66527500755017)) (lf 3473785)) (node (node (lf 6862972516324592599178) (lf 125358553464916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893214411) (lf 882782497342128140) (lf 13893214411) (lf 13893214411)) (lf 1859795) (lf 954857684640038923)))) (node (node (node (node (lf 1138821) (lf 864793387331960843) (lf 1138821) (lf 1138821)) (node (lf 130303739125901) (lf 15435907174) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 7305604284502109274124) (lf 130305886822541) (lf 130305886822541)) (lf 2039929)) (node (node (lf 112711552966797) (lf 954857684640038936) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015777091735) (lf 9150503894947532996662) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950549) (lf 936853181466918932) (lf 16711950549) (lf 16711950549)) (lf 3490077)) (node (node (lf 100066162565254) (lf 8486276978811053899804) (lf 100066162565254) (lf 100066162565254)) (node (lf 35738356260913) (lf 7822338331533634011208) (lf 35738356260913) (lf 35738356260913)) (node (lf 15369789603) (lf 1044939574134423584) (lf 15369789603) (lf 15369789603)) (lf 3178833)) (node (node (lf 87650737709102135901454371) (lf 126456051843126) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 127007083520195) (lf 101164196724744) (lf 127007083520195) (lf 127007083520195)) (lf 1941613) (lf 196619))) (node (node (node (lf 1409392645) (lf 112159515033676) (lf 1409392645) (lf 1409392645)) (node (lf 385067) (lf 837764096207568940) (lf 385067) (lf 385067)) (node (lf 647239) (lf 8191120057635816423436) (lf 647239) (lf 647239)) (lf 2105565)) (node (node (lf 1302667) (lf 900825483422728216) (lf 1302667) (lf 1302667)) (node (lf 136902151184567) (lf 9150611981338590085174) (lf 136902151184567) (lf 136902151184567)) (node (lf 120960373571738) (lf 7010501420816051503126) (lf 120960373571738) (lf 120960373571738)) (lf 3260715)) (node (node (lf 6862900449933387776138) (lf 8412580074508629049372) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 112157300277324) (lf 5033746499) (lf 5033746499)) (node (lf 1062977070778040484) (lf 7674737338654227218470) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3514795)) (node (node (lf 15369281699) (lf 112163071557696) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 855785093397463048) (lf 44535120437257) (lf 44535120437257)) (lf 925803) (lf 12214255627))) (node (node (node (lf 1122439) (lf 125351842578439) (lf 1122439) (lf 1122439)) (node (lf 11216124835161333678096) (lf 954857684774584364) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901350691461298487312) (lf 101165136265236) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3482023)) (node (node (lf 3288604689) (lf 1117009263874179096) (lf 3288604689) (lf 3288604689)) (node (lf 104466155454618) (lf 8412670162993851039802) (lf 104466155454618) (lf 104466155454618)) (node (lf 14832804045) (lf 8560181045397803286550) (lf 14832804045) (lf 14832804045)) (lf 3506491)) (node (node (lf 4228128799) (lf 954848890426392604) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 116555749441620) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108013067185963206) (lf 891817192172601406) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3309935)) (node (node (lf 1035923583015338118) (lf 13422690376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490495625) (lf 8191291192222633558024) (lf 13490495625) (lf 13490495625)) (lf 974965) (lf 1138794))) (node (node (node (lf 352267) (lf 11543085080) (lf 352267) (lf 352267)) (node (lf 12282388643) (lf 7822257256844736544822) (lf 12282388643) (lf 12282388643)) (node (lf 1728707) (lf 108856349032468) (lf 1728707) (lf 1728707)) (lf 3244303)) (node (node (lf 14161240211) (lf 109961632350236) (lf 14161240211) (lf 14161240211)) (node (lf 4228341815) (lf 1116994970223198266) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457348688) (lf 8560226083593100328986) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3342661)) (node (node (lf 53330676293663) (lf 116559775957036) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377247941) (lf 1026943867859796064) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642313) (lf 8560226106682844512324) (lf 66528037642313) (lf 66528037642313)) (lf 3219847)) (node (node (lf 837765199679471754) (lf 136353669906516) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388921925) (lf 999876089398591500) (lf 44535388921925) (lf 44535388921925)) (lf 991349) (lf 1008900880973791243)))) (node (node (node (node (lf 1138823) (lf 102263910383674) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 16643981418) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 855760899175350284) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 141303956299961)) (node (node (lf 7527046286980775231620) (lf 94565516541976) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802102669463) (lf 954863184077553718) (lf 135802102669463) (lf 135802102669463)) (node (lf 16644833492) (lf 936857579513495572) (lf 16644833492) (lf 16644833492)) (lf 3277089)) (node (node (lf 18143619768329) (lf 6863008536317934354460) (lf 18143619768329) (lf 18143619768329)) (node (lf 1441187619047604256) (lf 1026930673720262728) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1876069) (lf 999913472794427424) (lf 1876069) (lf 1876069)) (lf 3375445)) (node (node (lf 15235063971) (lf 105565599039546) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 828744803935240200) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315742765) (lf 9329000472))) (node (node (node (lf 4630814725) (lf 116557561544788) (lf 4630814725) (lf 4630814725)) (node (lf 11879702699) (lf 864785692227010604) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 7674638245168773726220) (lf 14966989007) (lf 14966989007)) (lf 778303)) (node (node (lf 1695879) (lf 1008916274136809496) (lf 1695879) (lf 1695879)) (node (lf 34638710399019) (lf 7822284280641524072506) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321741) (lf 7674638250666331865110) (lf 6510321741) (lf 6510321741)) (lf 3178801)) (node (node (lf 15944730714125) (lf 7527172387765978988572) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 1008918473831350348) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 855785095679164458) (lf 1892455) (lf 1892455)) (lf 3457381)) (node (node (lf 15369281669) (lf 125357211287616) (lf 15369281669) (lf 15369281669)) (node (lf 114912455614661) (lf 7231979435594699227144) (lf 114912455614661) (lf 114912455614661)) (lf 925743) (lf 12483387450))) (node (node (node (lf 9739988966106397196292) (lf 136348770959466) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318457409680) (lf 94565516886060) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912724066449) (lf 84664543035412) (lf 114912724066449) (lf 114912724066449)) (lf 3178761)) (node (node (lf 11879456909) (lf 1035951066443415576) (lf 11879456909) (lf 11879456909)) (node (lf 4094124077) (lf 1008908577555529786) (lf 4094124077) (lf 4094124077)) (node (lf 53332690001999) (lf 747682203089240090) (lf 53332690001999) (lf 53332690001999)) (lf 3309887)) (node (node (lf 6375596059) (lf 8412724189696705167388) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342723) (lf 9150611997831264501844) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108013067185733798) (lf 936856486981271620) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3482023)) (node (node (lf 1400875) (lf 123158993305676) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 693631310173995020) (lf 128107132035209) (lf 128107132035209)) (lf 974899) (lf 1138800))) (node (node (node (lf 1400971) (lf 13422362648) (lf 1400971) (lf 1400971)) (node (lf 12416606373) (lf 837769593765707830) (lf 12416606373) (lf 12416606373)) (node (lf 12544308438262509879364) (lf 855775192826560532) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3227925)) (node (node (lf 10182728842672787832836) (lf 123155772080156) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115691405495) (lf 900825486107148352) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321425) (lf 891809487940616224) (lf 15101321425) (lf 15101321425)) (lf 3260743)) (node (node (lf 35736342700049) (lf 126455380754476) (lf 35736342700049) (lf 35736342700049)) (node (lf 8412670172896167502018) (lf 9150621013826612281444) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108608659657) (lf 8560289163674697580624) (lf 128108608659657) (lf 128108608659657)) (lf 3441021)) (node (node (lf 26941055131661) (lf 868438) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 6272568601973985820684) (lf 44535388872717) (lf 44535388872717)) (lf 991351) (lf 94565516541963))))))
set_option maxRecDepth 524288 in
private def p24794 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36de1a18db69b5b010c6d6469d81ca38ba0c2c69d03091ac635881e6822b016408a46bd8ebe1af26cac6471b291b7e0ae8053051639d21d2c05d07491b6e39786de8d5308e4029815d1d06380435487650db51c36370870c8d131dd43444ec581d6046c0854ec3879e155a760c199038119ce02b804300d102ae05585cd0ce61dd435f82568cf319e405540678082015c0334dcf8086373a75fc0e7087a031a747c0e7123f10fc06346a58d4a0222341c91f05e6249a037c04500dd19de02780ab009e19dc3b286831d1e042a75ec6f90cbd3aee02780790ca63a5a75cc68b0df53ade02d83c90aa20e8a75ac3f508c53ace2e684549cd339a40c44eb1866e0fb2710ce2101553abe1198e009d5b1bec383c7770e0d3aae03f823f018d3aa627084589d4f013c05586730eea197c03180051c0d388e0558e2302193a9650c85c114393a8e02d8241018d3a86062825e9d3f0a2c3564e9d816a098274dc51f03813a5e213804f066e3a5a74cc04f1d2f0ec41c84e939d2602aa74ac71708a93a4e33b866300c519f633e80aa9d23013c08f810c87db164c1f64e8f85120752746c4f51b513a2e1d9864f809e193a735c11f1cd53a2633980aa9c0f381c0e447638efa1d8c2f34e8785de261a742c2f314f13a060278e809d070b0417e4065809e0192740c03300bd39fe08f80d1045a1ab273ec04f006a0ee40304e318632095a707c4f508b11ab60278e310e5e1ab40e3800f000a383a718c04f0cce1a1c7184e219c42072a36ec7550db939ee17b88169cb3090c72c4e13802a02ac709864c8d731cbc35c4e7980b205bc08946f58eca1bd2381c6e10e051a9635280aa8ceb19d40554da9815611646d486729cef39941904e198332386273ac0ed0215079616081e48caf016c32b4e7384860c3a738c07703c9371e2fb8dc69cdf0b74177831a9cdb1e2c369c77d0da539ae02780d102aa06140858e699c561a72733c24104c139963b586e68ca3194438e4e63835a0a12730c24103a9186e30d8e5f8c661da43be877a8cb3196439246578482195a72ec46909f1371e2ff861a8ed71db43b5467b8cf602aa390c72b0e6e1e3a371c77d0e411ac63588dc704a11b4618d86e30da1396e30384e10c8139660b483129caf159c6ce4e5584ce0bdc1634e538b6e260a728c7750d6137360218dcc9c9f0c5412b4e4d8322151c0e64e4b8eca1aa2724c69d0cc71d94331411780b2045a033c0dd00cd391e08f81849c8b01440558e2302211b063c486d08d671acc36082528cdb1ddc3364dfd9bfa094a6cfc5e70c66367c3b047878f0e1902721c5f71bee1e1e3198d9f0f0d38de03b8053032238dc0f386a71c831ddc3594e219c421aa270ec0531c6d1a9633987750cd5194e38186518156194c33e464b8d4a1ab432586510cbe1c0470e46fd8cee02aa327c0ab0ce619dc325864f0cbe1bf470ece1d00c538fe1998e3d81560e4433b8e3b8eca1bf271cc6ad0e5e1c0271bc191039138d619b848d072938ce50e81e3136138c602f8003021538be0218db084ab095405546c18eee1b02716c0810876031a70fce1f015538ae3b286829c53270c2db89c49c4f2234712c5b7111d388e3418e218eca19da70fc6791b86042a12ac67b04aa1b1632886c49c3b001c1c846818eea1a0270dc0510066034408f8dfb80be02ac6fd865e9c33092402d829503a91a363aa868c9c17382c3524e1782b6042a70ac7750d491a2e3bb868a8df31dd437c4e138eee19d2708c69b030d1a1634287550d55383e085805f1c1b1a04705c7750cbd381603f8e049c131944356474b8efa1d2a703c6ad0156194433d4e05848e07ca701c3d700d538060c881c69bff09446fec0ab0d7e37ee3ba86728ebb016c124865783320752035c05700d50c3632b875c86170c34060830a8d9f030c187465b8cb61b3a0d2c1a3034a17d20e1c1c30519196632c87709bf313040bd84f88cbb1d9c32e87871bef17fc3204de59bca1b426fac26d05051b8e32e86e29be7066c02381c09be318243204def8dc61b263c486c89bdb05c41884deb818a0c4230ec5f70c3937a6266863a9bcf041c14746938d261c8e3b687229bcb1e243b346558caa1b341474de38e3e1c9e3c487269bc30b5c16c827b03e1023626d808d0295377e3078ddd820e12426edc24703dd093e127817f0641376612281f08e6713dc234c76b0eda1cca230c461016a11a26ebc60905e60a326eac5fb08da11fa6e9c01900560e026e8c2d705b601fc0cd824703e1373e02b80e300cd373602b83e100d5372e321858a9b93094c3528dc78eea1afa1cec05d0739371637f8dc38eaa1a126e0c39f1b7f15242a685f49b7b09bc1404dbb817602fc0174db98c661cf43b6877e833b06740cf85f49b6f0174220839c9b6b015c0334db389a6108a6d8c05707be01a26d7c5b10c7536b602b80e300d10f6602b83d900d136ae22986f91b531dd438b4da7887a01741df833b073d369621e83cb0739368e0df81b7005d368626d863a9b3f1e243bc4d9d8bee186c2928d9b8ed21cee3be873a9b3318cc35e875f0f01365e2d88d9589a618ea6c9c7671b231e243c34d8f8bee180c30e4d8d8bde17ac2ab4d8b8bee3626302861c9b0f11cc23a802e9b0b167c50e4d838b4a09342ea4d8184ce0bac16e82c4877b112c1de46198bee18621dec38d0779) (q (ReplayFast.packedGroup 6 0x3e862d08f72963f15ac2b78567163d3e7e6cd86189f3b0b8c18e45278a1a149a7cdc04b1da53e661fc83f717dd3c36786838e9f2f164c3594c058a8e30127cac7350ef53e4e03f8247018d3e4612481d49f1f03ac0768bde9c4701447114f8d809600ba7c5c5191f1318542fa4f878456063c0fd81e69f0b10dc2a083909f07031405a81d7003601a27c0c5cd04ad3dfe0b380ef02313df622283a2871311041c44f7b82d20b4c123830884c70b4c6ed421d843a037e06f809c84bb098c059825c9ef30bfc13a82d49b270bdc6c58d930c813dde26d8097029d3dd612183129ee7142c2924f7188da12027b7c46d1edd1e3e2708e5b09f21cd43c74f6f9cb61204391878c9edb191431d4f6b89a23c827b4c24706213d5616e8f549ecf0384232438986860e7a1bfc37f003a0e227b2c0e101393d8e2f8853a9ec31c943bd4f5f8c8618ea795c59b1e553d760988eae9eb71b8c39d85230bc211fa7acc4c306ae10127abc47109113d5617782c89ea706ec1424f5184de0a127a7c6a10e9e16527a6c4dd1bed3d2e1bb853a9e9313742594f478c8e0caa7a2c4cf026212ca28bc517005d3d0e3b8861c9e831c8c2404f3f8bfe187279ec247061d3cee3b4861c9e73060c27e4f37889e3cd62d184029e67145c28a802e9e4f13047934f319cca0c72104c24d04113cbe13782d49e5b066c0f84f2980f201cc7944f2b80f201dc791474d8ed61d32794c44f08053c9e03a807305ca05f40a14f258ed61872791c50d0b293c86323863a9e3f099c17b82cc9e3b014c3808e3b1c121bf400581c89ddb01e42198736811b136c0468eed018d3c6e26684b69e330cec1e0839c9e2f0cdc1d98dc587223af4031476d80a212343ba8dc5022119ae01b805101963c5c3b686810cd53c5e0a0808485fb08bc18c82fc9e2b00d406983b900c53c4e11783190cf61b6c17e4f1189aa053a787c035075a0e44786cebd00c13c2e0b380ef026d3c262d884209e0f17242a085c69e0b090c12f43d981c601141ec4f0382c20a2c0854f018a620f541c14eff838209c41414089819e00ec1ff80889dfb04dc07b84b08d6707ec0c786b29df70f740364ef982da044a77bc17109dd3bd6073825e9de700cc0314ef189fe3bbe21f84ee8a3b14742fa4eed80f605321a3c347068a17d2705ce0b03913bae12183231dc53ba61a08380864f0c9c31d4ee7831a3a0470581c69dcb09b41404ee381ce0982770c2bd06250f0e1e1839e9dbf0bdc0f44e998466064403b80530dfa19ec72586b91d313b7626b863a9db709d416d4ed984860982181c303018d3b5e12181711d1d3b56199838e9da70d041c24e49845a150c2e585c6830f39240c34ed1867611141ce4ecf87fe021a6d8c0e51b613b3631482ba9d9710f41ce4ec984fe17d2763c21f0c753b1636087609d7f00b41c14ebb833a07026e4c22d0a86172c6e481c89d6f12340884e118e6e384274ac7371d293ac619d83a49d5f09bc16d4e99838e07a41448e91857a0c22744c16d022d3a0e29f83a49cff198c0314e75808636d2726c5451c730ccc1c846b384561acc0f34e37879619ca71ac5a10ea138c635c81e68d6301dc0fd818f0d61388631986ed06390d061a0833f0be9385e02f8e0d1c2d386e08f8e169c1f18a42c44e079c720e4233bc05b0ced1ac611586b08d4b01cc3524dc180a6381a3c4c0531c411e1602e8dc08f0710bc75d464b80aa192a3c0c1551c35079603b81e48eff10ac707477d845e38c21f6c07907d91de603c8eb08eef01547264775886238d23b6c1551d891d9602e8ebe8ebf0554748475982aa39fa3abc4291d311d561198e3680c7013c031405f809e017a030c04f00c1149e2fc8526838f014c0e3408980e602220f3c07703cd049603a8124824f01d4093439180aa0e42042c07301090fa603c83e8871f01541c7439580aa0e521c9c0550725073602981cc8393014c0e441cb80a6072a088c05102210436028810c821f0144087410b80a2042a1f3c07907cd0fae03c83ea810f01cc04344838bf6120a240c5fb090107a603b81e888ff17ec23f45298bf214a2291c5f90a4514962fc85248e531db439446cd8eda1b3239ec76d0e791d463be87788e231df438846bb8efa1aea348c77d0d211d0e3b287428cff1d9433f47378eea3a22377c7750ea11bb637786ec8db31bbc36c46998dde1a6239ac7370e691cae39b872a8e4b1cdc39247158e6e1c52382c7370e091a5e39b86968e9f1d7c3a747138ebe1c4a39fc75f0e7d179e3c485e6832f1e240cb47498f121d22370c6e10eb11d1e37087468e3b1b8438e46f78dc21bda397c72f0ead1d1639787448e5b1d54396469f8eaa1a7a00ac77700291bce3bb86f28d471ddc35146338f0a18ca3bdc7830c651de63bd86328ec31de431946a18f0218ca326c77f0c65179e3b085e6832f1a840cb40158c9a0052730c0531d5d385e07680511c2d38be21e8eb69c03016c7304dd980fe37626edc07f1bb5369602e8da4813f01ec04f409d80f602720eac05b03a90fce04083f283bb016c0ee41d980b607620ebc05b03ad076e02d81da83ef01fc0fb41ef80fe07ba0f8c07f03e107ce03f81f283eb01fc0fa439f80ba0e7a08cc059023101b602b806c813701ec04d409980f60262089c059022501a602b8068826f01f409b43a180ba0e821d1c05d0745) (ReplayFast.packedGroup 6 0x1414281863a9aeb058c086c48d0219021610180849ae7093417183208e571cac1db83b91af51cae6b983bb1ae9123e301848f0e563d0a043c1410196021a7e9c5ef09111d661d78fd28ca30a2c3ac4187823e061c02f44578ca2115a7edc1e31b013f66069822d0e6e388c32f800300bd3f5e0c88dc09c3b08cc70e4fd58cba371a5eace4b03912e4e5ea83fd172506560988d40832706540c985e69fa70eac5e54fd18a1a166c2924e9f8a2614da673c7070d4d331628585228abf08e474f455b8abe17a42ad4c23998a047c6854c17982e339c09f8c22982f050409d8c169f9f16c404b84229f9b3ab41f34fc985de37da7d7c15b1f5d3f16265863a8e631b8c39884bd09f13c3e00980051b892f6e1d883af17b531c62d7863a98af0ccc7874b9f82362e7a5d1cba3023e048462b4ba398e204746574111839a1a140884b999746046c5cc4fc18dda1e427cec4cf0262052262dc11f0242316a7b7cbaf1a360ecc69040bd817a02bc1304f63899e18ea7b0c5af03763d8c1404ec58a26157273fc3e100d9397e6da801b03a90e3e33286ff07620e3c003806085fb055c17e4e0b845a3702701c64b0391379e6f7831c9a8309d416b4d3f82ce044a671c4cf029d33860c68cd384760722655ce7f0e3521860208860990301147014c6387ce0d6c628c6f50e1130c62a88fb0981b0914108825e981306940ea4c0380a2058c33d4b8b84660732430c0dd00d1217e0c188539e62371a391c7230dcd212602d81d7004a031a421c50d0a45210626a8506907f18d4196483786aa3d6a408c4bd1edd203e2898810900709cc14247f586c60dd401747f185e63e723dfc7df0b6e1f5a3dcc6110f571914315446b88d61efa3d1ce0b00c51e6e2fb84c105851636393849088d73d843dc88031026163423587f50f4601ec03e84970fe21e6c07e810718a111ae00f8813017202dc03f846b0f56078c18982f71a7d11ae00f82f7101e078c040807d1092303426484b5096e20fc26e846b18c21e7a407c0b9016e01fc1898d3e9017131407e8f708b1b163443085b710bd200e606858d1016200c42987b9101e210a408c57f0a69203e42f84bd0bf630c2406c5370be20a02405c645106d1f8e040807d099e12d23d2c7a518120fdc60147a587f20ff466947a18be60a0a2c7cf9509f11636040807d0bee163416f87a118be1f8c7e087a5101e303440584c5099212d425b880d09ba11ac2f585ef0c06163c3a8872b0ed2123c30c838b0a82158c2ab88108fc730342c6801f18be1f8c6558b8b0b6e2102618c26718c52e2e0f1859f04ce0b7c03d807f098a2e2c618813f190132ae41f858d18be1f8c16f84c50c0a17dc67182c299530b7c629c5f718a5318e17b81a88ff71c9423f47ed89860b0a3d0c7a118be1f8a3f3c4db083d1f8e3d885b70f551e863d0858c8f9f1d443dac7691b8d1e8626082df0bee1e843a887691b161ee23d0c59f0fad163e16f85f70ee21dec6c58fc08b1b007c3f38c0d0fe2317c3d184c505c2099c30285f7010201fc30e87690ea21e843f687b50ec61fec2c6858f1a811ed6040807d08d63c6a3c9c07b00fa053200fcf6105721f8c00f87bf0f261ed23d0c59d0ff51e4e3dc87cf017200940ea832318be1e4c3d04c1f80f601fc2d78fc48f27202460f82c10f251f3e03d807f044608842cb85af0fbe06b43eb87cf0f7214342b886051b39317e03d807d028d306e31c8222803f007c3df4bfb80f601f426c814c902701ec03e808c828b18cc34c81448f2701ec03e8bfb183d0b0e792864c803f3d8415c87e3003e306c3c982c310121e82161c1e305820b0c4094ba7817602dc040807d09de12d2409c79f102631cc08388488f2702b400b807d0f26078c6da879f0f56213c0bd8ca918be04745d3479380fe01f4655807f00fa33844048c6302361e4a636c50d0a49306e32381f9106f02e405b80ad04be0c4c196480980fe3f24404813d027e31b2404cfc900f601fc5f3813b1835023626a814a803f02e405d80b7003e01f441b808d101120de16f85f70b5620dc6f1c64d1b131dac79f4c539cbe362241bc07b00fa314a404c2df0bee01ec03e88091b121dac41b864d18a712ec0a648378b3e20da606c08100fa132c6064c5198a22f7409e8c5299bf183c6f34c61898a183c08380fd0922378c2404c0d88e212da5fdcc0d05163144654814117f5303603d807d19be31840a08c0c971701fc03e82cb17163b127e5c6a10e7e148a7e4c07b00fe01f46078ce10282318a7e3c223017202b41304f17885e3c5a7e2c1bb04493f0e1478fc30c3106a616f81a89f7b17c41424ce399c621742d287fa99c716642cf8800983f01ec03e8c13983e304a639c6051f89307e7de8c73027e307a32ac6550f19304e6098ce29f8b0a3c30e8fc38cb61dca7e0c59f10253efe32c84809ec3008c05b81189833050409d8c189e833d043264c659ec211fa30dc5f70c35304e632814118253ef609d813d17d93eee12281a103ad3ee673e8fb79c1a042a7dac2411f61272e4f789db06a6272a0d4c59f03c61d8436082c4834f069c0d485f49f6701dc115867a9f6306640eb43c386760f0a7d7c0ed1c453eb603c84310e6d3eae11c81650df93ea60c681ae9f4f05a416981369f4b10f42314fa3847e3e8a74dc1f91d353e8e106819b03dd2c962ba85711649))) (q (q (ReplayFast.packedGroup 6 0x4242867c2bb050143363038609155140ae15c832a881f40ac207505b8bee416a85dc26f2175400e28c9002a19741f401750c982620b5a863c365091143162b8903ca187012c1c190c1805a070285fc607020e40cc390c721092119762ff865c9b13396c6c4878c8b1b16343b3502b88e240aa85ec1311ba131b62cd8c6ca17704c46e88284881f103c24f4fe584563f926cdc0db0b9a08c46fe45278bf2149a636c6191b3631b285cc73b1cc631b285bc2bb050542d615d8dbca1670bcc18d50a98cf21cb4274506d8b3615cc83650918b6618ea207c40f0e8309bc85447058e0a1d02844c27d20f1378658685b7161d29a62278f9494cf299c2cc859f0b3629a2207c40f205617cc6f0502b899e04c47a284b72122423a6f0c13105b637448158dbd21220ad47b4440f8262103c13a8dd1056a36f2207c40f026209bc6e886271b79103e267863b099e04c413790891ed2378425a840f029542c60838cc0a0af116c82b45278a4e1932527c34107051cf639e8a4ea15f13747ea502b899e12d4815814aa15b03cc08a50ab81861192854c2b90505429e2db89f4a14b0ad46fa50a3837e0a12850c35118c9427e6ec829505a93da616d8f6905ad42761ba8538a13725ec12689bca13302d4277509788860fca84ac19b2105424e28985388703006c01683809f13144c7c45091816e3782847c44309dd42362bb888ea11709ec16a508980fa009483c42c38bee0b0a16cc2d705b201fc13d508780fa01fc16c427b84f609f401750858c0a180c5435083847e07c2529c33d07e52946528859d0b3e1664529508183a215626f0c0c102e23782828c5ad20a141fe2708df894a329445a785ab14e12e0626084bf129929462d185a514a1299e5c085a50b42299a5c0cb810b5229c283ec6150a3617d22b0c5ef0bd6158283dc379084541e616d82d720ef091c0f8456183a215826f1ce5d0c392d0e1a68488967b17dc6f14965967a254425f8964967b131c2608b4292972cf425f84c1129541d626388fe967b2cf4263895ea0e7132c238804b091141c613a86130be91cce3998dc69f3f166c7cf8842a0df16a43a8506d86aa210c3fdc7fb0e812c661ab8355163141ae1ab8f5a9cbf038c72f502d8e8a1c0272bcfe917c9145e28586011cad0dee29e853706f6145a6ccc615055d31962fd8c64968b011c04f4953899e40b239ec59b12a5149e39e8526965709d417f82d6949f293c2d485a714a1293e53385ab1689254e2cf859d149d25266cc820a928f25245958947097e254a595c4c1098e2caa4a4c4c3097a13144a44b33808e026a4acc959098e2cca834c17d1c41419e179831ca06311e409a84b28e6313843989030a0cb0d0c22083f29b7336e429250638876119a830c6110ac123760be817911b922e645c8936a0bf030c188505d85d63cc282dc603058541660b4830ea09f1684827505788be031a73bce770c393c8e2cd8f22a0ab11247e750538e4a1d02828c36d101d413e2b887cea09b15f4289904c9f97142c2b285a11f952d865b08b64a09b18442ab4b618b762d825b1c5b70b822d8a825cdb507c511a62348dc68cbb197430e504989c213e2823c3551ba941162c08558a0870db429d504186de108a798cf311b1540fe286903d8bfe367281dc23f04c140e63b48618917305ec45c4f4f8bf23d3a81ac3db206940de0d0824503ed40d61e3855a9e9f166c2868f4e830f03440c34d938c12364a780c04b1e01021606b8084871f03541c74f8181b63e027d5c0531f551db60b1876c9e0f10dc783478381aa1e0a293c59b0a4d404e3019012a01f11248074e5f8482397a3acc3b30eb13ea60af81269d9f00cc7d44b258ace2c92067c0cf1d9d3e960738fa498c311b46304f298b463ca20f2c23503c91dfe06c877e8efb035c3be4779885e1de23bbc2370eed1dd602a8774a04b132c812501f8346407a1f3c42707cd021e01b80869f9f136c7e74d3f81de34fa819c2f31be140c625e8f708bd3152c2f4502ba056027400d801d03e203141f9502f8a8e380a816c131096617cc16d502b816602d40f8802d07e540a62228f18a04f113c27b46598cb2363a812c1312009408e0cc81d4a04309040ed501f8526076280ec19903b1406e2d08522a033047c2af50179c1a018280ac26f05ad380e7878e02971706445c54d439ac6164c6a1452786ae149a5a3cb47202a168c2d08b44a02b2d1c5c085a7169d2d1e2cc859d0b362d1a809c46d0925235647388cd06ae2352590c5731641404630a83a09f4316847d085250a1a2d2a5bfc5730ada15dc5bf500f87621caa591c5bb0b6e2c8a806c6150a26155a805c9d90ad6274a593c9d1164315dc50a49c986ae0d544e44b1f8aca15cc2b88b26963b2c8458f8b1ca013063411c81c6a00f066c0e0500588e212ca801c51b005d400619d8eca87cf0cd41fb83e69bb306846ec4fff807e0ed4290835c9ffb020402c82a9054606942fa834b005d17a62f485ef034a3fee12081d69b5308bc06d85d31b513fe635186a69fef038c73f4ff580da01ac05a801d07393fce2d385229fe3169c6ce4cd38a8e334a042c14101093fbe2988fed84da0a127f5c4d709113fa60c68e0a9f2b3e5427e4fe789fe13ba7f2ce710d723eca7f1c2891ef53f8619183109fbf0c8427e8fdd8e6a1baa7a1c5ad1b41141620484628a07) (ReplayFast.packedGroup 6 0x1c6438383e8a32b0a243bb514787ee451a8c9c23b1d4d46467dd8fb50449463e099901491470b6c0b482d4914322844515189a31646228c6c4bd098223ea8c5d18b030605ec47a518b937a05e447f5189910e21f40be8862974f2e9c0634de581ea04da53ac2f314e924a617282dd12512f361d883a9179935e6071806c97af2f5c1d98d7894d3180c1814809897e29a2400c44f09f91ec603d807d028e1ec440088089b03362c6f28d80a30f18cc8c2c6ed21fd460e11a8e1ea303132431d4da18b6236828bfc5ed0be2155a76dcd09023e330a395c56307661caa187c0b9016e0c3a634c07f00fa3b6a60bcc1718d13f365f1852117dd13be27784c9096d0c3e42e830e9d730cdc21783ab07fa3f341c84eaf9c760e4242ec07f00fa3aba411c7751d723ea2400c80110ba078c411437b8b5a0dea7e9c5ad0a693ca626b83771fa63ca26f5c64909de184c6f5507b811e16c4112822703da039c83d802ea1170b640f6908a85b300bc09a82d88e530b9c26087508c0f181c08382f306361ca4373517d86ae210a8bdc1eb05a92cae0988b2a8de31be437840ab81b602aa8bcc615056145de7ad9038a2eb07b416d4ebf80363afa8b9c2e3063545c62d781bb1d3d444e2d785368e4305ac8894387870e12541c146418c0e1c843204c5188da181c72d84e10e41037619a83e918a20d72020c04101b93d960238f64a2df0bdc13382c4835f1a9c35181ae8a7b16b429e516d89b21222155c5eb055545ae116854522a12a2656282f7151140be21b902ea2d3055c06c867c99cb10f41d146d19b020bac3684c7786a63fca394c6cd0e520a3c2f28492984317ec2628750982b305409f813b1841305660a814119c931a66348bf098eb00740344c6798ce04f463a4c6998ee04f46344a15a2d228545108565143545a68b48a130ad6283a8b4c5670ae228628b3c03300c14596013838283df069c0f74ca1994e0ec4650418782aa061a529c40914a5458e323832ca2c30efc8004c558162030c2314a538876294a607c01922c12e7613382c6972b05bc08b4b3b98aa2e745ca4a9780ee01d460740ab846202aa358cbe917c61ac45f348cf919e2cec0838a96a2c300ac1c14e6982aa39a40854fff8456095a37bc3ff010e3ffc37b8670a2bf31fc63e8c91192632642908545141d3bee0728efaa2bb16bc29a515b834209140ea5159a046010c8abc0b31b69455622083430749454e2a18ce10d5e1d1c2bc51519e3a0e448a7c00d002637028a6c5a50b3e171a8a5c4c50585452612585d4a28f109c22a4db98bf2186c2ed8db8a28b17bc25984b70696425a833c2e520cd450e1598df4a2830b843a847cf8bee0b8426387cea27f0acc7724f678096440a206c40d1ecd44f64e989d50b6a275a89dc5a313c944e62cc859d13cd195630486551be144de2d8825c9d67036c7594e93809e3a4a89ac5510785376e8828dda923f039402b8171123d44ce03f8245018d44c61df8ed09d6f058c75b4c558242047c62a4d059a0a33fc2468caca00b132c802512f81a6018a896c6070caa396a895cfc121fd44a625f875088df03ac2378490a24f10dc0c68e06a04f12fc8134d77875a35da6f1c4bd1bc52ec608e811b1761449613285e69f7f3efc30c510b86e2203a042c03701093e061188f80a1d7133c88550df812e43aa7d2c4cf21bd3d2e32388409087166c4214f298b5a3d2a789c3c91f493c3625f8f288fdb133c3f64e1f80a2387a20ec1571e25106e20e86390835381e2a38e0719a51d7e1db803500c10e3e355866500be00140e44011823e0e3c1d88dc30ebe00440018f0ca0df17e483751238bf21d42890c2730505447e0d68528a23b05f426084f8a23701ec0408420a2330bac18d51178bd617b407c40dd81ba02725cec12102362e72450c2ef114143e60b8830e8abb18542ae505b86fa43e27c5c4bf20b52dd6017812d05b106a60d48b749d0f06fc7434ba384da3e2a5cfc1e31ea92e5e5d18bab173e2e5a88ac36908e612227cac5ab089612fc7ca51038102440a889c17105ad0536096814ca2230bbc163510f9346130c4d2510d9dde12d2885c12f02991fb609787ec84b7031412d510983c60b12336c04500d5096e05a825a819f19b401d80cea20f066c0fa510584de0a0a881c33d005d079e2c981e6825304a40a44faf891a3eba880c5f70f9d43fe16e82ef063943f616f8e54a1eb0fc420c50e9899e11e409790e9212e12da874c4cf21d212cc1f9812f1b753a1e87d82829517185487b85f495032a045454a7585de29d24c4d0f51d0e2622157c2af1aff03cc2fa4d7d9afa2f6c6bf50fb84e209cc01750f986d243c287bc27704f200ba87ac2f305ee267a7ecc0531fb12a2e56582f7151543ce17782dd0c8239b416450f190060a14138802e9e630bac16e8f30a1df0a1c142826d05751f9e04b87e6855717cc1554e8585de3a12542cabf05ee2a12540c2f305de2a02876c4d51ebd43362ff90cca1d7136c784500ba016275a874c4cf0961439e045814a9e6b113479a47ed88f212ca181c5f70fd90c061808302a1cb135479050e388ee0fca870c1df21b9437e09884b6a1bb0f942ca50db816602c418850d986760e825c3c569170d435e2ba857113ad435650f85b70b822e1a869c5b71335434630a8558a14f429c4f9504f8bf2413a848c64709aa)) (q (ReplayFast.packedGroup 6 0x2f845ee8bdf023e1024363cbe30066385c272c28903a9102632b83071f45028602e87bf018e3e4c114824904862f9c5f28be900ee06442a181c901a6382c35780a10dc20eec7248bf50b2610245f940d584761094222843d08822fdc5fa8bf3077603543a484e508b117a6014816d0d8d13a611e8bed046e45345f342a9a2b62f9a0edc0e31b6a2f745f091d717f200740188043008a3f3477d8bef17f22fd41da8be101c601b41e78bf108520ccc7c286fb0dfe1bcc396835d07ea328c84b8bf709ea123427441a38bd210a412080d50762068c8f4803323cd068e02a865f0cc61be41c8853f1f76075c0ed8be703460a9415485f517da08d40b2815d17ee12ac5ef51e9876246b28f3cbe317d60a6c32b51e587a22fe28f1c63f17d9454e5f18fcd22a547861d383b9073e0cec5f74fe7a3be2fd406280c10c7e3f9c5fb51df848a2f9c03b824117d2014411480db085a173433e86750dc21a2c2e385930c7e2fcc5fb84ad17be3e3c8eec2c1024d476e0b080510516044437e8e451c96003c0e641118012002c08851d9844207ec4b951d782aa055c8eacbdd054a2fb28e9c0f11afd473e0c782330391459e0738bf523a6038c5c680e717ea2f848e78be50166459c5f891d503ad459e5f080e3171a047c0aa8077009e039c5fa80c90762459c32f82370e6d475601680b50749474e213842923a32fcc8aa8bf0a39f01dc119842d0f01473608f91b2a39712348d94e8d88563a328e4c3c717e9471e02b80e3018d471615e8139026d470e0ab822f0e6d08d603b82350df936961a18da4a3832fac14d8be49f1b0d047c651bf82c246f65f591bb85362f721f3cff707ce2fa273cc0ef1cf10f9e1f391b982aa054c5ee8d3f17bd0f9e118805500f2109c06c86750e0e32041f38bee9caf3df429f85511cad46de5f480db046217347dd825303f62f9a006c00d08b146d61918beaa36704645ee51b18332068c14251af803600b41e7839d016a01a28d6c0d500c540b681683908ea707ec12946efa05e2f940cc80db0dde1c5c3a98e3b0e5e10dc02a83b108b2003429f8fbb1f622f9c1248fb317da05845ee81d923570a6c5f5400d876210dc3ab8e97072600345f984e306722fda816d02d0af146a61d383af1fc945368ad9077852a2faa7f2cdb717e10f1619b833517e22fbc1e2806e9faf01dc7eb4ef197ce366e7bd8bde8e8f05440ac869d9de22fda0f8c0e503e20e9c33941f18e861a745fc85cb047610dc2a38fe50d86039402b824b22a2095c0a882f517da366c0f88bf71c0e10fc19b8f930e8e2fca817c17717f23c046e68b8c9fcb151c21b8e3b1c960e44783c01319a53c0606d823b1d670ec4817474797d22f9c1198747171a034c81783ad14a62fba3a3cbe917ce08cc0c885470392392c361869d17f2172c3a38bed1c9f1df45f04747886e1d1c5fb8be11c87035c0ac8dc88e8f0ce42a280770b9610dc71b874381ae2f820f7c1ef17ce387435786e10b8e164c153c4ad17e507be222817100ae091c7c982d309562f840aa8bdd1e163dfc25382a7234207ba050c0a10a86387435786e10e8e164c3a18bf29b3710e46e4891f82b22f820f8c5cb0a861efc11680530316002c002819117ce091c0f881f703f20b4c1298bdf0d86198c0318b8d123e2fdc21c815f1c6d247e123891f17ea10b40fe8d9a8e8f0ba42e585430f7e08b4724842d08722fd45fb81711c8600140c88be7048e247c5c6874700c6072c33382890d8a393c1884e438b96150c11681c90e8f1abc3a3865d0af537262e585431c6e01dc03a800b17ce2f7c6e482d3048e07e40f94e37845a014c6e08dfd031606440fc907717cd37de2a187a323251d0e5f0815302b21d0a204c44100ba150c7c98be7032238746e48e1503f6197c5f1906508122fbc78a8e3717191d0e3a18bf68f47000400587a28e9301e42138ea68e8712b45ef46c7854a046219cc4ad04ab2f7c0fec15317c100361998bef001a0cc40bb8bf90462173406d842900aa19f433d8e950e3a1b8435c83f508b207f42e3853f0a8e2f947808be31f0e3eec5f341fd897e0cdc19983390026003406d842900aa2e242ce84050e1e1c4c3a486a10b2a07f412a82dd1fc905de3638f810d8e15041d782310b9a036c21480551712094c171817707221c0471d87450e5e1c6c2bc857b1e0e45347598459097e41bc3b0878b0e923cac37e82f509ca37da0bbc5cd0462036c363825305c615041d7842900aa00340bb83930e0238ec3a2872f0e361bf42bd914d1d66116417a84e5097e390a0bbc00d0b9a08c406d86c704a60b8c2a083af085201545c487430e361d4c37e8eb308b245340bb474386662fbc00980070b9a08c406d86c704a607e42a083af0cc6392c3a18063039215e45c68be50a3e01147608be303f637645f34177897e05dc271858e8d8f15041d785cd01b610a436186c71c761c747c283931d661164198833709c20fd45f9909717ed469e5f081531efe2f7a8cac06d1b6a0f4400c8bf1232a04628d2c63f17ed468e3df85c90b962fd45f482430ec94686045814e95130bbc4d24a7d95120bcc1778a7c9c8f0344723519f9f323272651d19f19460ff45fa519f87fe0fdc5f94cab81aa32ac8a3519d87ee03728cdc11f021d46661998f84a32f00741cf40eb81d6387a8c1c07723051c661fb91470b26) (ReplayFast.packedGroup 6 0x3a8c755824317ca2f9c5f6854702ae3abc11a404d8102110c5f08bf117de0e9c2248011171a0f8c0d1853f0a8e2f947da82411d462f8c0268fbb2042075c5f3802922ce12a47fe8bdc83470ccc2148055038a315c1c8811f0e062fac5ee81a3172a34fc5f2829717be08ec5f6807522d11b4603c86519b6e2fca21ac0111fc110ae1ef80e700d9079e48f83b1038a10dc02a823700ee1cdc32f842b086a151c5f28fb503cd10d603b8237086e07141d8864e885701540e2867b1c1219f438183b1002214fc3ab878100262f7408b8289039a47021c7c3a91c7d0ade120825f088605445f98e970df61c1c15b877917cd0ade2218bf31d2e1c0c33483b1038a08340f3cef317c506965f3818b02cf08dc0f341518a7e151c5f282412042098412f91910b5e160c15b8bea81a7039403640c197c2035c8dc8e571b9a2f8a051c011045208c48e38be88023034c05180c117ea00445f880c3076e1b42051c0c117ea0714051842b17ee05447058b8c82a303045fa80a3084e2fcc0088bf1079e36da051c0a301a72e340088bf1079e034a051cbe101822fd40e280a317ca054403a800100122f7c0b3816917ba2fb408f90171e0505460608bf5038a06940518be502a2464a0e2c0d917c1069629f801117e206945c683cf00222fc406180b118ea0e7a0d2c53f00222fc40a880c3034a0e3c1cf838906762fcc5f78079006a3a4a0d2c0a317ca08e40e28bed186239f40d2438f80222fc40518be502a204361e68df717f100460518be500222f740b68bed047203045fa8be101b204347598b8c821b0434069410f87523b52086c0c117ea10a40088bdd02ce2f7c03a815101462f940298be101b205b45f682390dfa38ec086401181822fd421480a317ca014c0a88be101b200442468bf702e205ac5f68bdf1f1e08e414580750dfa387c71d811f171a034c086c3a707c20f5c5fc8e4d17dd00460608bf517c2036421480a317ca014c0a880b100222e340878bed02d22f7c03a810d071e1bf471d8393074e01b21c7c0a302df08ec5f2410d81822fd45f0842901b200445c680a317ca02c4086410f81822fd45f0842901b200445c680a317ca02c411c91db021b151473f8bf8818303045c683dd01822e34069c0b100d903060518be500a605440868bf901a62fb40b6816902e230c45f08bdd17be3e3c5fb80d100ea043c0608bf108722fac775900117d22fbc11680351bf503060698bed02d22f7c03a8be101a205c45fb816d17ba3e3c61880a317ca05440608435091a35d47ec8faf1b862fa4119866517ce3a043448be2821f0e9c1e983c917de2fc401a90171ae9034e0868bf901462f940a880c30162030411c80d317ba059c0b78bdf17ee2f8403a80d11f0a043c5f486510dbe1a6c1c746df81462f94029815108721cda328c3151dc5043e7c28be101a204345fc8151018602c418c810f071f062427883db08cd043e7c280d317ba2f84068816717be01d40b78bf701462f9411c805302a21a6c34f8737071e10d429f86f317e1034e7dc80a317ca0a2c11c8151018602c406080d30dbe043c5ef8be102d603443288bf71dce2fa42468be31dea2fc410d83c70a06119a069c6871c12028c5f2828b02a203042af90091cc2034c5f18be717d21a261068ef4821b0434218c0d117c1043621880a317ca05443448bf10a8a0ecc8a8823917da30c40868e7d9c1a0192344cf850d1130c60b68be1023e2f72344c3c718622fcc7058bf70862030c3448e7d0da33c645f7468980f2028c5f2805302a2030c058865f0cca198c34086891f5a1a7c7d58233045a2fb40b68169034a2f845ee8bdf08ce3e3c278812703120b743684df7847637da0d3c1a703ed10c60528e0b17ee10d42188bf09c17028c5f2815102de05c45ee872d17d910c62188e0aa0330af4093472da0322f82379c43117e61b861e3838888130eec204410d82a205b40b4817117ba3e3c0868bf68d8f08c439641a582da05a45f086c717b9028e05191ab0349028e05180b11cfe06940588bf90de62fc42a086e08de72fe40d28bdd00a203048d881d703b618542a98be90b962fac1188be101ae054414a829317da17d43be86bf1dda2fcc31f86f2a29b41dc5f650978aa2075a816cb8d1f73047c5f046e197f236d40ed806d008601145f483a717de3f3477d833317ea174c214902c81472f840518bdc881310ac74940a3971a047c06881511c921b847dc8001000600cc70f8be3046208dc0518be908122f9a7dcc11f0dc203440a88fb900be00247db4fb99f0a013c0a880d10dc2385c6fd8bdf047a05a45f64f8597c2047c5ee816d17da05bc8d24e8b89a21222724c437085a10cc5f88bf51c172fcc618c3c71b6d1e0624683928dc30a240d2c0c123620752051c0a317f22e340688bed018206646188bf1047a10dc37081a48de712a45fb46c79c362f7a051cb8d01a22fb405181a597be05ac8d24173a2b601dc5f340ed841a097a051c0a302a22e3403a80ed17e2150421b8e8a81db0404091817300ea028c0618b8d01da00b40cc8be3074a15543c081a5086612a45f940ed81da028c0608b8d0dc210b42198bf517e61bcc363472d8b96095a379c34302a2030c0608b8d20460a247dc8bef077e0e72370c0ed00ea05440608676814703045c680a3046e08f41188be717da2fa40d0816d02d2)))) (q (q (ReplayFast.packedGroup 6 0x58c21e8bf5038a03a40b7844117e601e472280510cfa1c7433d8e09016a006429f839900d22e340ae8bf90aa2072c5f2415d8776172475440a580560e7433c8dc30cca0f3c5c680a517ca05745f483c1079a13bc5f7415d8022057412086f2814b0f3c5c686791b8619943438e09074e05bc355868d17d202940ae468d874e05bc34680628d5744bc346c005038d19e60508bdd0efe02845ee80e902160f3c81645c38f461e220aec0a117ba01440b7802b0b860904121823f17ca2fb45f3816100ee19e437e81c502b91a163428b8a8b8702845ee816f01d200ac01080230022031c3b291c701922fd45c68be1023e05540858e1f1b8601d4000866517be018407a80f7074e0eec3c28bf884ab01dc0508bdd02de03a4011801102c209545f485c317ca09042bc91c7171a2f8408f86730de6387a339c241005213922e1c57901422f74145819102c201dc028816f005619e435a86fd0b8607a212ac0a117ba00ac12a8be5051615e4339425584aa15e622291a484ab15e45ef80f501ee155412a46799c963a0c5c5457981d202845ee81610af2049a339c3a50a7e2e2c35586dd05fa2f820ecc28903b115e60508bdd02c201dc028816f0d1a07f433c44ef9e2a2fe20fec425005610b40aed1c9073902860ae80a117d208fc1208be717ca07f435384ef0a7e3872277c1fd0d4e05740508be904822f9411f8be7032213bc6698bf089df0574062825580560e920fec0ef17be05740508be904862fb411f8be7058207f407481f18d16049a050c0a117ca2fac14d8e7c81431d0c0fe815d018a03bc5ef807502de00ac0508bf7087209545c680f117e207c429f854323ca0e7a0f8c0f117e22f8402987430cf61b140598fe91fae2f8c5f3824717da1df42e591e50ce503c63a185471fd22f8c81781f117e902863a1816f0056006401480a1085a10dc21986b717ea2fc45f9853f1d9644c46d281cd074e2fbc5c68bf90b963c548a986670d8a1d141298e9b0af10286029874303fa05740778bdf00ea03cc078816f0056006433d86c51c1202845f68255171a2f843be85cb0b9a2fe46d88bf484ab07f40778bdf00ea05bc0ae80c50056004412a8bf10a8e1e24144811684ab0e941ce853f074e3a9a050c743018a02cc00882471b922f9c5fc8191232a334c5c680a117e107f60778254814300440508bf91b7e0e920aecbe109de2fcc76a80ef17be054c0fe8bf109de2fcc0ae853f22a905767268be500a603bc5ef807502de008c01080110d5e031c06486790d1a05745f680e90f120a2480c831283fb008c01080110d5e031c064815d17da39345f280ef17be05bc2a3843703f913be7578bf108660f94011802100221abc06380c902ba2fb47268be501de2f7c079816f01d200ac1d2853f1c1613bc5fb4eaf9c9a2f942a380230042004435780c7019205745f68e4d17ca03bc5ef816f085e07f60fe80750f120a247444e0b80a601d40af87890cf20a243468e0a8d5f03bc07986af17e2111422084b88d5f3bd45fa8e4d17ca3bcc7708be7032210940778bdf02de006466985470d5e3f5c381815f1d5e2fdc19b844317e53bd67798ee117ce10947268be501de2f7c0b7843d087e2fc45fb854702be3f5a779c0ef01e607145fa843f087612e2775c43117193b9e7758bea9dc305745f68ee117d60a5c8d34ee1884a39345f2805301de2f7c03a816f003219ec37e8e091c763b84220843b17e22fd42a38f071d5f109405a83910eae3aba770c0ef17be01d40b784251c9a2f9402986790d1a1bf471d80b501d200640148bf303ee0af47d48bf7088a10fc5f88bf50a8e0cdc74b83911d5f2e341d3806882bb0084011801102ba03240e280c717ea10fc8d246b7886e10cc8e8415d81de2f7c0ae82e91c9a2f94029807501e205bc07480291d1a2f9c0c882c10d6e07a42c98bf31daa3abc33c4ed5805600840118011084a10b421b83f317ea2fc482b8eca8d6f03a435b8eaf8d1a049a746c2d703ed39368d58e4c8aab154c2aa85f49cfb004408b4e578052075a726c02903a905be0b78229005207540b7823d229938fe78c8bf09c173b847d44df782ca469c14b8bec9aeb00440894c3182262f722f4c02d074a45541d0844517e601e46188be5079a06845f3823703322f8c5fb81c517f20f3c5c680330812058c0b28bdd0bd22fb2618c079088a2fdc1d381c500a608ec1e68bf90b922f8448fc1591d1903562a1823b03921abc38e80d4839b0f24765419b805200448d9842d038a14fc01680510efe066c5f281a10aa22f9c5fc8077046e172433d87370e5e1c5c2e3859317e611041f983f5235211520cdc77f038a062c01280110476073403b807917ce2fcc11f819b08822f8c8e38b8d17c2072408f8e150cbe3a020e6c23b00a210b40e2818b00221bf472581cd05162fac5f682431fc11dfe0aa8be08ac309dc2b0907c8de710b421b843317ea2fc45f980810ec91a060b08051038a047c379877f0cbe198c340810b00121b7a3bfc1c50ebe2fbc1a08061074e0ec41dd8bf117f215441d046f382c201440e280010006042c71586df885a08f437e468997da12a60ab8be0846b08fc34441a397e208d42a081a2846b2fc41998429074e0e4471d871b0efe17240d1c3e117f101365f78bf1066610a402a8081074e0714008844317c2013402b80e3238e) (q (ReplayFast.packedGroup 6 0x8c45f0815507a2173427a84570ca2034c5fa866d1f310bf61e885511f060e8a167cd7907b22fbc0698bf517c20f445f881a307ce2fdc0268bf281a70f7c06942c188520ea471c42a797e217341188be1038a0a9c5f2902f0a8e2f8c6708e4b0d86094c3be875303f22fb45f38e05059e0a12153c17717f20f8415386c31c7610a40368c8100d602cc5f7801b07520ccc0eb853f07210a9e2e68be11f021df418a8bed17d60a5476642a597d2174c3a1844117e6075c0cc81a117c63e5c5f3429d82c605948ea416f9f6a2f8c019816f08822fcc12a8bf9077617246558bef06760f041d042558bd2425a0b7c16f002221220edc4452052076c7be8bef074a45541e68035004e2fcc5fc81fd17d2174c65541fd802205bc75141db874e0eec0ed8bf883e30af417e41db8aa23df20e5c11f237905be8108be101ce2fd40aecbeb05120a6c14a829d05262f743408bec82b72fac0738ee3064e16c412f411188c6134c23340a5854a478a050c0131ae90086008805b0cce1b1432f804f0f7e031c751824917d22fb43a18eed05ea1b1a009c0a517e210dc0108be502222fdc0528bf1002607143a1815b17ea2fa4062815d047e2f9c2a38b8b19ce076a009c0a117ba1dfc153802117ca072c14481f117da02945f8854700422f940098bdf01422f74028816f00523f5c6e08be7031a0b4c1318f7b17c63e8c0fc83151bfe2fa20f8c0a117ba00845f2828b039704445fb801317be07f40108be501422f74028816f0dfa392c0528bf102de151c0e5402182222fdc010824517ce01dc0b7824117d21d0c0508bdd00a209245f681610cfa1c340edc01317be02945f884ad0ef22fca010c1f101422f740ed80212059076e0f88255171a00860098bdf01ee02945f880a1005600640108023005207540eb8a8b0a962fe40ed817717d109560508bdd02222fdc0ad816f01d200a4153867702c22fb40148254854f04445fb801317be07f603c82a683e304445fb815b00262f7c0508bdd02de03a40108023005200445fa843f17c2031c0aa80e5171a047c2568bf300f219da0adc0210046004406481c5018e10fc5fa4111805204445f291e3049213940888be523c609240508bdd02c602945f8848d00262f7c0b780e902b6391403b8be703b30b4c81b415b805207f429f81d6822302845ee8111051607c45f6411182b62fa40528bf10a8e07640508bdd02c612340b780e903fa044472241f182b62fa40528bf10a8e076400882891fc22faa0ecc0a517e202845ee80e9047e090c5f38bed05161a1475b415b8e8602845ee8163014a2fc4246816f01e3151c78e914f0729004e0ec8be501422f740ad80a517e205bc2a38437002603c45f487430d1a0a2c33c8bec81e3004c0528bf103b22f940508bdd02b603a411f824317ce2fb4160828b0eee07c43534013814a2fc40ec8be50a8e02845ee80e90042008c0088673002603240e2874303fa031c5fa8be9051610fc21d8bed17d62fdc5f983231d22208a009c0a517e210dc0ec8be50a8e02845ee815b00ea01440b7867b0cfa3824381868d086a2fa40788cd3171a004c0028395020e37ea21ac0a117ba07645f2868d17d60a2c5f6867308691a360528bf1086e02845ee815b02de01d40ec8be50a8e1e22339c0a517e210dc0ec8be50a8e02845ee815b00ea05bc144878903fb02945f880a117ba03a40108023002203240e280c717ea10fc21d8bf70eda2fca0ecc02903fa07643a18ffb17d107660fe867300521a34122824904822f9c5f68be903b21aaa346c1fd1cad19ce052843717e107f601481fd0857092412ad07703a907f60fe8bf904aa07143a18bf517d210ac77542558a7e2fb40fe8bf90a9609540528bf1086e0284091911717ba056c03a805102de03a401580190042008c01480110cfa3914381848d17ee19cc3468be91d1e38047fb8bf504f22a2c1568b8d1b0e18a474b84a117e60f54026468d97da09540528bf1086e1aac5f3868d057a40da346c0a117ba01d4028868c8d5702845ee807500a20b04346c41d17c119ce0ad8fe684ab02945f8843701422f740ad807500a205bc07482890ce62fa43a1915b0cea2f9c34591dc83fb048c05280a10ac6445c8bf85570bde03e2086c43d17e903d607a80f70aa902960508bdd0efe02845ee80a504aa2f945f5828b17da07f4086853f051205bc00886790d1a3f845f4468d82de1d0c0fe810d0a7e3f5c5f380a117ba02941458bed051237245fc86ab1c6e1a3403a83151b351aae01585cd039a2fd2346c7431c6e095c0058bd50d8519e6121824717d22f9c3a18fd684ab07f408680a5051202845ee805100521544700915b03aa2fe45f48be70492172c3a18bed02c209547d982eb0d8a3ffa0eecbed1f262f9a0aec0a117ba008401180111dae039c5f68ea305162f92086c02b074a029414480a117ba05bc07480190052031405a8425088a110421e81dd17ee2fcc5fa8be502c601e40e2815d1c460434034902c821b0e9c1e7810d171913be1e68bf882bb10f45fa81c501422f740288425088a2fdc0b1816f08822fcc03c87370cbe0294015810707420f041e78bef0ebe2e32052c0a117ba01440b7802b014a10942228441087a2fdc5f98bf502c601e40e2867d0e3a05741d083a707820f345f78bf90b92451a0aec0a5088a2fdc0508bdd084a) (ReplayFast.packedGroup 6 0x104c5f98bef0b260eb41f48ead0721066e19b833317e605745f740bf88c6044423385b11e4102f60cd80a917f201640528bf1009a2e3405e8bf302ba2fbc1d68bf101522fe40528059017a2fcc0ae8bef066602fa0aec3d30a0902f60268b8d086202f205fc4371c0e449c0c88be3046a2f9a05ec07900b208ec5f88437009a2e340278ee704c2097411f81f90d122f9c33d8593032238c202cc0a517e203040088bf5017e2fcc0d18be700fe3aac7518be5017a01645ee804d171a1dfc3c1823902b9068e5f880c1009a2e345fa80bf17e63a5c37d87070ef1066e7338be4817f02fc5fa41538512054614591b2817b004405e8eaa817f029400880811d462f940a98bf0814b2fc405280c102a22f9405f815317e905768da8bec82a708ec0a940bf809a2e345f080d1084a031405f80bb009e004c0088e8f087608ec5fb8bf302b201e437e8e3b0eea30c20a9c04d171a071475941519d4218e405480c1084a2fe40a88bf502ba054c5f0415da2b6195c1124153809a2e3406881cb18ae2fbc1e98411099211820a8c0a917f201345c682b717ee079c5f3915b01ab05745f040a5884a2fc40268b8d018202945fa81c50762192c78780c519a62f9406a8bf308862fdc0f38be7181a0984086c32717d503562128bf1018201345c680a517ea0ec40e28f0f0c96334c5f280a917f20f9415b8446814b02a40608425018a02fc05d8bf9009a2e340088ee31d1e10ec12f8bf717e6029401a803317de2f8c1e9853104363db42c540a583f23b8c0528be501aa2f8c11a8be70b261d5206acce11ff20352052c337009a2e3408683950df61bfc7208dc302a20a2414e80a517ba466c5f041519c02456c0d2410d8026004408640d5866e07e4670818d224e1a9c0d883a71c82147c2c581671eda08445f340c181822f9429f80a917f203542a38bf102a20e240a98bf51e26369c21e825d02223c220a9c0d5207602a45fc80d501822f942a38bf10a7e05441c48bf3009a2e345f380dd17de0f0c062826081bb164c2248433006a0edc65180dd0a3e161206ac0c117ca14fc0548bf901aa097c062823f0a8e2f9c5f883c317de05442c2839f07120cc45f9815317ea3c4c08885ad0841054e219804d171a07141db8b230e31054605484ee81ab02a45fc80d502a20f345f841518182151c5f240d581822f9412c80d50a8e2fc206ac53f002203542228bf7236a478a06ac05d018e009c1cf40c18a7e02a45fc80110482212406a815117e102a60268b8d0f7e02a429f80c117ca07f406a854117e104365f5848d2376472a06ac241009a2e340b7810c8183150c054c0a900b22f740268b8d1f721e52054c7bf0ac601345c68011015203045f2855b0476035475580c717ce3bac12180771c3a2fb4725815301422f740b0828b1c92170a0a9c04d171a0ee45f790291c923eac5fb40c181521efc2b1804d171a0044751842501822fc48bf819b17ea10ec21f84e917e62fdc0d1865717c610c40a941a3809a2e3403c83b3053a10c4327419b809a2e341d987bf002607140a98be30cae066430a8f8d17de0b0401a87030cd246b2060c42504821efc00980110eca0e6c1cc8bf5018200c46dd81d1033503060268b8d04821efc008876517ea0eec2e481c5235a199c33487450e3a15ec22c861709e2128a054c7bf009a2e3400880c117ca07f41208fb517c602a40a98bf10eca05bc5fa4153809a2e341d98033084a004c0088f1700c62fcc32f84430df22fdc1c9878101db46f48e540c1809a2e34008823b01aa3aac5f38eeb1c3a385432f80ed17e210dc06040ed809a2e348f0804d171a018c01a8eb117dd035611d87bf009a2e3400880c5084a02a40608bf10eca11142208bf517ee2fcc2e483bb0e9203540af816503222f7c5f68be705a63e8c0c68be281830ecc70140a9809a3baa051d1cd17c101a6017833b06862fbc5f983b5228d01360608bf9009a15045f8854317ca14fc03480b3235e075a034c0c117f2013429f854117e2150c5f283cf00d23e0c8cb404d809a3bec5fa406f847e03b2026c06f17e203045fc817717d235e40378bf101822fe40bb8be9075e17240e28be107ae2fbc16081a31c762fdc38d804d228e2fca037c0a301822fe421e8bf50b9202a45f48a1908822fcc21e8bf5016a03045fc83991b5a01bc7e6841b1f32424c4f040a9814611045f9807917c211145fb8159087a2fd427a80c117f217240e28425016a08c450c87d90732115c0378f9881471efc00880a317ca02a45f480e31d4502a60518be523622f842158bed02ae0c640a98bf5085a02a20a9c0e5079601b2054c0c117f2172c5fa87dd0fb202aa051c0a317ee478c21c80c117f21efc5f080111c862fa412191c6814703045fc87bf01462f8400882a70152055c0a98bed17be468c0f742a781822fe43df80a317c20a9c5f487430b960b3c3be8bed1c923722167c0530f7e015c00986c30d7e392c77681c919c22fcc0c58be30686010c01742a78f7e028c02b801101c63aac8e38be704862fb4153828b01422f72153ce1d0d4e1c1c07182a7062a38743538e4103220bbc73881f904b90a9e3548bdf095a2fcc21983c507d907c60f8813681830b3c5f480c101a60a9c5fa40c187a21b441e880d317ea10b41678be9074a03045fb43a581a62fd40e2842d01422f7402882cf17d2))) (q (q (ReplayFast.packedGroup 6 0x14fc3d183a71b6d018e0068bf100f22fcc220800717ca0f0c3e8854317f1003e0068bf100c60e74725804d171a013c02c87431c92001c5f2822d001a2fc42208bf300f219d4345844517ee3eb435f802117ea173412b8315018a01a45f38011014a2fb41888f3d05120af416981c717be003c09340a5801a15e45f8406980422fd4724800d17e201640038be5045a01345c68743009e004403b81911fae3ecc37e853f0d72198c02d8bef0676018c1c4839f17e603142c980ab03d20c541778e9917d9018e0268b8d00422fd4331805b17de00341e08bf080b700d41db91ac804300345f8843d00ba01345c68059000e2f943a1801100d21a247c98be7014a14fc6d38bef006a016c38486631c96017c0108e6080b7018c0068bf1087a029429f839f0662016c5f9801100ba01a43448f9317ce164c7248eb507d1029602d8bf3001a2fc421e801100ba018c03486891f262f9c2c9800717ca392470e86a70e0e118c1fa83ea80d3016c5f98079001a2fc421e8e4900ba01640038be5045a1d0c00880a51fae01a40ee40a5801a2fc4031853f19c901a67248059000e2f941168743002600440a9878880c700341e38bf080b700345f886e1000e40d40068fe480430a240098011020a46ca006c00d17ea00843a38be08043004c008811300b2001c5f28bdd001a2fd41168743002210dc078848d0d39003602c800717ca01347808b8c800f01643a1804d171a013c009805b001a02e4114824504922f9c5f6807700422fd421685cd00d22fc41d8817700c62fe45f181990dde001c29f854f0b8e18fc2c98beb17ee2fcc0378339071e2fba003c05900422fd40348bf102ee2fe40038e0f17d501a6003802117ea00341228be7018a01345c68069226a15445f7838901ba2fca034c00700b200845fa85cd009a2e345fc83bb13ad001e006805900422fd42e6842d048a2f9c03b824917da08a405c805b0e8601345c6801300220e9c0318be30332001c5f883cd17f201a45fb81db0a7e074c08c8bdd02c2477a034c04d171a013c009816508121cdc018871700d1001e1d3842d0e8601345c6817717f2001c29f901d017a01345c6803507aa2fba003c177000e2fe2010c00d00b200841d3824517ce01dc1248bed04521d0c0268b8d014a172c5fc83c907a62fc45f78437006a12a474940a5848a2f9c1248bed014a02a435f8e4e815301dc3a1804d171a013c8e18be0814b09245f6804d171a10dc5f883c9077e2fe45f78f150cce1b14727406380ee013c01981fb031e018c32f86671ca21b147c38e71014a094417685b90e6d0086006824517ce01643a1804d171a02a45fc85cb00422f8c35980a50b261b0c5f9866314a63c545f7402180b202a45fc85cb009a2e3402d8013033200847b38bef0772275a010c19900b201345c6800d048a2f9c11480c50172016c0098bf30b26008478a8bef009600bc19d8bf107662752054c0a91c5e2fc2054c0c10152294c5f940a9801a09145f38593018202a41248bed00b21d0c12580ed0d620c645f040ed8a6240748528586818301345c68bef075a02a4006824517ce016412580c1203a47645f140c1809a2e345f783ad006a003421b824517ce01dc1248bed045201643a1804d171a02f68df8e928153003421b8245018a02e402d80590e8601345c6853f0a9e073c0548bf302ba2fbc01a8333075a3712054cbe7049601345c6859313aa0eb45f780a917c608840fd89808153004c5f5806f84fe3e32006c05b002200345fa8e2d17e602a40378bf0815300345fa805b002210f43df80c680df00345fa805b002201bc5fb843f2266031c05e8be680df0164009801100de08c419b842f00f21d0c0268b8d009e004c00886fd1c7602a43ba80ed072902a61188743009a2e340278eed0cbe004c008853f1f622f8c7408be103964732037c29d02c646ca006c05b00b2092c008800d17f21efc063806f054a05dc5f8406f809a2e345fc83bb00b2174c0378bf10732275a037c17700b1003602c806f17e202a429f8231000f17340068743009a2e348f48031000e00d4019875717de2f8c380853103321b140e081f904a500362e68429009a2e341d887430cbe19a437c871d001902a60378bf100b2092c0268b8d1f622f8c01991e90cce1b148db40a584561d4a037c55104a901660268b8d17d202a45fc8059014a2fd40378be5048215440b740bf82a22fb2037c0a517ea07145f4805900ba03040088beb017e3aac0378425088a11045f18bf717e6063403c8ce1047638240888dc0817f2fac0528bf5038a2fa402c805d018201345c6804f00222f9c03b82331c3a392c70480bf021a031c21284450cf62fdc088cdf718062f72086cbe7010202f45f940bf97ce01dc0e2804d171a013c1218bed0d121b7a05ec5930fad01be0378be8814b2fa400880a917f2016421e80bd17ca029402e8eab17ce06441e4846702223c4c060826104ba44dc12181f917da02fc3538e4102ce07945f98bdf095a469205fc25d239e2f8c7af81bb0b1502f61208551109102960548bf900b210f41e480bf002201747558be7046e044478983f50182064412f8243021a2fb4205841317e62fbc2198593066a0fa4384870b1c961ae476f8b8a80b303040548bf917e2029402c80bd07b6118c088819b02b60fd421b804d171a08fc5f3810d0816) (ReplayFast.packedGroup 6 0xaba176c5a70a4d0b4e00c90e8859f0b7488842c5899a43d215ec4bf1e6d0ade13b907c85530cec1a28488854f36dc800841e830b142c2b38184854b398c294429d897e0d5c8bb428b88d237e2131d0ff1cca3cfa12fc4bf1001096626e902484af1c141de425585d608da129cda1081d07ee27081fa84a3147c2c1424989c20bdc3c341ff9cba363a0c2c1ff1ba903fe2368603097a18746f187690ece1dc437187270e6a3dc46ea849108de13dc01e8155023603fc06c867f030909162e68320848316043dc42399a4218a468741fb82fa07ea0d5c1d1035508de1338cde846b17ec7a042338b1a1862115c17921fd08a6261906a815317ec054421181fa3efa100c62f22920cba0ffd0530a4507f626280fd0cb23dc20fdd0331f82419a041c083028506be23890731d75063676d8bb6807306341018039035d07de2fc85fb163507c628d81f683df06ec87741e9826241e20f3c24304be02c47ba41e5a2b63cbc16d824902d20c420eec2b51dc9076e311863a83b3099c3b141cf885211520e5c2ef167a3cfc32e877309e646120e4c5e321b9071e1778e5a838b13640a741c38c8a40aa0d8c36d0a7906960d2890d05ba242a0d2c2e305be249a0d1c2e705ca29020d0c2e705c228e20b5c13702d612c20cdcbcb07f22f220c4c7a519a105de0bb818913c106461a3839c831f00a4016838106f60e120c4c9cb02ee0d444e841779392272a0b9c26d1746432a0b7cf33037602820b3c273022905961a383a082c73b24315415d88f211dc6d1415ba1f617d20a9ce85150d05460a885650ada27420a8c9d30ae6283a0a2c5691425000e0018b7f028a15d42b78b7c828b2dfc5c1851f16fe2e1a093d199086e194a088c02900320702086c04300d5042e17082c2820b06fc7a840f19f7a14e2076c5f32145039e1bc8fea81bb144c2bf909c81ab18dc21140c182f2214a05fc5dd098a3d0205ec1b91ea102be2d190a08153131405440ab849a45ca054c0fd1e81001e0038c41185207ec61c40a788ba36ca052c2331fad028e17385ab0106131c4a4402184ea0082050c5af0a75017e0fc840e809f17ac2f6802100be013c30880a115be099c17b84a30bfa17ac8b683c107aa3cfc3b386c90386156a050c9a9009e0bdc32e805f09ba401409185eb09b2013c17b82670bee17f429f8f3f18e61da43b3848b0da61d8c3648061059a0a342c8875480d30bdc1338065820e31ca031c1e304ce0bdc16f82c480c343f417b81231e92197202fc611093d01762f685eb22da0a1402cc34d223d013e30a8992809b11b41ab84c308fd00867a28fa50e42423a009c36b09450046171906e801f06e4142400d8b621f9a004c8a105e60bdc4554007800e34f41008d24800f080c0ff8d22800b18dc0a74003963a2c9458f8b2880030014144800317ca000411b82a8800b0004002823117d100160008005046e2f9a002c00917da000c5f280a117ba01345c68be1023e001c0648013034200145ef8e1700662f8c70c820d1bb5002611e8000800b3e9c13184cf2341000e5f580a117ba01345c68be1023e001c064800317c63a0433086a3000208e45f6822d17d20c8c12e81f91d9d000e000823917da08b45f483230466003c5f340019c9202845ee804d171a3ee40508bdd0efe00240008be5000a02845ee8007019201345c6804f1bf6000c0198e1f17c60a24010400580ee01d45f381d917bd00060508bdd009a2e347dc80a117ba001c064804d171a013c5c4801117d2016418a80010cbe1994333869f0d8a2f84128825702aa391c0c485a50e6e130417380750289000600380c9009a2e3402f800d0002001202cc00901422f7402c877f000b00445f480a117ba001c06480b5009a2e3402787370dfa37ec7ec865f1c96001403281c9074e0e3429f83a317e101660508bdd000e03240268b8d00ee01d40538be717be3f8c3564011801202845ee8007019201345c68be102aa1ab45f582890646004403b80751de100460508bdd000e2f840aa80e717ea032405a804d171a013c39b8dfb0cbe00d40328bef076238fa004c0a117ba001c064804d171a2fb40b08be1023e00242af8be4801300240268b8d002200cc5f180218332001c05981d4802300240508bdd17da05840268b8d009e001c0648021002600440518dfa804300240508bdd17da00845f2828b0f6d00860b9800981422f745f68161000e0324057804d171a004c144802117ca016403b807900122f9c5f981a100ba2fbc7b38be317c2047c0858e0d1d01017602c800900020a240508bdd02c2001c064804d171a01745f480e717ea2f841db811f1f6e018202ec05900ea2f7c004828901422f740b0804d171a004c0088be1023e0c640858e6b0d0e04e436d81f080b30a240508bdd02c2001c064804d171a013c39b86fd0d3638ac02c80a117ba058400380c9009a2e34027801300222fd40738be117d2386c18c841d17be47147234059809a03545c6402181422f745f68161000e0324026872d1719003e106825c800f001c006c0a10efe2f72005c33b0739001e0108bf51c9200345f8805d00b2001c5f2822d009a2e343a18013002201a45f3800f17de00d41db805b1d26197c03c800b1c2a2fcc0e3844105123e4c05f400f9c9200345f88059000e2f94116804d171a1d0c027833b001e1bf403c8bf300c6)) (q (ReplayFast.packedGroup 6 0xce41de40f5867203d2151c339054510ae19c842a82bb0ce40ae416f867205ba0c7c339031d19fe19c900282b70ce40ad4173867205ca33ec3391f1901be19c806e8cf30ce4845467786722a2a16cc33905b119ce19c8ba68cd70ce483d466986722dd2333c3392205199619c8e8686030ce41804663867243ea330c33920b5197e19c90f08cb30ce487b46578672415a13dc33904f5194e19c87f48ca30ce46d140c78672031a017c339005d193e19c8d868c97180c79246239b5e42ea2f4c357127d177e16e82e11261177626284c3127d176e0d68fd08bab130c1ab82930bb617743fd8ff28b8708a481c45b9869a415427e45918b62025c112458f8c0a186a2c6c2290f6915ee16f82dd147504fe16e813e813f027c0238f508af302f42b4456d82a2275a2b4c33912a63d140f682a28abf0744868454fa3a6044a0cdc19b171d14f610e814e8a4f30145fe435b86660d6a285c1bb0b5e203227ac5ad1b2913be323832e88d311b40ec446786920a12231c2850be645b221bc2e903e1106e236906c87b30d54285904720a6406a1e8c4cb1ead0d262f9848886731f6c2db87d2863316646cf42ed8be60a12113c0970b62089a167c5af21d90a767ee831e8527169c14e41f184de43220ccc7a122d9057e2cd90b8827f17e47e5413d85be0b8448e40e981d22f646bb8d7a8277012c77f4127818a0c4a074d00f02be2f4a064c0c9027e04f463c40c9800204ec612405780ae435c5938a1280af288459089d8806f04340cc8469006e450c8ac403789de06641f0827f1c32010c02b8037210e3cbc16b915b01ea185480685571d8214648454037a2b218541f083cf0aae13bc1f082930202386403382b5079e18540e980431b6a02b46e780e9093e3c4405a80b1006e09fc0d680570a260f440f88ec102460d2427a8223019213742cb842f1212049c5838acb16062c4458a82e105d9049e18b82e5059e049a18bc5f90bf62d7a093cad315ba2bcc1768af681d313bc0cc83d71b9e09fc02180571b0e11642fa81f1086d00de01b80430a4e3b04064c5b11b9e019c23140378086149c19c84ef033209fc149810100ae45646da8615015a00dc1e883bc806f015c021819907ae0a4c2778e1907c209fc20d8617079e373c8ac80671b6a02b40588ec101d2032405a81d30c2a0a240fc85f70a7e0e9c1a483bd03e210dc5a391a108b23bf426e812700a200dc32e405180ee01cc03c8c34806f10b401b80510632046c2338c2e80a305840288c1d184e0c5c6d4403782c210b402880370cd60c5c29e8da9045e0f6468e453d99fe34046838eb919f90c5e278849e824f10b4028800100e6153c0b0853d024e13c418b8319128e163a2a7cc931932324475c8c948a7b01440b081271b520c6463d4127990e322c642823d024d03a630a80e92006155a293c3cf08824562274c24d11dd0ce6277827f0086015c8ac8db5015a13a419c815d1f1113a602184e922b21854277819907ae019c6da80ad04fe06b402b81bb09520ef42848b471bc240f4282c571138913a60cc83d70086015c81b8dcf1b6a019c056843708b2122e30b849e88b3361c244443787ae18e460d880f0671015619980548837010c6da80e5019202b4277819907ae0f848ac82b500ce373c70c829300ae0f3c20d849f1b0e132c244441b89e218541448051074e155c22090031d8203a40fc843702aa106c6448ca7193a325c64f8001045e01cc093443780a2348468c8c251a2a346c681807304620584093441b823619ac7348c49063230fa02ac055086e38f21dec5f5054711e4245429385264564151845905050a4e8ac90a507ae019c0218db501ca015c6e79159015a02cc05a8fb109de386414984e903320d240c4841b035a27a41de80f7091711dc01743bd8c2a17d47c4850913c20ef486289e68693066430a834909160fcc8288ec10b62088a1a4c349174503d61cb80f5005d13d630a85570882127c0f88ec11e22306c77e44e980ae010c6da80ad01663ec48ac84ef05260f446e686151d850f462f783d083131e940c484e9180d13be6fa915889d30ffc66c44e5a2fe0a0a254c5b1014d122e6ec8e8d095e422c0d3447f85e60b947104469808611a2237ca21130a09344e34469a2ae075a233c1612305118e81b822288b30a6c8ac4455897e41d2223cb7709c22daa1e5c3cb129e13045a044418afe403207cc47901f10b460b482d11bc910fe05880c308cd10d626384c3128110c626388c4885f256426284c312a110ae185827b1ed1109e1af82c4883b01dc0398c32881b10345a485ab14d510362d485a714a910262d3897487f315a42858c7687db17e42d0914087d7113c2ea43e9802e45921f3c2ef10a50f7e34182ef05ee24821ecc3f9084e1a921e9c4c120d10f4607c9002859f0bbc3b087870d82177c16743cb897e131c4b143c984c208821e2c18321fd0f0e63d8bb119690efe6ac85cd1a8d0ef64f085a113cd0e96587859b16250e561ca88e70b3623b21cdcc8d1a12046c66143958b421664472439391c622ec0be887285230a44185438f85de19721c4c16b096d0dee17b8df08453169c11443518306098a0a2c56d0289057e1d78bcc824b057c09242d380520b4a087c429021d0d0e2d88de88427084c6f9433980863b0219bc4d7218d0c9e21d840c855f01cc54b427984f2) (ReplayFast.packedGroup 6 0x45ec063475f9662131c4ab447f82f211fa3a2cf2f11460c42099c133096d115e22b82e305ba28ca37fcad709862b3226fc6ff09bd1abe30086ae89c7138c3a289368e0b1c1447a82e311dd1d663ac891705c624e23acc2e505ce29123abc13521111d5647882e712d90b4616882828ea70664141874986e60d8433147478e8e2a3c2618a988e8f12fc25e8a8c8e5f198c14147078e0e0b8c16e8a228e0f29cc16f8a2488ab11544ef84c111f11b861798d888da309c414246c797022582362c6c7098a1b12252c707231a27b212cc25909491abe30186051545197606281d48aef06dc32742598bba09642b191710e8d15d62d88edc84b31b442ba85770e5e020c357899b138a0bcc12c865c8da31b842bac72f0da213443df85750e923c842d986af04de0a1488a8149025a19423a4c0830aee266c4d8888f00d22802357c57514a215dc4f3870d120e131c59e45758aee15d439785631426144c35746d18ac61d1c8b886d08dc315dc041899b0dc227146c089b08da31d2420785630e8e1cbc28986af0aee17dc50586d113ce260c386890702f63e523a4c5770ac61d1c39785130d5e2944041899b1416279c4c189b1097e32a23a3c5770aea284a395c72b0eb22f1c1da8bce8e8b0b9c521474385761992397c61709411cb639682dd05c628da396ca4905be2b2238dc5ad1bd11c6651382df14fd1c3648382e713051c2e51382e712451c2626284c3129d1c1e26284bd11fd1c1617382e512e11c0e26483888e030b8416f88ee8dff0b741718a308dfb078c6c046f98672134425145058a5a1412379c5390ad615ba377c047029d1b6e28985588acf0b8c16e896e8a73159c29c43e387c615ac89c8a1c87c70f8c5c2859d16991abe1bb8fd28acf16642d28a6c88eb23b42cf889e87c716642d18b4a81070f8c3578083092a1292041c0830d5e1efc1368f8908e611d432885668d5f1abc34546c3920e15ac48146af8dde09b404186170c7212843df85630db60744142900d228645c42d681bf01ea05246e881951bb2165c37986c30bfe0b0c357910e8de717dc4c189f51402279c261864b0c9a0b8c16f89c51ef226c2377c0830a26185413687bf0ac63a7c0db81bf07791b86370857712e627540f189a08dc338cc4c146df93e215ac4fa46dd8b6e3a9236dc51321a11b46846887e8d8f276c26388fa8d8b130c47c46c3936e26e453489ba87c70f8c34546b98ac603c2345cea50b6e15ac50b46758b8e15ac50384bd13e1171e50584bd13e915be6c289828a732e142cf8a6e894b129430b900a894b15dc2b78a1887c7020c2b186150a26171c24583710a7219d404185630a2618542ac85c70106122c1b884a50ac60f8c1cb85130a721efc0e881bf04c519ee16f89708ceb00dc2ac45c78c2e128a2b3c5130c2a1efc2b1909306fa0da48408262894b158c0418617094a0f1c80644a58a26158c2308fd306ee1292183c307097a12fc4ed4307860e27b2282c4850be9138e17182e51229137e52182df1585115e52282df158910f61748f4c834b169c8944195834a065417082e714510c1e25e84c313bd0c160589098856f11c42fa42638c9e19da117c305060e031a0ffc26d052e0a0a0cac2e5034905fe21e81908107185c50a91430105040e2cd8a1c81071adc2b8861700ae020c0818125892a27d2081c6170d6e020c02b8571138a28044478d8f0ed21b8c2b181fd009a241c4f384d508ba37d408189b1024a0a540ca41258c2a1ac4174865d0262137435c84b2820715c46c787690dc601344f381fd120e1f743ec84f103fe0a5414d8d8f0ed21b8c02681fd0ee61bb436985710ace0bbc1318e6f071e05fc0ba823109ce19ec33a84571bfa1cbc3458ccd0b8e040c0928b9e83ff185426a87bf0ac60e3c26e85590fda141c33f80930009020e30b8a150c2e015c35b85710aea0adc5058a01111e020c8a18504810705ec30184c10fba1f640fe82e51b1e27d43b487710ee607fc73b86910e6a1bb426e84e309be13f418e900501b608bc0918dfd01063a5215bc6b70ae2241c5009143056d03fe27080fe856f1adc2b887bf0d860adc4fa46c38d6e15c4505888f138a060c6c787710e6a1da437184bd009a13f46ea89e708920d347ce8fcf0d7f26c43518982815311b405446b583fa1ad235cc5ef0ab11ade3598a128d6b12544f746b38b6e2842358c2750d620b5a357c2dd05de1aba358cd3f056115760e8855c81f304bc07c42b788e20adc8b6837306d60d84169802e8d5f3cfc3b986ed0b960c6a2e7c5cf0ba23f7a0b9c2a302e51ab61728c208bbb1ab44eb44358bba10d458b46ad8b6e2752355c13104de07c42bc81711ed11aa60dc802e8d4f132479046a585ce41ba351c2df20dd17160348d9304c6056421c85c502fe42a234fc09709b6052a34dc10704ce0bdc34d8cde851b0bdc6c886c1051a37c234ec10722591a6e36586550da60a3626e8b9d02464012052c2f704ce17fc6c5905d0ed21d9c3b98d9302b21b4c36486ed087245bc1468e6f01ae02920c3ca750d362a0a019c033030d1a6e53a82f715791a36260861a8d13377c2f28cde8d0f1224233847508e606e40d9802e8bbf24a42ef8abc8d0b303c33e419b83362e4c1fb83ff17211a0e17581831bce08da2bdc57b157a0b8c51546819efe052222cc16902910ce619c8458877b))))) (q (q (q (ReplayFast.packedGroup 6 0x198689081148c97219c17388928bcf28fc17389348b730b74318862f002a2ba42f388b10baa3d6c0c185b9159d11a65fd866082bf192c30c87670d921da438381950bee3e7c636850d069a06b423186c708d20b7c55f815f158111a62fb8103147e11a451446c7832a192c7cf834d18da06b4231850d0c321d9c36487690e0e17dc17182dd020628bc0afc46d224a057a35cc68b148e0b7c563468b85c60b7451a4689947a0b9c49946758cea291c173893a8ceb0b8c17289188c97180c302908505ba29e22f3cad905ba2c122d7c5af158e0b8449d45af85ca0b744954577802a25342e189548a2305e483344e59ade2f141d68d6a88fb232c26388708723003c527405980b20662198c5f70a1a3e7c23e85e6836306c454f40c185e60302189ca6516f62abc0318aea84b32fec0f0c4630e920a120cbcb5b098225520c9c1ad168614a204ec01505e602746c1891901822272092c5f3066e039e0738662820728f45168a5704aa225a07dc2f7046d02762e690b2809f2d5408388d2807b2e0436384c7167d005609280150b5e158c0dd85370be23d4a00ac68b0106096409280dd0efe065c3df8563002a027400a851104b2049406e877f03c200f40db8284807b020c081840f0e32181430e87690da604e40928513032e0c543df83bd009e06c401e82df113e01a452f403d81fe2b9200ac5110106096409280dd0efe14fc08187bf0e160c4c27284950cea15dc83c8d8b0ed21d9c3718135005e3d4419881ad002a227c48d880b14bd00563938605020618c412c83a70bee0b9c4b588730f5e1eb44ad819308da041c6ea8491007a03ec2739013002a0e42288c08304b2049406e877f032e1efc2b185110c96027604e82848c97040c288840f0106159c325867b05be01a44bc467b8b6e26ba325c87705be21ea2b3c98705be25b2288c08304b2040c3aa860509ca12541b6861d0ed21b8c28582e709be21da285c5b71209139612c81250c2e078424f44df901625e21b6c8fb05ce25da134c70111e60b9c4b741e181ba1efc1b8910b0d7218e40db8338832f049404185630c2e0aec28586170106040c15d91050ace19ec4cf412586da185c50a876d09be065c32385ff04b2158c447812509aa12544fa861d0ece1c9c500810708da404c248838b09ba3c448bf8f4b050a11747638f64824b223c4838a011b1e1da4371880b0249065e30b836d010628543b684df0bfe09642b184950576223c4fa861d0ece1c9c500810720260e2c272419392ae3dc44ad40158df600540f0851104d2064c0cb44df89be1db426f86de8aef255c1738a5c89bf1efc2bb888f1416362c3b387710d921c9c39a8a0100d226c483f84df120d15de3df8571140a22246c587670ee21b24393873513f601a44d5907f1202137e20781f10af20ba426e868883b311b40ec876887c7103c26f4313862624b416f891a86270b841738a368207020c18981030ad6265c041825902060c4c2bb856b07c6192c24a9051131e2634261877c8c97020c18981030ad6265c0418743062615dc12c90510e8e040c2b583e30bee193432589908e8715dc12c8371020615ac1f1831301061efc2fb8447132623c44cb887902f64144404898c8dbf15c404189948d8716dc4724313862615de081836d8ae21aca189c57704b20c4c1b89051020615ac1f1836d0f7e111c22a80830ef919d60db86d08aef0964189905106da0c1c12c81030ad60f8c6294313820615ac12c83e306da281c30287bf06260b0c1b884c1088e1b0a1f1c599142e41443ba436d87c6096424a810304b2314c345905106da124e2db89f286db130c2db89e483632d9452e806315b5040e24981030362136412c87bf06da2d1c533836b86d61a1a1b6c25903620db45008a0b1f16279c28ac36b07a1124e3df8103036209641b8844788c645b40df857686db111c0d8430382623da210cc85b1e5621620d8c103036227d43b686050432282c25e830305863ddc533421984322802181c76d0c0a2d1c18189e68433223c3b682590206362c3b387270c0a185c50a80830ac611b40838491092613741c5917f043211747a590b684332d1c53489e681bf1bbc10c80de836317fc12c81b120a20f8c16189e7098627d20d8c6df0eda18141f181b1062719d416141b18eda181412c80830f7e158c30b83e30586130c4f3836d1fa606c42d685151b2a1d0a04ec4d51e4203748b884d520a2052404e80e181ee1d8c328409d89aa3c440a4809d01c2087405980b11e9620fc2568fa506251d8e1a28d8c8de7134c2d6863a8207040c379825906e21ae40db81bf0f7e193c3c080830ec60f8c161478189761222379c10307c609642ff86f30d86414438482c28de717fc08183e30de6452c36f46f382060f8c12c90510e122cf21f1c2590ac61e041f186f3037606c23c0d05122e22942081c88f120e1e040818447892a0962081c76d0c0a282c2608d8b05861dc40818735088e37e233fc67f056d1e062ff890713ea1314161810314251dfe3df85630ef11df62fb864d0ed6363c1618605132103760df80dc8ef345fc1cb86628eef130c4354419899a16c42118419012a023c1f783010cf11d7e3af8955098625323afc4c5098e2cba384c7090ebd1dd62cc913a8edb020c4cd47658eca255c2608b5c8ecb12f426289628ec7180c3028aa6818f) (q (ReplayFast.packedGroup 6 0x15367008f91065907660ec89810a1e25fa0ecc98512f225bc4b689770bee1abc0ec8618839b33942a681cc849323b42d2889c8403092410084a08ccf43041c2466590ba09bc1de466184d2186a106c20d212917ae1a38dbb032115362a6834681d31cac07445c580960a1a00fc2b310ba007a1c6c891140626741c6810719ad0e36501838d1435164612481270b2116e624482a90bd617bc1d0839d0ab203148114445888a141a2c8c5b71441160e2c1859107760ed45dc4591977a0edc6b040a586ca02922c7c2b30cbe3d4400f4483821a0a1a093c49703860ae488291430572049a168c58f0f55049e16881272009092612484a0850326740838a02849316dc12441e78c8e079a124ca01120e27d4447880b0e3e1b2415c81c305d2450c4479105136208dc4cd412782e2049c77b42359386164450f84990936450c11a88ed16f625ac55d8b7316ca138463042358572090411a85bb12d108d615c82410c8a126c24c9143049208d41408482849316ec5bc42358c8a17140e189f30bf6065c8a182e90b721d0411a80fd11b2229c458860b049116e647580fd0b7117162cb8de9168d08d611a89ae8b7320445b74235846a11b44ff4235898a0b8411a424985c209222c8c9c3143e08068a182008b1f17b414145839aca2eec1dc8d5e8a23241417089ae84030ae4882820105721914197832b1eea0b440b890048403080424e43558bf61a8439f83550a461784632420184022872241d10503cf0cbc0f3832a84030804219c5bb142d080624b89f305721ee42be8433168e284415c87b90afa125c219837f0ebe450c33086450ac62c647ad875b065e3fdc5dc8c2311b22304465846d089a0804632443389a60ae48a18645065e0cac6d78f05050602c41378f74847f24442638a4a844f089c2c8823f034d0cd679183350866318a009c01307a102fe05f861a832f065c25e84c512c1116603f807b1f8d089603f807b044910ae2868f9f0e023f42096c669025a00ba178d11508ce0df432f410985e2042414742818376307c7b0828106c60dd433143d58366197a0afc37707a1039e88a8650814b039c141409d86ee111a02cc2e505c62192006c00d13320034446800d00b2029433a809d07a902960068059014a005430286190ee61bb42888904814b016400a86050c321da4371800d0c2e0aec49d815f0b5e2b1c0528b05098a03f4241834d1ec22c348278b12814b00543028619051a1d9a02cc00d07aa01640af868b002a181430c87730dda02920afc61702bd02964c08a1d135e093488c40598c2e07bc00683d500b20292053ca110b422872052c0150c0a18643b38d91143a40cc2dd84dd014a15e44d74059801a0f5400a86050c321da439d8617057618bc02c842b1422185c15d800d13e6025c2d882dd0c6218bc3b887350ed200547ad8837069a177405391050b7110ae30b82bb001a005430286190ed21cec31780591422005400686050c3210ac3b44059802a0164508442b93e608a44f243d5801a270a1b3c5ad06ce0b1209dc14d0275016602c8286801b434c71285b700190b0e0bd8a40801b2714161800d002a181430c87730dda241c4c181790fe10f364288f270f5d0c7e0bc816e858716dc44785b7058505d60ba831e85870b0c00a86050c321da4369800d0c2e260c7ed89b1216a09bc85e400d801a185c0f742c3802a003416189c50c2e0aec3e186650056185c15d81151376041c2508cc70afe16d44e042c3801a185c15d814d83322fec1b4866480b7185c877400d80b605342db805b0856003427880150c0a18643b4874b0c2e086442b815f0b8a2bc20afc2bb2209040e44185c31101016e00a86050c321da439d8fd1035a185c15d8286801b185c00a82bb001a4624688858b0b060f841ed83d5079a14fc5d58d0f1a16343402d8ebd0581003600a86050c321da439d861705760034081414d8d86239a081c287035a3f44444400d8c2e005400682bb09b20a1c2af810d0d02162c5de8cc7023a323a006c42b0c2e005430286190ed21cec006840f02be3f440d690cf04ca040a006c6170c0a18643b887350586284c50289ef030612f412f8f3109fa27844d5844909b6025c85a80bd029a3f3c00681b30ccd0b0e30c87690e961cec30b859b1fa21d0c0d68307216a0b0c16e89a50b86268a215c617002a181415d86190ed21cec4df8fd1035a0a1a1f1c3690cc504b6096845908550bae3ae915b1e5d057e00a86050c321da4369840f07c61d1c17589aa82770a1c09d81988207362c3b386c90ed21b4c302859b02be163c19881031fb62692060c4c12201027600a86050c321dcc376876f061a027400a88ed018225aa2bbc57712cd1bf657785c3159d16e62dc8aee85d71bf4175885f14c51d1e44d8fdb115d1d0e2cd8c6d0a1a3e7c380c1ad069a1c0238cc4c50eed1c2e17282e312211b7e2cf872882df24f40c189628143200c0b780a10be2003a341c6df11ba22e458440e78be6039a335c2dd0d0515a63f185688af31f8c2bc462389b6188a0c7c025031d11a6234844797f6111a2afcbfb0ea511ce28d855e85a700ac16943178bee0c5a19bc473066d175e056866a817f175c05f418f8036063a383c1711bd50b6684382d882df307c0b74679a10e19e2332c665050d1c062c890e121bd1b7e49b886f0306257a363c2e714b5) (ReplayFast.packedGroup 6 0x78c4f243199fda0c62031c98f12ee269403189f2863306a40068317803e0dd41b1865e8403080489f805a84033d441004237a1060c8c16a42018352185c00a804d1e52003400f905109ea09a425291010ade16ec29c41a988d6003209ec5ff1b8e186c3b4853720de102207dca512201013623a831904020a1409e8317081a10bc3bd87250b5a099409e8317081a10bc3bd87250c66196c86680fb0d860bdc1478237119e01340d445ad925e2b74573880b11690d2626484b284030c6423a8201003e1254206813d069217e44748ab716da1a6c579434992ca1d843bd873506920a3432e8aa9115241fc5584349925e22d4573907f15d9080623a828504e62a0418581150576080218cc475069210bc09e82850b5a007c37e8318869311d414283490b5914de4be85ab13c111d623a866108ea14dc0064475850a003423a83498be209cc138801f0ca614ec31c834881f7235c5ac80fb15411986362873d04d22cf232ec8750cba24922d6c30b057609742378a811a8d14de00f82690e7a2cf424a845484030804661447594a217fc00a86c50cc1092623a85990491147605890aa87930a140a681ae84670d0428e40df8c0608ca053c0df014d01fe03f807b015a02e41e4435f8b5a1cac29b4007800e21da0f5c67906be07aa1e9c2e507a51cae82185888a3b067428e412f899e04bc0a4437396ae041c54f436197f61a1c1b9836107aa00ba38fc71f137d0536234814d088e09fc282471f936e26f42ea89b8852726944d4829313450a2e575892d051622ca385c60504ce3f0a380caeb05c2258a37ec0dd0afe1de236ec98114121ca448246c39552249440588a8830b27cc50889e5142e27fc1ab85a70309182e00a86fd15b1143e4d889af0b6a26b218cc60b143e286c4ce89b3140627dc510850f04ce11b42fd83188d6f169c5984657915e08a4456460d801e1cba305c60d1552182c55c460d8c1a183c5b844d189a244520f5c5b110ba3cbc33c918f03d6195c16246af982a319c000468b98b62e622c8cb3b18de2ea408e8cac83cf079c2c84689a0b243e425946638306198a33aca9b09862a42331c1791225197634d895c8c972eb408e8cb08c0f32845cd416d9efe3da40b682d6846f2bcc4748ab7046e2db20cdc09706be12a20c4cf2d0e89049e093819b023a06222f4cd2b178633340198d148b8b2f146b583b71ae116e664c84ff999e046c68b4009823e0022205cc91177e048468942358a0613fc20584b0823f047c11a8b9a89cb2f1468b812119310eae1d584e487c725042f4894287570eac5df83b31acd0eae1dc83ab178105ae256816a86fb0df41f145b38846418c210458f87720eec6b44587818a417a22bcb6316c10e4639686b90b6a115a1c6c391071a359c1da8d6c872335bc1c88d708a7b312c6b883ff1ad5054e0a982f71d0a2b02277cbd707762f6c5e8445188a2169c2d48a4a89132f146b883b11add114652c85ab1659105e54282ef05e629da0d4cae7035229821e1c70b0d110e461d48d6a871b0ebc1d58d68870f09343034221876e2f1202cc0590c95069e0d3822083430a1c0dc872e827b04f40d0892e85e314c42c342d1882e053a154cf53037617c4889411f8786048408f8c5c833312245d241039112040c44841279946467c64d40df8b36166450940a580560e1204ec09d089611444f3409d941611344ef401f803e049c4308ce2803f049c00f82b9013a136c052849d09de3d1c8a191051cb20522052cbfb014a066204ec127003e0ae404e84ef09aa0a1c06f8f10813b049c00f849d09b2191415c863b0332171429e832e803f049c00f84a31026135427784a10332053c2e290e5014a087200fc12709420aa404e81270942007c1548125050a128c26c8f110566162c8728417082a16e433a42a9824e1284251864709b2007c154844705e214cc7e242a9824e128426c84a302923c4432382b321ca165c1e88049070e3afc1548ec721850aa625084d905520d3402b858b1efe0a142ee865d071a17fc34586188503136426d837e846b2ec45d2420185022242093c2010722163c0db82d11d7e135c09382b900ae12142d9819d0b2e08d22c7c127072200b400d858e8bfb16dc4c04391872217722c8c8c3117a113c45f439184021644093801f05a2012c32784870572198c02b85b30b2e09fc0e085b1072208d62fe82350c321da439d81930d6d1a8657888e7156a01a45b545918402049c1598803022a0b442c882b90cc6015c1a685b3050a197486c86a08cbb17c42f6917f0ab2197478c46a1871a1a8435786188d43165c345c7690e761a2c6628843142d1a2e5078a130b6a2842331c2d10402049c1b4837d0b1e14cc2d9c1270572080425184871e41164615c858b06fa14c41b4858e88671b742198ea4891333741db8cd4807300e467042d187a2080211ac3150b2208d20f3c68b11c61134463412785a2049c244913f1b7a079a244c20105a2049c244804b09a2450c141846b0cc6029479083690b6511ae42e846a8ceb03a42ee44898402049c268848885a30b4414341278946049c10042d184020b447b5821b09dd0b460dd86750b0a0b44251468b8896114446644898f42122233ac67509de19d419784a28ceb080410d86750f723dac25146758402086c0dd858b0c8a3f12334c5a502150cbe15c8645065d))) (q (q (ReplayFast.packedGroup 6 0xb1e1d183a1016a31d2111cf3d1ce6088a162c57d0c550afe4be824d14250a9e4478877049a21f2057c4c3015d03263578c170752032467480c9183231aa149ca210b6e287a146c4ef1af909de1f88276851715bc2d28599130109de23b82c5099a3bbc25841a58bf2069212bc5a10b52260a10ec887110a222c43f888106a6095c1fc42019b6e0a9c21041eb8de20d6a0f0c09506de12a200bc017004e0e1488d409389b6024c82040f9801a018e00a804f00c601040f580f9025313543238ec719c503e6031804103d6007c02781e10abe13641b0827f0252045c07c41e180c601040d68dc70ed21cec7e881e083d7018c027851f2122018c28f873d008206b481e8dc70a1a1da439d8529069a0f440f040638c2e013c03181ab003e127c26d8bfb06d5018e027801f00c6191c22e8f4b09ba3f540278623009b013417b81b1933616dc4cc40638c2e004c027840f1b8e1da4369806303620c4c25e86be80c7013c2078dc70ed21b4c03187690bfa065c351867a832f12f4063c5b7141101962388fea80ab17bc745404f801a005402785ff1b8e1da439d80c71fa23e7c0d6834d00aa135c2334055809e01940638dc70ed21cec7e881ad0b6216dc02a8f511b8e1da42cd85f90d4e1d948a089b080ab0154063c065009e065c42e801f0b620d0c063842708320dbc0f583252209031e42e826f003e116c22f8301231e031a0cbc04f00ca24140d582011b8e1dc439a8767032e087457488b120fe2b8a10ec2e10519065e0cb8dc70ed226bc1f68a1c840306ac6e38aad0ee21cd4453907f154906ae3238d9680cb06ac0328e5283572604032c01f00ca147c5338dc70ed217e41738729184206ac2db89f5092a282a0d5cdc70ed2147c53385f90dba019428f8a67003e12546e3876905ce30844f94065920a01562db8906809f147c032821d001a08440d681ab0c5e145c318851f003e0e9c032804f0bfe371c6ce87690ee21784286873b0e6a20d459f8a930a522cdc6c484e105f20bec27b84f900aa123a0d5c51f042206b40278201035636e2100c51f168d06ae10881ad207e00f2032c015042206b402785ff1b8e3fc43b885e10bc6143439a890500ca0804813825f09c205ec46c40659b8e1d9c39385ff155a23845b38065020e18fc248404f809e0874006801f092a013c10881ad168e17fc6ce85e10a1a2cbc4a681ab1195013e006801504ee181400f85a7042206b47f886190bc614343b4873b0a520d5c1458db9052612543b386c90c0a25541708ad904de1a9c10a82d505d2013c1474293803e12543638954851712543af4277803e08440d685a70bfe371c7f887690a1a1cec294849506ae2a72108cfed042108fe2638db8843b15c44f3421180820032103c719086221b20ffc23f09861314487416b895605aa07ac01b07a9028628d80a080fb01f407a41cb90ba1aaa0d5c4c50421061616e81ca827b036448f410b89ae175a081c1ff1d11037e2b983d880ab036402a404d935e16dc4d84041802a007c02680df04b201042db81028083013406f8041003e09640f040419ea2007c12c805b1b8e1da439d913f0082210c2db88d5021645f454a8ad100d22ce2085cadb153e0dcc17b870a80833d4400f82590bfe016c30584d50c8e371c3b486d3227e01041428f11029209941388091024643942a6821d22c60ba47ea82c709ba18c47a590350309037e02d804d168e44fc09e8f5101be200c08585b700b62d1c09e803d0a224402085cdc70ed21d2c2fb83cb220211c4265870107120f940d58f23021613844ad914115c9042e7ea82bf0515037e5a380df0b6e251c2ff860b021615da100cb7b12d623b483f8b7283c328244f285d513e504f600f8f51092a04f20d5cabb11da2bd40348b72827b016c5a380df1b8e1da42ff85b70ebe15dc1f6860a81bf371c3b4873b0bee1c2406f813d0f9e2bd48be8ada827b25ac8be8956820717fc4fa85c313cd037e4a7914115a1013689f805b1ea21a842db8ab311ca2bbc0348b68808344fc00a801f008211ac0f0804c80830104081830700b617fc09e80df05be06ac207829282070104183805b12fa04f416f82e71356103c4804041803e125402080df0632016c0d58dc70ece1b243b4873b0bfe1cf410086a302063fc429485e306ae263c44189a513d610dc66f42018986429a081c05b0356371c3b387270ed21c4439d85ff0e7a04f4351820702060d5c7a889a48207185c7f984070bc211247a584dd0206170c4c78ddd13d506ae6e387690bfe1b1409e86a506da170c47c40df92ea16344bb404180b625f402d8041153623445a980691ea22b5a020c05b0082130c33a88c9166a01a47a886fe8083007c2358dc70ed206ac026805b22020b7c7a8865714f62b84083846d01be13741008040809b185c7a8804c80c30d5c294404189aa371c3b486d300b60a1478881490be601047bf811f1136229403088ae8357016c39e41a9818a1b3a050c2770355016e0d480a10352307c18b805a83533d440d4420187b63d2a0ecc5bb13c506a67f681a903b2003400f86fd0509076630b820108d200540ec913f06463ef41af432388ae0c8c528839122010c8e261831993ca16dc4f341d98c2e3ef41af8319040211a400a853b0c720a1430b8dc70ed21b4c031826514a207640a481230a1e0b7c88082cb0986) (ReplayFast.packedGroup 6 0x2cc2b1909303860264341412d9992046c64841178c52045a093c001190600e463e41178b720ad400441158b96150c50c40b3813202ca019c2c106ba159401940f398fe046c65c40b381e6019c31486211df6320424d806d00d60b1c05980b1003600641c681d70226001c15882751bca0bea079c1c32315038663e811b196d03160b7817b063e2c2a054c57d22250206531817d148501ee03d8081083d026e0418db880cb06b4877405986e2111a024c3ff1b560b02019c3a9039d002608a8117003202c46da4007803e0aec00386110012317c019814d0a2615f4024827f013617d431b80e1029101262be81368067007c15d800918be001c0198629009218a462f861100b2012c03281c11d82067c2ac4059a2da17bc313809a80930a14231880304e245fc19d802f00920712019c01f0576002462f8007006609fc0548059093a184426a82eb0ab2146c28c801f025a02f40c480c50322156a02cc49d003e0c2c15d80070c2200cc13f8f9b01520434004864309aa026c079868100b2262409240598bde1354308805901921bbc75d4059803e061c1858058815f086c12e4033803e0aec0038611050a17cc2f880a922fe057c0578009003e0aec7a88285015212748768291006504962e2858f17860ed45df4033893a13c41428273022a02647a88139003e04944c48f11006610542f483b50441049624e84f1022a04e40bb8989006734a45df8cc90066344a057c009003e0aec0038f51050a02a4313917f07160a440578da10af6275c43f898b136a27341c38972815f007c7a88187050a09cc08a80588153007c7664009803e0aec00386110c52189c0a8809b0bde144c28c80090152012c1c185751d7502a600f82bb0c52001c31381510136144c1e88008813709fc30881630ab2363481180c5032100260a8827f003e0aec00386111f3612740a8827f021a007c15d8627000e184404d8db7032205fc05a80c3022e051425d84d3168e2ccc00480af024e02a2057c9db13ca27844f3841b13b902a64478883110a222420d888c8137001c00f82bb0c2218a431381511b1a026c175855a801307dc004887e81371274086801f0616026c2ef8187015213248c08597015e032411a81111d76045402381250a0d02be0fb801f0bbe10d471080af02f221fa04dc10d003e026a0a8c151003e0aec31480070c220a142f985f122fe0f440afcf190ab2031460441519ea20a14139849d0be6001c00f82bb0c5245fc6db8702828b06440bf8444826f184407886db031e07540628f192099049612e8187061605ac43f8c130b2213a44a240e9818a3a72054c8b715fa2bfc57c893115f6168405440078f7e001a057c86907c6102a04ec3bb075e2f0204dc30b13120eaa02cc87f131627340bb81071991002647b898b08fe26d2003c0af003e0aec2c280070012016402580650136199a032c27f0366189c3108da10d09016600380af0012007c15d8059050a09cc08a85850cda4364142815f0502189c31d8065093a049404e846117b23374303811d043a2222032c281092e0b441bf4059803e0aec7a8828504e6045402c8f7706fe125c16a405984ba016443f4009800e02bc2c2801f05760024086827f227a18840b280e900ca03ce87680f3043e3c42032c49d00ca1182079d0ed1e2210547b240df89b21a1a004c585003e0aec2318099227a12743218f51050a09cc08a80091efa33944204099899e0c0202cc9730b0a275c4c589b5139a054412690b0800f02bc00f82bb000e0264025827f00b218847694059813209fc003804b015e161400f82bb01be06cc327805881bf007c15d804b013707040cf86270c4212140b14099815e44f40af80070cda161404c80a5022a047c04d40c98c86365a052c0190149026e44181d9110a222c44480df111d02660af8585003e0aec24b82851006049408a8461023e079c8c4823880b318841194007815e161400f82bb0c4e18841e8849d000e043413f8165013203a402c8115022e04446cb8c5480b31274086858501d2140c2cb815f003e047c02c8d97040e218c441887d11120b941aa40598b2e057c00f8059110622240ec83548133127404c8f7f172a045407983488133043443f85850ada047a003c01f015e16147a880071df6019c0368ff500d602cc0588019061204dc064818705f5001e05783d1093a007c15d86210c4e44f40038f510b0a007c6cb82850be609cc08a800907460e8406280b5003a098404d81a680130c2c1d58009028a29f2003c01f0b0a09740af8f51003e0a14139811500120e8c1d080c5016a00740f9811f0132001a004c30b00120eaa17dcc1311ed076643184c51105057e0a28151143103261c680c907bd02be17d801f0576057c31486270c420aa47a1814d0702374c0378f51227a115c1c88ea5060e11b405781d882bf007c15d862905520bec00f82bb0c4e1884314815f093a0c4c0df827f0de63ba2189c01f069a3d4422b83131d4a11b4183415fa1b219b400f849706fa0ddc282815f1ea2462416a809d1edd0c4e22b819505163a9463284c50a150c1e2db89fe85f7007c15d86290c420bec078827f02ca03c40db81bf227a03a40af849d0a0614ac1de415f892e057c230430180ce053a16ac2d510fd0bee086866d01e10be663c8baf023a32ca16ac9cf131626d44d0866b1399)) (q (ReplayFast.packedGroup 6 0x33650982b51442020c2ff8f3f0ed21cec3a58a1d014e10aa04cc2b501321f7c5108083008a284c06f85ff069a3e7c50e409989aa05444e287df1306097415a826d1442223c1428a010106363c3b4873b02c606fc0db844709a20264017811d0a62052407780e70199058e26a8a1304ae11c40c94151829a28840a8801f092a05764fa888f140211b46c787670e4e450c2ff87df1336018c0838069142612444d8805b09ba05747a24151911e02fc0a6c49b003d02fe5108907029a27d407e8f3f0ed21cec05f8a13009e020c50e80a71fa21ab40d6913f13890536510814d14423cfc060c0451306016c0db81bf0bee241c3ef876b018204744f3414d920e284c0278083228604b44e2876902f20b9439d83e713623d440d68fd1143902fe48384c5008a0054386828b017d0516500814513ea058c819878d0ed605440c18a0b1b1e05320a2c3150512280400681451441058e26e815102f2241c500902513620b7434d415194020bcc0a88a0b09c2055634e85e5217d0546179831505122804083815102be26c40aa84dd09da1954132830282bf43fc6f7825482ab05445008107051213240718315204a27d4657814505750546500890720ce1b9437386e30ed6202c6c789f5029b125c5104145827a27141798289020e314450584c901c6126c0038cc302834414185413d818a10ca09bc62b025f0ad424d8006825b020c6e3411d86ee135c19c40e783f211bc6e387690e761dac12687df05c617dc52889e72202030425d8907023a016c09780e6823b00cc02ec26d00ba0f22082c11f052e1392066ccc1176a047464540059ea2162c0db810510ba09bc14180050b123e2432784a0811f033404783ef045d043e29f8432821b016c86a40c185ce0432043c57d22e100fe01f8499112100fe087803f11ce0dc41e8403f821e236c30181270c321da43a5873b01820e9c23d80f9010e3de447681df10863f4401f81ad066a045e1fa8210810f043c46d8603022e049c30c87710e6a12540968873010e1304824412d9f3a0302093c08301f1030608788db0c06030447381271e75030602c80c0824f1cec060810f01f2020c47681271fa1030608788b3022e21cc170812d11ce013c0418395018104b608788b310e60b8408b84c111b6180c00a861b00b606ec1244127835a096208bc10f092a238a087c495110e043c24a84990b6e004c465410f889e12fc00a87330b6e138446c410d898e16ac32640f380521d5a066cf1b0be645d4151409d891202746b683b31785032e06580cd1a0d03c6224836681cb0c2c3ae8dbc81c73dfc5ca90ad0965038633b8c0881ab34e42a38d7a81a716ec2db8a168077043c01d83ff03d5033e098869e818b0ae4120801e8167020c7ea40b18b8e065c24985c68113194402d4087818a0e4a042c2ff1ef20acc89f820d065101ae242838480a718441624049a256071a022c1bb00b5010e15a80068073436c76c4033857e26fa018c1bd036a00ba002c01f05750006033800507c239fc03580b10032000408d803102263002018c00507c201ac00c8e7f0162044c0248005008a39fc05880b507c201ac00c801d0002046c01c803101a63204021812d01c2332c666808507fe00ca01cc3e105fa044c1cf80f301c214fc01c4001800a019c024804507c201ac018801d003239fc05a80b101a632041258043000231f46488c9704060ffc044803319260bf41cf853f024e044c0794033875200ca022cdcd000900ce33786f51c760ccc160835d0a7e0942002c033008a3bec6b8808300ce3bec62480490496010c64b811b028233344848005028e0cb473c89c71082060c5064033806601141598043009232042248045010e019c29e80b30092035402985cd1389014e03384491902014c0248183019e173450540d58b9a279a067c4d3215e141a059c24b00ce27a4029832d138e060c5068d9708dd021e2e98083144101260338efb190202cc1d383e1079e021c6e780371aa230f46a68d531a9e34b406c84290a8a0124160817b019e1bea059cd7900da01ac64180b10032046c0898cbc810f021c02190ee810f0114159803280a718d406a40458066010c15d8045065a18dc31a801f00ce001477d8c8107c20f3c2118053010e00dc142917f203d021e6988c2b1a5a34cc63f8d350282174c1ff894e80a700cc02182bb003e0f3c1f08efb008a0cb40338005074e014c2dc808718b230046668cbd0ba605044834087823605540008c971926320c065842922d5014e0808f7f18264054478890911e6099c63940458066010c15d8dcf050a038c6da80451cbe007c1f083cf01e245fc8af811b142a0f840048cce8067019c62180cb1df632046ac8d5500760ffc1cd8c8d010e19bc3388e3b0dea1c74019806d00d602c400c811280670e9c1f083cf1aba355c1998032808702cc02180e500ce038c19480b10736044c00c80ef00d6051c24d83bf0189010e05980671886010c693806d1b6a01146aa8c8d1df639fc1e78d591aba355c19986f6808702cc0338dcf008600dc0868db5074e039408b849b060a35646a38c431a5e356c2e9807300a5045e0598dcd1ab902ce0598117021a160401b83cf0ab5014e029822d0279045e15a80b3022e158c64090931df60024070812d0a4204dc24d8ff5071a274209bc00901c2045c640812d0a42) (ReplayFast.packedGroup 6 0x25626687e10b623d7c81884b107e20254018408d811609ec33f40318fc20144038807900ee1ebc428885b05ca13047a788590b8200c40464095899a1f842d88f5f0b6e21342708846811702542d884cd093241cc1bc810b0b6500867ae80bd03da0a8c01040518fc204ec028808b081e022c03a809709ba429408b87eb102e201c16f8e551cda0dea08bd0a5012e1374045807500e601dc08b87bd1eaa43cc36a86090d7a042440a411780ea01dc0b787e8812f022c04b8077022e04ac67c814b102e060c3ce414b80ee04ac08b814b214a0c2c40382f71a89052e045812b00ee045c67c814b05de06120a5c7f70fd6060c3cc412b811601d403b812b0fee1fac3f48f550da61b941e28798825704ac41085b7103904ae0458097025601d403b82df05921b4c37286d50e9e1af436c8177029605fa0c2c07500ee0b7c16486d50d7a01cc084809882ff01cc03b885b021220aa0bbc4f3063a05c641781638b6e20aa0a5c07900ee167c09fc5950bb218ca095c13f214a04aa09fc2f31cf504ae40382ef1009045e045818481531844822409780ea01cc03b882913521fdc7aa86d50d7a04244284091856a3042045c08b099e0244098814a81230244045869f00e243ac2d88da10256088c04b84af07e2068430f8227033a1aa204bc07900e6311c31f863d015216dc04b882e815301d403b881d21e620aa04bc2ef104102460458091099e052a048c18f0311023605487d0811705dc04b84cf0312064c09f882f1072022c4eb844b02e20ba417982ef102a3504410408b82ee062404b84cf032604fc417807500ee045c0bb8189012e133c0c9813f0116024403882d310b6058c2e084770fa212dc2c0808c82e3025c26781930116024403a807900ee33d46758cf3048e061c2b4844302e219ca09fc4cf0122025c03a807900ee06440bf8197027e33d46758cf3048e3cf434480c321c504fe227813e832f025c0cb844f05de20620cbc07500ee33ac10b820f1ec633bc2e58cf10c4a33da0c9c3270a3a44320bfc17f10490646267807105a645140b1847720e2072a0bbc1890262025c0bb817f105e208403a80771eaa1b5436c87130f22071c0c88f0d1095064604b8176831f05dc03a8077026205fc417811790423d541778116831321342db8850830f12fc03a807900e601dc0bf882f10b620842ce8f5508061c5436b417f80ea01e40398077057a1c3c36085b7103a3d544154177907204fe2db8834811b4194193833d2095014609d864309aa05fc0288ec70936010c14340518c8636840398077011a0abc0289065083a12b461b8d3f17fe123442585b7108d02363218da1059e01e4039808d0936125c1bf81771899023604681310c8636841679037025612b479e8d3f1082125c21d906500e60fcc1a590610fa2061c09f852700e6123431f8c44827f209c422881b1066212c41d8357098604fa0c3cc2d0a8e313a0bfc49b02fd061688386d103e905fe87684d50c86010c14382830bda18ac29786ef1dfd05ee1d685dc82df1f9430490f2827704ec0a687e082771f843a0813b018a05ae2dd87d082772144410813b214a205209dc07500ee099c17b82cd022f1b643c88e5b1095044626084bf0f4d0206011802b0c1a044202fca170b6e02ca02ec2dd134900ce13781e48027018c019812d0ed21cec0418117002616a40fc805c8067004c08b81f90c2e0aec09d40138026020447a80810b5223fc0c288f28027045c04081f90a3e185c02f8033002623e208bc11700c7450c031411781f2020408b82e311ea185c07c811705c6192416f80830a3e1c7c129899e822f020c058809b8b524402040c139009e16a404082e7010606b48808139098244fc8c489bd025a1dcc3768d730131020609c804f01060b9c2d48db90982371c3b4873b1fa22822019c117035a00cc02785a70106020404d82e7047d026e01988ff022e06b42d38517009e020c25f85d501360f0c3ac8615035d020608b81ad0066013c04185a70a2e020448989170bfe12fc2ea86150c3606bc1e14081809e169c08b81ad098e026c0d182e5025a1dc439a889320fe179a019c3f509c6252c0b589151486020401983f50bee0c84372873d0ea105ae2d583f51296138c59e41658d160be20b1c02f04f645d2068c0d101ae2ed20aecdbf00ae054608f8e26828b104c23040ef81de2194449817d113103be33182c31219037e5fd80de81cf17e471a40cd8b4e1cec1ab82a48183168404c40498306012204cc099138a02cc066899a8133026409e8a20816702648528a20813302645058a0109c2030409680b30ece1dc41748d910e6a039c4e28fc9223a26c40f8890681cf450c060ca01133603bc073801f00c6284c00a80590bfe030430c40ef8132282c37089c481cf057430b80ee81330264073403b875200ea035c33f00d5042617181088247146c2ae40a98a2602a207ac02501e904762d183ea8213169410440bf8c1e042204cc88f0132429405f40ef817e223a04cc09902a2271444781451bea266a04cc09901cf266c0a889c5019b051444740998132260c26a8151138a0ad4510812d0ed21b4c3a580cd0c5a287407390bb1361039e171838f05de078c5cf84dd2212048c0e484b4819b020c0a889c513060b8c145910081330ad45108045056a2884041809913ea284c066858d13cd)))) (q (q (ReplayFast.packedGroup 6 0x403401b8399072e0f1c5de8d65085a0f048ae8d611bb20fcc01a8d43233a358a001c5dd1bea0ad400183d10941000e00d8019000a18540018df505363fbc762401b8032001400e801b1dca008c00e401b8036008e15a858a8037012c30a826d068202042b0801b005d007600c8005000609b4141829b0ab50066136828504da00640018df5053e3e6c00d801d036601d4119401d8096008a00cc003214a37d414f826d003201442fa40198a5a0432005c0ef00261a0a001cfed00160ad400c8615000614cc00582b50032185417882990cda00142508487094618ec281801c8033007c0058019056a009425081b70a5a012c1368369004e0ac47d880b90c9e056a013c1b704da0c3c32785f4804b006400582b50005008e0358eba8007000c178866d02a10066025826d00323b4c00c800b000a008c02582b50382162c09140238016006400d804b0cda09b40d9868504da01d401182e9056a128c2ba8dcb00ed008e15a84a3066e16c4002826d22f2074c07085750a06152c00ec501051a18fc04e401b8096007c01283e9038216c422c4019800a14b42988556801719b45cb8e26800b007400d8029000a0cec808826d003e17ac0258026800b0cec002901104da007c0118019001643640d482b1055a154c15a8263094100a600e833b202209b40168d7f005100b62f7801d1da236dc69f84b88037007419d801b0a360e82014c00b0186044a00dc029004a006c19d901104da0adc1c286511dca0ad425040058676404400f8031000a03cc0164005800a0cec23983a0800b429400240318676429442e866d202209b400f80311e5e0b6c14190ef03de03d414b806f01ee05741194031a14a0cec80881ed003e00b400c833b003e43bc0f7821300e202941c184d7040100b642e826d0cfa009e0ee90ee803b00c4016826d004e00741a386130df21282018c06d056a015c002803100da0a5415a90110742128425180550ab1015e018801f03520e72018c39d018601b415a90110942128c01880550a9d00c603682b509420e7421280bb1fea0e84765901104da007c14482b10aa215540e881250c9e01d4076825b00ae0664176804700560584018811f054e08f40758c8a80ef015c0828e2680db3b2c03b806d016a0e7203bc3a10b0640441368dbf0a92154413c82ab1df2366203ac00f0c9d01ce4cb89fd140e041c34e84e10bca1902038c215200d014624284a0806303440658c26805701c403a8051106a00ac3b487110062022c41e402b810e00aa018c711006201c403a8051106a169c03c8073092a20c41a98401089a216a018c07100ea014441a85a7005600c400a807900e6004c42687f90baa12fc41e8dc70ed21a443888f27080a1ea41a680de80a301c40158031062a0144006407580e200ac0188315001a014442d802b00620c54006807500ee04b43b486d31eaa207403986bb02121fe404680cf0f5102360158031062a003403a8077025a1da43698f55103a09d439d80710b420054356883d08e216ec3e886150bea14242918089869a0f42038c02b00620c54006807110aa04b43b486bb02fe01143fc40718b6e00ac0188315001a17043e88859025a1da4369808d04ea3e24015807108f211dc0444031805600c4043c61d0bfe00aa018c7c10ed21d2c01880870431022e03c80730b4e3d62043c7690056021c022805b04de06b40db808b10a21ffc01585f710b6103c36f87ae81171ffc01585f700ee13d441c80a303d21eba043c82100561da404386bb00e601dc022913f035a1ffc16f820b0b3e216a043c02b008a1b4c410808b010e1f92045c07500ee0b7c16582671029021e03a80771e3d0146096874d1e5500ae09d87c1010e00ac028879902f20b943f0807500e6022c3fb84970fde1fcc26280fd08da12043498142811700ac0288799010e3c9c34c873920fe1fca028c08700a205e43cb4051810e0b943f0807500e6014479381430f9a131404540518d2e1bac02887b720ce021a028c08705ca00ac3f08051027601d403980770c260264126810904ba1af4374831b05d20ad41368ced055a4414785408b892e1f22043c0510f5216dc3d7402b8116216c015808b0276021c046c07500ee20847aa882e810f022c36a874f1e5617043e887e1010e2162045c02b00a2022c04685b70f51023603a8077011a3c9c34786c10b6e3d5440e408d8276058a045c5b7027600ac3f0805100ea01dc3d4881d105621347aa86d50e26126c418808b019220d2045c07900e6131c79a402b805600c62db87d4805700c4015885b011620e43f0808d00a201e403b87af10a20b9426384c91e9e31c442c408d8c862142045c0510222022c3d7807900ee0b9479386950d321d3c09f408b8b3a20e2018c13b02e100ae09d87c10fc2133402885b11ebe00ac23c847708e200c405885b7109a211c27080968057025404587e1027601c403a807300520064015827d026a0b643908f69011e0242045c09509ba1f842668daf0b623d7c09d8071017a02c40788031011619e4383808d02d503c626683f106ca04cc13b40bd80a201e403b80970f5e214442d83cd00620b940be86991e9e1ce442c80f109f5025e2db87a9109a0b940be8096812b1f8426680510b623d7c81884b107e200c404a85b70f522134172817d0982025e79386990d2e1ce4375824509f5) (q (ReplayFast.packedGroup 6 0x27ea008c02b092a00540088017036e016a00bc09900161aca009c1bf00b5004604c83070132002c35980991b8e1da43238e2700b600441448069020e1a9c26480e30e36165c2978cc704fe19ec66386e31f3a027c11b806f0d8a302c6608205004900466e387690dc6389c27a8a51000a263c4c6880b14d223c47ce8566800b026400280d2801f240c82888f8801703e4008800b0b4e020c09687690e76004c10881ad011214a2005c06301f209b4008812d006e1d9c6c887690e76002c009801b0ae2005c00e8b008017003409687690e7609d4009800b003616842b88211035a3e8429286150a12003c0d98664803b2cdc59f81c7159d006e0098b4f024e371c3b4873b002600747e8401181f2004c041851f168e04b43b4873b0022450c00d8525003b06b4108401b8036004c28689e4803704b43b4873b0106185c03280608023004400989da8023004400d800b18d22cac010401b8036450c02e89b8803709b4008800b001e004c01a812d0ed21d2c39d80830bee06943a889ed00820b4c4f988431fa20fec0d68f2300fe077c22b80a102e500460098035025a1da439d80830bee08440d68fd100221d7c3a840118026084400d8083025a1da439d81ad1fa218c4008401b8106004c01a812d0ed21cec10881ad0a4a14247b9800b037206cc02f86150cc9004e009802b001616c400d845d084d006e00580f9010604b43b4873b04da00ac28a8013002e185c00d91430bee02c4013801c803714540cd849e802703e4136812d0ed21cec0418013002f398c7e8401381f2004c015800b025a1d9c6c88057002e006c013c0f9010a002c30b86490685006e26681e1005e19e421e9030802f002c07c812d0ed200ac7bb85150ee61bb42d885f700361a9c2d7801d0c5a24146108016803b16bc3b986ed0ed61da428f864d01ce0e941ca896b04562bd200dc02b0a2a122a00bc8d315b208ac582401380561454005812d0ed21cec04185b10a3e31a41128017035a3f443cf881f109e0d448a1882c80232b644aa83ed16c9002e03180f9025a1dcc376876f061a002c00984f100220fd401583a7024e38a4013806b00ea389c04c8d83049a16fc2de824f08a6011c38b87bb0035002e035851f0bee00ac00584f101f204b43b481a512ea1454058806c801725c4005803d024e01ac6e382ef0ee61bb418d804f003a0042027d09b14c90076035803d05de049c6e387730dda0c6c015851512ee147c11883e701ae3f5421c815909ba1d9c3b4873b0bfe030422e8841220218d40498017084e1fb4017818b0bfa29c44218331069e0d6413587fd003900f6013896e802303e401b812d0ee61bb43b7830d0ed2049c1368011137203344db4011824e026401583a7002225d46c180ab1ae610b406c8453047a055c38b87c50035004601380cd12ee2a24055400b801600dc00888f50022009c477804f00ea23ca008c04f025a1da4013803d00e2004426289a500eb04b43b986ed05de02ac0594071809e01c4262897680e304b43b4806b0a3e17dc036ca670ea100f60968769004e26e4262803d14520fb4524403d810601ac04d400b809e020c013806b0a3e004c52089a900160f9a013c0f90106147c035802714ce4402013c027081e02c403680f9025a1da439d80830422176c01e4027a176009a036c5150055009e01b804f025a1da401380710b5201b44dc86c5002101c60278083025a1da4035851f03fe01c41148895121e07f4526407188a24402013c027009e04b43b486e300df389c47784df12ed009e278804f01660fd4027802700560e9c09687730dda1dbc1868083137202ac6c18d73047a10b406c845302ae1c5c3e3801a804f01ac0278275050616a409687691842013c2db85bb00be185409687730dda09d449d802705d202aa036c06b08f6013c09687690d8a448a035c06b01f204b43b4826d01061cec14281ad1fa21ae2035d0bb0e0901862d3806080b301144bf4041803e126c0d5812900820a4a010c4cf026207c40e58579004213ac873822e80af06cc368405580b200aa00cd027023a10e41188018806b168435b4019897e409c12f803502b20062029c0011a11014671389890319012e3088643026d011e17a8174800f000c0034037892a00aa01ac0db030213f2018c2dd230d00b60bc880b0e46419a011c2f30d961b943c58dd719be02fc18d90330476035c27380228057007c001800c802f134c00b845d00f500a606a85430a8234da002c5130c2a001413682b6800b122c022805b0056000c00282b30afe414406e81b704da144c30a812d0ed2020c2fb8029077a199405680b7032a36d42a787510f62047c2db847c8057000c8288a50805309b47c4800309aa05243c980f70ca20d142204027a13e1ac2012c5f70ea1008e0158e10803b00ac709401b80561cda00cc02b1bfd001677285130afe00648ae801b220e14d431a80530c7200140419051003a07442209065004e008c01282a10505009e0238b4500fa0522012c6350655008e23780af1a9234ec6a58c3b07fa164c5a8401d8afe144c77287bf0c2a09e476283970ca1006e13a828280330d8c3df83750cb20a0a002c0050afe185480683c70afe3594289855920a241941e0857f1ac64144289915d0a6a35846ec863507ee350c0298b50800b144c02d857f20a20e9c28f86150ab2) (ReplayFast.packedGroup 5 0x5c4f681fb131d005e002812f0005004e0008ba0802304f4002400d8ab600a401e803713fa041c66e8cbf022a32ea001c005214a0014008800d021e007401780031c4e004c07283111bda05a403986110b0218ac31b84b30bde02a2009c005018a01ca008c02f004d003601f802f001a3554002802f004a2edc00180990032458423081451aae104400981db1ab9003601f802f004a2edc011801f000605ec00b80111aae35646ae800d087e09cc08c8050803300bc0128bb7003e356400c8d571e3203a41df401d800a0074121832f0282007201fc01f00460c2a00ec01d1c4d00f646f84e113f900760178053003900be00282e9005e1914195403793fa1384555402f805e00d68528004805f44144c44003800a126c01780350006008c4c4402f805e00d60a68004805f0014001802f0616126c011402f8006009a015c49b0009000e002849b0005009e713828302ce0e6a012c0070905008e00280432209008608f81650b22174c04c401d9a122edc0908c8c80371384179815480330ec42ee4017876e177200ac3bb0bb9004e1d985dc80230ee42ee400f8ae61772006c3c70399002e17986e500460c72002c293002e011400b800b000a13c4006801107ea103c04c802b001e16d44824011800a004425e800d001613c420788ef11f216ac59e82e301fe23f2008c00b000a13c4207802b002e016c0db800b10ba004c00688fb09960dc419c400d851600142ff879b001a005c173802b20a2043c02c400d801a0b9417387b312ea3cfc3b887350ede0c3400280151c4e006404c400d800a130459e400b80160034022805504d200ac28a800509e2015422a8015008a03ea005c00d0056002c4d58005007e27ec1a88069137e450c4ca400d800a002c006801b135627bc00882dd01fe27ea008c00509e202c4008401b800a13c40588045003a25bc00d801d000a2694022896f001a0b8c07f89a6803b00340228005003a0b7416f897701fe25e200ec5ff008a001427880b1002a0a2c30d401b80362cf2006c00b0272003413482e1008a26aa006c00509e202c4005800d1356011459e896f0037169404c400d8132001427880b1001a00460538b3c801b001400684f101622cf42d1801120a200aa006c00509e202c4005800d141e01642ff8668801b0014300856b001a1a32008c00b13c20114528400d814e01141454005802200340028016802300ac005809900222814022897b0b4a007400d88ff08aa0b9c59e401b813200440058a05008a25ec2d2805501622cf416f801a803b25ec2d2851501622cf417382df11fe006e20789a88023389c015800b0022011402089010d6a))) (q (q (ReplayFast.packedGroup 4 0x8c01f8025002e01145d98d53016227b400a8026805b314408d878e801702640058023005600d4016801b800e01044f6898f003627aa016c0c7060e20442db81b105e600da005c017000e002c020802f006a01344088042801700c44d48035000e0b744f680b113261f2c4fc8267005a3dc4371800a806300c40038035009229dc00d8ad48093001c02489ea8063060c3988007016200d401c809900a617ec0c189a705ba00c42e78d16804f060c14e8f388007009c001401f803e000a02bc035007d01560208977049a0262025c9f900860f4c47e400580960012008c0110b0d014e008815280a300440b6404f8022462a023c01121b501160088416808700444dd4041802226e201ec01111e900e6008830a806f00444e1403380220972017c0111379009e3148004803f189c002401d802200e200cc01911f500360068027003e0074713400d8022003401380351312325c5e18e270242345200fc011001a00d44c4400d801a004401a826f02da0594713400d80223d4400f803504de05b4011800d1c4d009e00880350616436c01380299cea3d42013c0111c4e00d4185826f02da059200fc011006a00ca006c0050936000c31483cf1cea373c182800d19b6347c08d8ca4803b000468a4007800a12640038002803300444dc89eb006a) (ReplayFast.packedGroup 3 0x740088591004217442328253009600b447f4013806a0ba402682f304de0b5c09888f0801b00d4007800d05e606c2007c0350072011c014400d804a026400584ff07ba172400640098c96046c09080128003001c0058009055200d404c89ef0002008c015801a8003001c020898f05e600e44d2800102be27aa000c007008204840c18001178a27b4015800e8013005c0038019008227b40c1803300aa005401a802700ce00241ee83d7079e053c0a38c1d1a0633f467f84a71a0a00ea00cc0070031009e0038055006601044f68183006a009c13780510b21009e0038055006600d4022803919f500560038041006a)) (q (ReplayFast.packedGroup 2 0xf40f88007000a002c0008035009a005c058802f005a010a002c03500123dfc0819015009a002c00080fd013200d40048f7f020640540808005099e0522002c03511e223cc3048267051e1b3437385bb21fe240c002804e8013001c04c800b000203f42fd8035001a047c00f80170162004c0048039008e) (ReplayFast.packedGroup 1 0x31c4e002c00080fd000a001c01a8047003a003c0818039007a004402b8021003e00ac1298464800f0014005800101fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24794 : (runProg 6 (evenMask 217) (s24794,get4 s24794 0) p24794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h55 h63 h64 h74 h76 h80 h84 h90 h94 h107 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24794 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4244 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1082,(R (R (R (R Z5162 u20 20) u84 84) u107 107) u120 120),Z1082,Z1082⟩,⟨Z1947,Z6908,Z1947,Z1947⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5429,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2159 u44 44),(R (R Z7108 u28 28) u74 74),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3422⟩,⟨⟨Z493,(R (R Z4915 u20 20) u84 84),Z493,Z493⟩,⟨Z1581,(R Z5604 u117 117),Z1581,Z1581⟩,⟨(R u108 Z2486 108),(R Z7438 u80 80),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3649⟩,⟨⟨Z776,(R (R (R Z5069 u20 20) u84 84) u117 117),Z776,Z776⟩,⟨Z1760,(R (R Z5857 u117 117) u120 120),Z1760,Z1760⟩,Z2700,Z3877⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4411 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1123 u94 94),(R (R (R Z5190 u20 20) u84 84) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1975,(R Z6938 u80 80),Z1975,Z1975⟩,(R u108 Z3107 108)⟩,⟨⟨(R u7 Z304 7),(R Z4799 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1378,Z5471,Z1378,Z1378⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),(R Z7156 u74 74),(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,Z3477⟩,⟨⟨Z557,Z4953,Z557,Z557⟩,⟨(R (R Z1632 u28 28) u64 64),Z5696,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2576,(R Z7481 u80 80),Z2576,Z2576⟩,Z3708⟩,⟨⟨(R u65 Z849 65),(R (R Z5103 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1815 u107 107),Z6755,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u62 Z2783 62),(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4580 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1161 71),Z5240,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z6990,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z330 71),(R (R Z4845 u76 76) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1461,(R Z5512 u107 107),Z1461,Z1461⟩,⟨(R u62 Z2364 62),Z7246,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3546⟩,⟨⟨Z663,Z4992,Z663,Z663⟩,⟨(R u65 Z1695 65),(R Z5735 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u55 Z2619 55),(R Z7646 u28 28),(R u55 Z2619 55),(R u55 Z2619 55)⟩,Z3782⟩,⟨⟨(R Z913 u84 84),(R (R Z5122 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 Z1846 108),Z6849,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u63 (R u55 Z2836 55) 63),(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨Z163,(R Z4724 u120 120),Z163,Z163⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5283 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2077 u120 120),(R Z7055 u74 74),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3352⟩,⟨⟨(R u71 Z364 71),(R (R Z4885 u76 76) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 Z1510 62),(R Z5553 u107 107),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2407 63),(R Z7295 u80 80),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3613⟩,⟨⟨(R u7 Z722 7),(R Z5038 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1740,(R Z5779 u117 117),Z1740,Z1740⟩,⟨(R Z2665 u119 119),(R Z7746 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3833⟩,⟨⟨Z1030,(R (R Z5142 u20 20) u84 84),Z1030,Z1030⟩,⟨(R u108 Z1864 108),(R (R Z6886 u74 74) u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u57 Z2945 57),(R (R Z4183 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4328,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1100,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1100,Z1100⟩,⟨Z1951,Z6912,Z1951,Z1951⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z270,(R (R (R Z4762 u20 20) u76 76) u84 84),Z270,Z270⟩,⟨Z1341,Z5438,Z1341,Z1341⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z7123 u74 74),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,Z3441⟩,⟨⟨Z512,(R (R Z4919 u20 20) u84 84),Z512,Z512⟩,⟨Z1600,Z5632,Z1600,Z1600⟩,⟨Z2507,(R (R Z7444 u28 28) u80 80),Z2507,Z2507⟩,Z3665⟩,⟨⟨Z783,(R (R Z5089 u20 20) u84 84),Z783,Z783⟩,⟨Z1764,(R Z6029 u74 74),Z1764,Z1764⟩,(R (R Z2717 u84 84) u120 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4443,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,Z5222,Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z6957,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u7 Z315 7),(R Z4811 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1387,(R Z5479 u107 107),Z1387,Z1387⟩,⟨(R u109 Z2332 109),(R Z7173 u80 80),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3501⟩,⟨⟨Z626,Z4967,Z626,Z626⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5705 u120 120),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2586,Z7531,Z2586,Z2586⟩,Z3719⟩,⟨⟨(R u65 Z856 65),(R (R Z5108 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,(R Z6782 u80 80),Z1819,Z1819⟩,(R u62 Z2790 62),(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4608 u107 107) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1172 71),(R Z5244 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,Z7004,Z2030,Z2030⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z334,(R Z4853 u76 76),Z334,Z334⟩,⟨(R Z1471 u61 61),(R Z5518 u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7257,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3572⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),Z5005,(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨(R u65 Z1703 65),Z5741,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,(R Z7689 u28 28),Z2642,Z2642⟩,Z3801⟩,⟨⟨(R Z940 u20 20),(R (R Z5127 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1850,Z6857,Z1850,Z1850⟩,(R u55 Z2884 55),(R (R Z4151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4739 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 Z1250 57),(R Z5300 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2082 u120 120),(R Z7061 u74 74),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3359⟩,⟨⟨Z387,(R Z4892 u76 76),Z387,Z387⟩,⟨Z1553,(R Z5568 u117 117),Z1553,Z1553⟩,⟨(R Z2423 u45 45),(R Z7302 u80 80),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3617⟩,⟨⟨(R u71 Z745 71),(R Z5047 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,(R (R Z5803 u107 107) u117 117),Z1746,Z1746⟩,⟨Z2669,Z7771,Z2669,Z2669⟩,Z3859⟩,⟨⟨Z1049,(R (R Z5146 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1894,(R Z6890 u74 74),Z1894,Z1894⟩,(R u121 Z2955 121),Z4199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4352,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1106,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1106,Z1106⟩,⟨Z1961,(R Z6922 u28 28),Z1961,Z1961⟩,(R u121 Z3046 121)⟩,⟨⟨Z290,(R (R (R Z4766 u20 20) u76 76) u84 84),Z290,Z290⟩,⟨Z1368,Z5458,Z1368,Z1368⟩,⟨(R Z2212 u44 44),(R Z7137 u74 74),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3452⟩,⟨⟨Z519,Z4927,Z519,Z519⟩,⟨(R Z1604 u127 127),Z5641,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2525 57),(R (R Z7451 u28 28) u80 80),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3672⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,Z6725,Z1788,Z1788⟩,(R u55 Z2732 55),Z3886⟩⟩,⟨⟨⟨Z35,(R Z4499 u117 117),Z35,Z35⟩,⟨(R u55 (R u7 Z1139 7) 55),Z5229,(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨(R u7 Z1992 7),(R Z6972 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z320 71),(R (R Z4822 u76 76) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1393,Z5492,Z1393,Z1393⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7193 u80 80),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3517⟩,⟨⟨(R u109 Z635 109),Z4979,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1659,(R Z5714 u120 120),Z1659,Z1659⟩,⟨Z2602,Z7597,Z2602,Z2602⟩,Z3759⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5112 u20 20) u84 84) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1825,(R Z6791 u80 80),Z1825,Z1825⟩,(R u126 Z2818 126),(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4663 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1203 u20 20),(R Z5264 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2047,(R Z7037 u74 74),Z2047,Z2047⟩,Z3326⟩,⟨⟨(R u7 Z339 7),(R Z4862 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1485,(R Z5539 u120 120),Z1485,Z1485⟩,⟨(R u126 Z2386 126),Z7266,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3589⟩,⟨⟨Z705,Z5010,Z705,Z705⟩,⟨Z1723,(R Z5748 u117 117),Z1723,Z1723⟩,⟨Z2649,Z7700,Z2649,Z2649⟩,Z3818⟩,⟨⟨Z958,(R (R Z5132 u20 20) u84 84),Z958,Z958⟩,⟨Z1854,Z6866,Z1854,Z1854⟩,Z2891,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,(R (R Z4747 u76 76) u117 117),Z194,Z194⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5307 u117 117) u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R (R Z7072 u28 28) u74 74) u80 80),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3380⟩,⟨⟨(R u65 Z427 65),(R (R Z4906 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1559,(R Z5574 u120 120),Z1559,Z1559⟩,⟨Z2454,(R Z7357 u28 28),Z2454,Z2454⟩,Z3632⟩,⟨⟨(R u71 Z751 71),(R (R Z5060 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1752,(R Z5809 u107 107),Z1752,Z1752⟩,⟨Z2677,Z7789,Z2677,Z2677⟩,Z3863⟩,⟨⟨(R Z1072 u117 117),(R (R Z5152 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u109 Z1902 109),(R Z6894 u74 74),(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u121 Z2962 121),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4379,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R (R (R Z5184 u20 20) u84 84) u120 120),Z1114,Z1114⟩,⟨Z1971,Z6927,Z1971,Z1971⟩,(R (R Z3092 u44 44) u64 64)⟩,⟨⟨Z294,(R Z4777 u76 76),Z294,Z294⟩,⟨Z1374,Z5466,Z1374,Z1374⟩,⟨(R u108 Z2282 108),(R Z7143 u74 74),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3458⟩,⟨⟨(R Z545 u107 107),(R Z4933 u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1614,(R Z5659 u117 117),Z1614,Z1614⟩,⟨(R u121 Z2547 121),(R Z7463 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3690⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1797,(R Z6743 u74 74),Z1797,Z1797⟩,(R u62 Z2774 62),(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4543 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),Z5233,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u55 (R u7 Z1997 7) 55),Z6980,(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z325 71),(R Z4832 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u90 Z1433 90),Z5501,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7218,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3524⟩,⟨⟨Z652,Z4986,Z652,Z652⟩,⟨(R u1 Z1675 1),(R (R Z5722 u107 107) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2610 u122 122),Z7625,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3764⟩,⟨⟨(R u90 Z907 90),(R (R Z5117 u20 20) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1834,(R Z6840 u28 28),Z1834,Z1834⟩,(R u55 Z2828 55),(R (R Z4132 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4683 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1210,Z5271,Z1210,Z1210⟩,⟨Z2055,(R Z7044 u74 74),Z2055,Z2055⟩,Z3337⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5547 u117 117),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2393 126),Z7278,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3596⟩,⟨⟨(R u7 Z714 7),Z5019,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1732,(R Z5759 u107 107),Z1732,Z1732⟩,⟨(R Z2661 u119 119),(R Z7736 u28 28),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3825⟩,⟨⟨(R Z967 u84 84),(R (R Z5136 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1860,Z6876,Z1860,Z1860⟩,(R u57 Z2935 57),(R (R (R Z4177 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5422 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z7077 u74 74) u80 80),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3386⟩,⟨⟨(R Z436 u74 74),(R (R Z4910 u20 20) u84 84),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u63 Z1571 63),Z5588,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7431 u80 80),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3642⟩,⟨⟨Z770,(R (R (R Z5064 u20 20) u84 84) u107 107),Z770,Z770⟩,⟨Z1756,(R Z5843 u117 117),Z1756,Z1756⟩,⟨(R Z2689 u20 20),Z7824,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3873⟩,⟨⟨Z1076,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1076,Z1076⟩,⟨Z1928,(R Z6899 u74 74),Z1928,Z1928⟩,(R u62 (R u57 Z2970 57) 62),(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4248,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1088,Z1088⟩,⟨Z1948,Z6909,Z1948,Z1948⟩,(R u57 Z3021 57)⟩,⟨⟨Z267,(R (R (R Z4758 u20 20) u76 76) u84 84),Z267,Z267⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5431,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2162 u44 44),(R Z7119 u74 74),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3425⟩,⟨⟨Z497,(R (R Z4916 u20 20) u84 84),Z497,Z497⟩,⟨Z1582,Z5606,Z1582,Z1582⟩,⟨(R u108 Z2491 108),(R Z7439 u80 80),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3651⟩,⟨⟨Z777,(R (R (R Z5070 u20 20) u84 84) u120 120),Z777,Z777⟩,⟨Z1761,(R Z5860 u120 120),Z1761,Z1761⟩,(R (R Z2714 u84 84) u120 120),Z3878⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4412 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1126 u94 94),Z5208,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1976,(R Z6939 u80 80),Z1976,Z1976⟩,(R u108 Z3114 108)⟩,⟨⟨(R u7 Z305 7),(R Z4800 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1381,(R Z5476 u107 107),Z1381,Z1381⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),(R Z7158 u74 74),(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,Z3489⟩,⟨⟨Z599,(R Z4963 u120 120),Z599,Z599⟩,⟨Z1637,(R Z5698 u117 117),Z1637,Z1637⟩,⟨Z2581,Z7510,Z2581,Z2581⟩,Z3710⟩,⟨⟨(R u65 Z851 65),(R (R Z5104 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1816 u107 107),Z6759,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u62 Z2786 62),Z4056⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4584,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1163 71),Z5241,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R Z6992 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z331 71),(R (R Z4846 u76 76) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1464,Z5515,Z1464,Z1464⟩,⟨(R u62 Z2365 62),(R Z7248 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3547⟩,⟨⟨Z676,Z4996,Z676,Z676⟩,⟨(R u65 Z1698 65),Z5736,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u55 Z2620 55),(R Z7650 u28 28),(R u55 Z2620 55),(R u55 Z2620 55)⟩,Z3795⟩,⟨⟨Z917,(R (R (R Z5123 u20 20) u84 84) u117 117),Z917,Z917⟩,⟨Z1847,Z6851,Z1847,Z1847⟩,(R u63 (R u55 Z2839 55) 63),(R (R Z4140 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5292,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),(R Z7056 u74 74),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3353⟩,⟨⟨(R u71 Z366 71),(R (R Z4886 u76 76) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1515 62),(R (R Z5555 u107 107) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2408,(R Z7298 u80 80),Z2408,Z2408⟩,Z3614⟩,⟨⟨(R u7 Z723 7),(R Z5039 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,(R Z5780 u120 120),Z1741,Z1741⟩,⟨Z2666,(R Z7757 u28 28),Z2666,Z2666⟩,Z3835⟩,⟨⟨Z1032,(R (R Z5143 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1867,(R Z6887 u74 74),Z1867,Z1867⟩,(R u57 Z2946 57),(R (R Z4184 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4332,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1101,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1101,Z1101⟩,⟨Z1953,Z6915,Z1953,Z1953⟩,(R u57 Z3032 57)⟩,⟨⟨Z287,(R (R (R Z4763 u20 20) u76 76) u84 84),Z287,Z287⟩,⟨Z1358,Z5441,Z1358,Z1358⟩,⟨Z2202,(R Z7126 u74 74),Z2202,Z2202⟩,Z3443⟩,⟨⟨Z514,Z4923,Z514,Z514⟩,⟨(R Z1601 u127 127),(R Z5635 u120 120),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z2509 57),(R (R Z7445 u28 28) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3668⟩,⟨⟨Z811,(R (R Z5090 u20 20) u84 84),Z811,Z811⟩,⟨Z1765,Z6245,Z1765,Z1765⟩,(R (R Z2718 u84 84) u120 120),Z3882⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4455 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1132 7),Z5223,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z6962,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u7 Z317 7),(R Z4813 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1389,Z5489,Z1389,Z1389⟩,⟨(R u109 Z2334 109),Z7176,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3503⟩,⟨⟨(R u109 Z629 109),(R Z4975 u117 117),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5710,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2593,Z7534,Z2593,Z2593⟩,Z3722⟩,⟨⟨Z859,(R (R Z5109 u20 20) u84 84),Z859,Z859⟩,⟨Z1821,(R (R Z6783 u28 28) u80 80),Z1821,Z1821⟩,(R u62 Z2792 62),(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4611 u107 107) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,Z5258,Z1182,Z1182⟩,⟨Z2041,Z7007,Z2041,Z2041⟩,Z3318⟩,⟨⟨(R u7 Z336 7),(R (R Z4855 u76 76) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1472 u61 61),Z5519,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7258,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3574⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5006,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1704 65),(R Z5743 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,(R Z7691 u28 28),Z2643,Z2643⟩,Z3803⟩,⟨⟨(R Z942 u20 20),(R (R Z5128 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1851,Z6858,Z1851,Z1851⟩,(R u55 Z2885 55),(R (R Z4161 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4740 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u57 Z1254 57),Z5301,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2083,(R Z7063 u74 74),Z2083,Z2083⟩,Z3372⟩,⟨⟨(R u1 Z389 1),(R (R Z4894 u76 76) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1554,(R Z5569 u120 120),Z1554,Z1554⟩,⟨(R u109 Z2429 109),Z7338,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3618⟩,⟨⟨(R u71 Z746 71),(R (R Z5051 u117 117) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1749,(R (R Z5804 u107 107) u120 120),Z1749,Z1749⟩,⟨Z2671,Z7774,Z2671,Z2671⟩,Z3860⟩,⟨⟨Z1051,(R (R (R Z5148 u20 20) u84 84) u107 107),Z1051,Z1051⟩,⟨(R Z1895 u45 45),(R (R Z6891 u28 28) u74 74),(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R u121 Z2956 121),Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4356 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1108,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1108,Z1108⟩,⟨Z1962,Z6923,Z1962,Z1962⟩,(R u121 Z3048 121)⟩,⟨⟨Z291,(R Z4771 u76 76),Z291,Z291⟩,⟨Z1369,(R Z5460 u117 117),Z1369,Z1369⟩,⟨(R Z2213 u44 44),(R Z7138 u74 74),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3454⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4930,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1605 u127 127),(R (R Z5647 u117 117) u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2535 121),(R Z7453 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3675⟩,⟨⟨(R u1 Z825 1),(R (R Z5095 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1790,Z6726,Z1790,Z1790⟩,(R u55 Z2735 55),(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4519 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),Z5230,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u55 (R u7 Z1993 7) 55),Z6975,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z321 71),(R (R Z4823 u76 76) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 Z1421 90),(R Z5495 u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7197 u80 80),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3519⟩,⟨⟨(R u109 Z641 109),Z4981,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u1 Z1663 1),Z5715,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,Z7600,Z2605,Z2605⟩,Z3760⟩,⟨⟨(R u90 Z895 90),(R (R Z5113 u20 20) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1828,Z6830,Z1828,Z1828⟩,(R (R Z2821 u117 117) u120 120),(R (R Z4121 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4668,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1205 u20 20),(R Z5265 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2052,(R (R Z7038 u74 74) u80 80),Z2052,Z2052⟩,Z3328⟩,⟨⟨(R u7 Z340 7),(R (R Z4864 u76 76) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1487,Z5540,Z1487,Z1487⟩,⟨(R u126 Z2388 126),Z7267,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3591⟩,⟨⟨(R u7 Z707 7),Z5014,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,(R Z5755 u107 107),Z1724,Z1724⟩,⟨Z2655,Z7703,Z2655,Z2655⟩,Z3821⟩,⟨⟨Z961,(R (R Z5133 u20 20) u84 84),Z961,Z961⟩,⟨Z1856,Z6867,Z1856,Z1856⟩,Z2897,(R (R (R Z4174 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4748 u76 76) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5418,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2117 121),(R (R Z7073 u74 74) u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3382⟩,⟨⟨(R u65 Z428 65),(R (R Z4907 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 Z1560 63),Z5575,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2458,Z7365,Z2458,Z2458⟩,Z3633⟩,⟨⟨(R Z754 u80 80),(R (R Z5061 u20 20) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1753,(R (R (R Z5811 u107 107) u117 117) u120 120),Z1753,Z1753⟩,⟨Z2678,Z7798,Z2678,Z2678⟩,Z3864⟩,⟨⟨(R Z1073 u117 117),(R (R (R Z5153 u20 20) u84 84) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1920 u117 117),(R Z6895 u74 74),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2963 121),(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4387 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1115,(R (R Z5185 u20 20) u84 84),Z1115,Z1115⟩,⟨Z1972,(R Z6934 u80 80),Z1972,Z1972⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z295,(R Z4778 u76 76),Z295,Z295⟩,⟨Z1375,Z5467,Z1375,Z1375⟩,⟨(R u108 Z2285 108),(R Z7146 u74 74),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3469⟩,⟨⟨Z547,(R Z4934 u120 120),Z547,Z547⟩,⟨(R (R Z1628 u28 28) u64 64),Z5666,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u121 Z2548 121),(R Z7469 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3691⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1803,(R Z6746 u74 74),Z1803,Z1803⟩,(R u62 Z2777 62),(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4555 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u55 (R u7 Z1148 7) 55),Z5235,(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R u71 Z2007 71),(R Z6982 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z326 71),(R (R Z4835 u76 76) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5503 u117 117) u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2348,Z7222,Z2348,Z2348⟩,Z3528⟩,⟨⟨Z653,(R Z4987 u117 117),Z653,Z653⟩,⟨(R u65 Z1689 65),(R Z5723 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2611 u122 122),(R Z7633 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3776⟩,⟨⟨(R u90 Z908 90),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1837,(R Z6843 u28 28),Z1837,Z1837⟩,(R u63 (R u55 Z2830 55) 63),(R (R Z4133 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4711 u117 117) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5273 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2057,(R Z7048 u74 74),Z2057,Z2057⟩,Z3339⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4873 u76 76) u107 107) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5548 u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2394 126),Z7284,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3609⟩,⟨⟨(R u7 Z716 7),(R (R Z5026 u107 107) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,(R Z5770 u117 117),Z1734,Z1734⟩,⟨(R Z2662 u119 119),(R Z7738 u28 28),(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3827⟩,⟨⟨(R Z968 u84 84),(R (R Z5138 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z1861 108),Z6881,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u57 Z2939 57),(R (R (R Z4178 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1279 121),Z5425,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,(R (R Z7080 u74 74) u80 80),Z2136,Z2136⟩,Z3388⟩,⟨⟨Z444,(R (R Z4911 u20 20) u84 84),Z444,Z444⟩,⟨(R u63 Z1572 63),(R Z5589 u107 107),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2478 u64 64),(R Z7435 u80 80),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3644⟩,⟨⟨Z771,(R (R Z5066 u20 20) u84 84),Z771,Z771⟩,⟨Z1757,(R (R Z5847 u117 117) u120 120),Z1757,Z1757⟩,⟨(R Z2691 u20 20),Z7825,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3874⟩,⟨⟨Z1077,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1077,Z1077⟩,⟨Z1929,Z6901,Z1929,Z1929⟩,(R u62 (R u57 Z2971 57) 62),(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4315,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1090,(R (R Z5172 u20 20) u84 84),Z1090,Z1090⟩,⟨Z1949,Z6910,Z1949,Z1949⟩,(R u57 Z3022 57)⟩,⟨⟨Z268,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),Z268,Z268⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5433,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u108 Z2164 108),(R Z7120 u74 74),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3427⟩,⟨⟨Z499,(R (R (R Z4917 u20 20) u84 84) u117 117),Z499,Z499⟩,⟨Z1590,(R Z5613 u117 117),Z1590,Z1590⟩,⟨(R u108 Z2497 108),(R Z7441 u80 80),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3658⟩,⟨⟨Z779,(R (R Z5071 u20 20) u84 84),Z779,Z779⟩,⟨Z1762,(R (R Z5863 u117 117) u120 120),Z1762,Z1762⟩,(R (R Z2715 u84 84) u120 120),Z3879⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4427,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1127 u94 94),Z5209,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1977,(R Z6941 u80 80),Z1977,Z1977⟩,Z3115⟩,⟨⟨(R u7 Z306 7),(R Z4807 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1384,(R (R Z5477 u107 107) u117 117),Z1384,Z1384⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z7164 u74 74),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3498⟩,⟨⟨(R Z621 u45 45),Z4964,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1639,(R Z5699 u120 120),Z1639,Z1639⟩,⟨Z2582,Z7520,Z2582,Z2582⟩,Z3713⟩,⟨⟨(R u65 Z853 65),(R (R Z5105 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1817 u107 107),Z6762,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u62 Z2787 62),Z4064⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4599 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1167 71),Z5242,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),Z7002,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z332 71),(R Z4849 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1469 u61 61),Z5516,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2367 62),(R Z7249 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3550⟩,⟨⟨Z677,(R Z4999 u120 120),Z677,Z677⟩,⟨(R u65 Z1700 65),(R Z5739 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z7657,Z2623,Z2623⟩,Z3799⟩,⟨⟨Z935,(R (R (R Z5124 u20 20) u84 84) u120 120),Z935,Z935⟩,⟨Z1848,Z6854,Z1848,Z1848⟩,(R u63 (R u55 Z2840 55) 63),(R (R Z4145 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4734 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1235,(R Z5295 u120 120),Z1235,Z1235⟩,⟨(R Z2080 u120 120),(R Z7059 u74 74),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3355⟩,⟨⟨(R u71 Z367 71),(R (R Z4890 u76 76) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 Z1516 62),(R (R Z5556 u107 107) u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u63 Z2411 63),(R Z7299 u80 80),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3615⟩,⟨⟨(R u7 Z725 7),Z5040,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,(R (R Z5783 u117 117) u120 120),Z1743,Z1743⟩,⟨Z2667,(R Z7761 u28 28),Z2667,Z2667⟩,Z3854⟩,⟨⟨Z1044,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1044,Z1044⟩,⟨Z1871,(R Z6888 u74 74),Z1871,Z1871⟩,(R u57 Z2947 57),Z4195⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4336 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1103,(R (R Z5176 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1954,Z6919,Z1954,Z1954⟩,(R u57 Z3033 57)⟩,⟨⟨Z288,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z288,Z288⟩,⟨(R Z1363 u28 28),Z5454,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2207,(R (R Z7128 u28 28) u74 74),Z2207,Z2207⟩,Z3446⟩,⟨⟨Z515,Z4924,Z515,Z515⟩,⟨(R Z1602 u127 127),(R Z5639 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2512 57),(R (R Z7446 u28 28) u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3670⟩,⟨⟨(R u1 Z814 1),(R (R Z5091 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R Z6713 u74 74),Z1773,Z1773⟩,Z2725,Z3883⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4456 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),Z5225,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u55 (R u7 Z1987 7) 55),Z6968,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z318 71),(R Z4815 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1390,(R Z5490 u117 117),Z1390,Z1390⟩,⟨(R u109 Z2336 109),(R Z7191 u80 80),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3505⟩,⟨⟨Z631,(R Z4976 u120 120),Z631,Z631⟩,⟨(R (R Z1656 u80 80) u94 94),Z5711,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2596,Z7579,Z2596,Z2596⟩,Z3754⟩,⟨⟨Z864,(R (R Z5110 u20 20) u84 84),Z864,Z864⟩,⟨Z1822,(R Z6784 u80 80),Z1822,Z1822⟩,(R u126 Z2815 126),(R Z4109 u120 120)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4659 u117 117),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1197,(R Z5259 u107 107),Z1197,Z1197⟩,⟨Z2042,Z7010,Z2042,Z2042⟩,Z3319⟩,⟨⟨(R u7 Z337 7),(R (R Z4856 u76 76) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1473 u61 61),Z5536,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7260,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3575⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z5008 u117 117),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1712,(R Z5744 u120 120),Z1712,Z1712⟩,⟨Z2647,Z7697,Z2647,Z2647⟩,Z3805⟩,⟨⟨Z943,(R (R (R Z5129 u20 20) u84 84) u107 107),Z943,Z943⟩,⟨(R u108 Z1852 108),Z6861,(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u55 Z2888 55),(R (R Z4163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4741 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5303 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2086 57),(R (R Z7070 u74 74) u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3373⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1556,Z5570,Z1556,Z1556⟩,⟨(R u109 Z2431 109),(R Z7343 u28 28),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3619⟩,⟨⟨(R u71 Z748 71),(R (R Z5058 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1750,(R Z5805 u107 107),Z1750,Z1750⟩,⟨Z2672,Z7777,Z2672,Z2672⟩,Z3861⟩,⟨⟨Z1054,(R (R Z5150 u20 20) u84 84),Z1054,Z1054⟩,⟨(R Z1897 u45 45),(R Z6892 u74 74),(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u121 Z2957 121),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4359 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1109,(R (R Z5181 u20 20) u84 84),Z1109,Z1109⟩,⟨Z1966,Z6924,Z1966,Z1966⟩,(R u121 Z3059 121)⟩,⟨⟨Z292,(R Z4773 u76 76),Z292,Z292⟩,⟨Z1372,(R Z5461 u120 120),Z1372,Z1372⟩,⟨(R u108 Z2279 108),(R Z7139 u74 74),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3455⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4931,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1606,(R Z5648 u117 117),Z1606,Z1606⟩,⟨(R u121 Z2541 121),(R Z7456 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3677⟩,⟨⟨(R u1 Z827 1),(R (R Z5096 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1791,(R Z6737 u74 74),Z1791,Z1791⟩,(R Z2744 u61 61),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4539 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),(R Z5231 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z6976,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z322 71),(R Z4824 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u90 Z1424 90),(R Z5496 u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7200 u80 80),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3521⟩,⟨⟨(R u109 Z644 109),(R Z4982 u107 107),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1666 1),(R Z5719 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u122 122),Z7603,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3762⟩,⟨⟨Z897,(R (R Z5115 u20 20) u84 84),Z897,Z897⟩,⟨Z1830,Z6837,Z1830,Z1830⟩,(R u55 Z2826 55),(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4679 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1206,Z5266,Z1206,Z1206⟩,⟨Z2053,(R Z7042 u74 74),Z2053,Z2053⟩,Z3333⟩,⟨⟨(R u7 Z341 7),(R (R Z4865 u76 76) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5542 u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2390 126),Z7270,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3594⟩,⟨⟨(R u7 Z710 7),(R Z5017 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,(R (R Z5757 u107 107) u117 117),Z1726,Z1726⟩,⟨Z2659,(R Z7733 u28 28),Z2659,Z2659⟩,Z3823⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5134 u20 20) u84 84) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z1858 108),Z6869,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R Z2904 u64 64),(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4749 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1274 121),Z5419,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),(R (R Z7074 u74 74) u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3384⟩,⟨⟨(R u65 Z430 65),(R (R Z4908 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1563 63),(R (R Z5581 u117 117) u120 120),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2463,Z7383,Z2463,Z2463⟩,Z3635⟩,⟨⟨Z764,(R (R Z5062 u20 20) u84 84),Z764,Z764⟩,⟨Z1754,(R (R Z5812 u107 107) u117 117),Z1754,Z1754⟩,⟨Z2680,Z7801,Z2680,Z2680⟩,Z3866⟩,⟨⟨(R Z1074 u117 117),(R (R (R Z5154 u20 20) u84 84) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1924,(R Z6896 u74 74),Z1924,Z1924⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4407 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z1118,Z1118⟩,⟨Z1973,(R Z6935 u80 80),Z1973,Z1973⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨Z296,(R (R Z4780 u76 76) u117 117),Z296,Z296⟩,⟨Z1376,(R Z5469 u117 117),Z1376,Z1376⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),(R Z7147 u74 74),(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,Z3471⟩,⟨⟨Z548,Z4935,Z548,Z548⟩,⟨(R (R Z1629 u28 28) u64 64),Z5693,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2556 u117 117),(R Z7477 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3696⟩,⟨⟨(R u65 Z845 65),(R (R Z5100 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u107 107),Z6753,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u62 Z2780 62),(R Z3995 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4575 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u55 (R u7 Z1149 7) 55),Z5237,(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨(R u71 Z2010 71),Z6983,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u63 (R u55 Z3229 55) 63)⟩,⟨⟨(R u71 Z328 71),(R Z4838 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1447,Z5509,Z1447,Z1447⟩,⟨(R u62 Z2360 62),Z7239,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3531⟩,⟨⟨Z654,(R Z4988 u120 120),Z654,Z654⟩,⟨(R u65 Z1692 65),Z5732,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2612 u122 122),Z7641,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3778⟩,⟨⟨Z909,(R (R Z5120 u20 20) u84 84),Z909,Z909⟩,⟨(R Z1839 u44 44),(R Z6846 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u63 (R u55 Z2833 55) 63),(R (R Z4135 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4712 u117 117) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5274 u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2067,(R Z7051 u74 74),Z2067,Z2067⟩,Z3341⟩,⟨⟨(R u71 Z361 71),(R Z4883 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 Z1504 62),Z5549,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2401,Z7285,Z2401,Z2401⟩,Z3610⟩,⟨⟨(R u7 Z719 7),(R Z5027 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,(R Z5771 u120 120),Z1735,Z1735⟩,⟨Z2663,(R Z7739 u28 28),Z2663,Z2663⟩,Z3829⟩,⟨⟨Z969,(R (R (R Z5139 u20 20) u84 84) u107 107),Z969,Z969⟩,⟨(R u108 Z1862 108),(R Z6884 u74 74),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z2940 57),(R (R (R Z4179 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1280 121),Z5426,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2141,(R Z7086 u74 74),Z2141,Z2141⟩,Z3390⟩,⟨⟨Z453,(R (R (R Z4912 u20 20) u84 84) u107 107),Z453,Z453⟩,⟨Z1574,Z5592,Z1574,Z1574⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7436 u80 80),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3645⟩,⟨⟨Z774,(R (R Z5067 u20 20) u84 84),Z774,Z774⟩,⟨Z1758,(R Z5854 u120 120),Z1758,Z1758⟩,⟨Z2694,Z7830,Z2694,Z2694⟩,Z3875⟩,⟨⟨Z1078,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1078,Z1078⟩,⟨Z1931,Z6904,Z1931,Z1931⟩,Z3018,(R Z4241 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4319,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1093,(R (R Z5173 u20 20) u84 84),Z1093,Z1093⟩,⟨Z1950,Z6911,Z1950,Z1950⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z269,(R (R (R Z4761 u20 20) u76 76) u84 84),Z269,Z269⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5434 u107 107),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u108 Z2173 108),(R Z7121 u74 74),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3428⟩,⟨⟨Z503,(R (R (R Z4918 u20 20) u84 84) u120 120),Z503,Z503⟩,⟨Z1591,Z5615,Z1591,Z1591⟩,⟨(R Z2504 u80 80),(R Z7442 u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3663⟩,⟨⟨Z780,(R (R Z5088 u20 20) u84 84),Z780,Z780⟩,⟨Z1763,(R Z5866 u120 120),Z1763,Z1763⟩,(R Z2716 u84 84),Z3880⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4435 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1128 u94 94),(R Z5219 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1981 7),(R Z6944 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u7 Z308 7),(R (R Z4809 u76 76) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1386,(R (R Z5478 u107 107) u120 120),Z1386,Z1386⟩,⟨(R u109 Z2325 109),(R Z7165 u74 74),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3500⟩,⟨⟨(R Z625 u45 45),Z4966,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1650,Z5700,Z1650,Z1650⟩,⟨Z2585,(R Z7522 u28 28),Z2585,Z2585⟩,Z3716⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R Z6764 u80 80),Z1818,Z1818⟩,(R u62 Z2789 62),Z4079⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4607 u107 107) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),(R Z5243 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2024 u119 119),Z7003,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z333 71),(R Z4852 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1470 u61 61),(R Z5517 u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u62 Z2368 62),(R Z7255 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3551⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z5002,(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨(R u65 Z1701 65),(R Z5740 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u55 Z2632 55),(R Z7688 u28 28),(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z3800⟩,⟨⟨(R Z938 u20 20),(R (R Z5125 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 Z1849 108),Z6856,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u55 Z2848 55),(R (R Z4149 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4738 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u57 Z1248 57),(R Z5299 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2081 u120 120),(R Z7060 u74 74),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3357⟩,⟨⟨(R u71 Z370 71),(R (R Z4891 u76 76) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1520 62),(R Z5557 u107 107),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2418 63),(R Z7300 u80 80),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3616⟩,⟨⟨(R u71 Z742 71),(R Z5043 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,(R (R Z5798 u107 107) u117 117),Z1744,Z1744⟩,⟨Z2668,Z7769,Z2668,Z2668⟩,Z3858⟩,⟨⟨Z1046,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1046,Z1046⟩,⟨(R Z1893 u45 45),(R Z6889 u74 74),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R (R u57 Z2948 57) u61 61),Z4196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4344,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,(R (R Z5178 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1960,Z6920,Z1960,Z1960⟩,(R u57 Z3034 57)⟩,⟨⟨Z289,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z289,Z289⟩,⟨(R Z1364 u28 28),Z5457,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2210 u44 44),(R (R Z7135 u28 28) u74 74),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3451⟩,⟨⟨Z518,Z4926,Z518,Z518⟩,⟨(R Z1603 u127 127),(R Z5640 u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2518 57),(R (R Z7448 u28 28) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3671⟩,⟨⟨(R u1 Z817 1),(R (R Z5092 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,Z6723,Z1787,Z1787⟩,Z2726,Z3885⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4459 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1137 7),(R Z5226 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z6971,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z319 71),(R Z4820 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1391,(R Z5491 u120 120),Z1391,Z1391⟩,⟨(R u109 Z2339 109),(R (R Z7192 u28 28) u80 80),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3506⟩,⟨⟨(R u109 Z632 109),Z4977,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5713 u117 117),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2599,(R Z7588 u28 28),Z2599,Z2599⟩,Z3756⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R (R Z5111 u20 20) u84 84) u117 117),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1824,(R Z6788 u80 80),Z1824,Z1824⟩,(R u126 Z2816 126),(R Z4111 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4660 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1202,Z5262,Z1202,Z1202⟩,⟨Z2044,Z7019,Z2044,Z2044⟩,Z3322⟩,⟨⟨(R u7 Z338 7),(R Z4857 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1484,(R Z5538 u117 117),Z1484,Z1484⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7263,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3579⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R Z5009 u120 120),(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨Z1720,(R (R Z5747 u117 117) u120 120),Z1720,Z1720⟩,⟨Z2648,Z7698,Z2648,Z2648⟩,Z3806⟩,⟨⟨Z956,(R (R Z5131 u20 20) u84 84),Z956,Z956⟩,⟨(R u108 Z1853 108),Z6864,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2890,(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4745 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5304 u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2099 57),(R (R Z7071 u74 74) u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3375⟩,⟨⟨(R u65 Z424 65),(R (R Z4904 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 Z1557 63),(R Z5573 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7348,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3620⟩,⟨⟨(R u71 Z749 71),(R (R Z5059 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1751,(R (R Z5807 u107 107) u117 117),Z1751,Z1751⟩,⟨Z2674,Z7780,Z2674,Z2674⟩,Z3862⟩,⟨⟨Z1070,(R (R Z5151 u20 20) u84 84),Z1070,Z1070⟩,⟨(R u109 Z1899 109),(R Z6893 u74 74),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u121 Z2961 121),Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4371,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1112,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1112,Z1112⟩,⟨Z1969,Z6925,Z1969,Z1969⟩,Z3071⟩,⟨⟨Z293,(R Z4774 u76 76),Z293,Z293⟩,⟨Z1373,Z5462,Z1373,Z1373⟩,⟨(R u108 Z2280 108),(R Z7140 u74 74),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3456⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4932,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1608,Z5653,Z1608,Z1608⟩,⟨(R u121 Z2542 121),(R Z7459 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩,⟨⟨Z833,(R (R Z5097 u20 20) u84 84),Z833,Z833⟩,⟨Z1794,(R (R Z6738 u28 28) u74 74),Z1794,Z1794⟩,Z2772,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4540 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R Z5232 u120 120),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R u55 (R u7 Z1996 7) 55),Z6979,(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z324 71),(R Z4826 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1427,Z5497,Z1427,Z1427⟩,⟨(R (R u109 Z2346 109) u125 125),Z7206,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3522⟩,⟨⟨Z646,Z4985,Z646,Z646⟩,⟨(R u1 Z1672 1),(R (R Z5721 u107 107) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2608 u122 122),Z7613,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3763⟩,⟨⟨(R u90 Z899 90),(R (R Z5116 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1831,(R Z6839 u28 28),Z1831,Z1831⟩,(R u63 (R u55 Z2827 55) 63),(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4681 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1207 u20 20),(R Z5268 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2054,(R (R Z7043 u28 28) u74 74),Z2054,Z2054⟩,Z3335⟩,⟨⟨(R u7 Z342 7),(R Z4866 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5545,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2391 126),Z7276,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3595⟩,⟨⟨(R u7 Z713 7),(R Z5018 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,(R (R Z5758 u107 107) u120 120),Z1729,Z1729⟩,⟨(R Z2660 u119 119),(R Z7734 u28 28),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3824⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5135 u20 20) u84 84) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z1859 108),Z6875,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z2933 57),(R (R (R Z4176 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),Z5421,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z7075 u74 74) u80 80),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3385⟩,⟨⟨(R u65 Z431 65),(R (R Z4909 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1566 63),(R Z5582 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7390,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3641⟩,⟨⟨Z768,(R (R Z5063 u20 20) u84 84),Z768,Z768⟩,⟨Z1755,(R Z5840 u120 120),Z1755,Z1755⟩,⟨Z2683,Z7810,Z2683,Z2683⟩,Z3868⟩,⟨⟨(R Z1075 u117 117),(R (R Z5155 u20 20) u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1925,(R Z6898 u74 74),Z1925,Z1925⟩,(R u62 (R u57 Z2966 57) 62),Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4408 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1121,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1121,Z1121⟩,⟨Z1974,(R Z6937 u80 80),Z1974,Z1974⟩,Z3104⟩,⟨⟨Z298,(R (R Z4781 u76 76) u120 120),Z298,Z298⟩,⟨Z1377,(R Z5470 u120 120),Z1377,Z1377⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R Z7153 u74 74),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,Z3472⟩,⟨⟨Z551,Z4952,Z551,Z551⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5695 u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2560,(R Z7480 u80 80),Z2560,Z2560⟩,Z3707⟩,⟨⟨(R u65 Z847 65),(R (R Z5102 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,(R Z6754 u28 28),Z1814,Z1814⟩,(R u62 Z2781 62),(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4576 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1158 71),(R Z5238 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),Z6987,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 (R u55 Z3231 55) 63)⟩,⟨⟨(R u71 Z329 71),(R Z4842 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1449,Z5511,Z1449,Z1449⟩,⟨(R u62 Z2362 62),Z7243,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3545⟩,⟨⟨Z657,Z4991,Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z5734 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z7643 u28 28),Z2613,Z2613⟩,Z3780⟩,⟨⟨(R u90 Z910 90),(R (R Z5121 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1845,Z6848,Z1845,Z1845⟩,(R u63 (R u55 Z2834 55) 63),(R (R Z4136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4716 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5282 u107 107) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2069,(R (R Z7053 u74 74) u80 80),Z2069,Z2069⟩,Z3351⟩,⟨⟨(R u71 Z363 71),(R Z4884 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1509 62),(R Z5552 u107 107),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2406,(R Z7294 u80 80),Z2406,Z2406⟩,Z3611⟩,⟨⟨(R u7 Z720 7),Z5036,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1739,Z5777,Z1739,Z1739⟩,⟨(R Z2664 u119 119),(R Z7743 u28 28),(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z3830⟩,⟨⟨Z1023,(R (R Z5141 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1863,(R Z6885 u74 74),Z1863,Z1863⟩,(R u57 Z2941 57),(R (R (R Z4180 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u90 Z1316 90),(R Z5428 u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2157 u44 44),(R Z7098 u74 74),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3415⟩,⟨⟨(R Z461 u26 26),(R (R Z4914 u20 20) u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1580,(R Z5595 u120 120),Z1580,Z1580⟩,⟨(R u108 Z2485 108),(R Z7437 u80 80),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3647⟩,⟨⟨Z775,(R (R Z5068 u20 20) u84 84),Z775,Z775⟩,⟨Z1759,Z5855,Z1759,Z1759⟩,⟨Z2695,Z7846,Z2695,Z2695⟩,Z3876⟩,⟨⟨Z1079,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1079,Z1079⟩,⟨Z1937,Z6905,Z1937,Z1937⟩,(R u63 (R u57 Z3019 57) 63),(R Z4243 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24794 ok24794)
