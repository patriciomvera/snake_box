import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s37829 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277145) (lf 7453250294686092181516) (lf 90117)) (node (lf 15235080355) (lf 123159933182042) (lf 15235080355) (lf 15235080355)) (node (lf 50032947060803) (lf 1035937872303685690) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121000009) (lf 138001461116940) (lf 8121000009) (lf 8121000009))) (node (node (lf 614411) (lf 819740897712504843) (lf 999900282681540634) (lf 614411)) (node (lf 95119232770189) (lf 9150404801462079504412) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 9150548936441364922432) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731607728) (lf 1130517866820010022) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14161191059) (lf 1026920779927552054) (lf 936853187506864170) (lf 14161191059)) (node (lf 105015777091735) (lf 819749695282135084) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509769) (lf 123159530078284) (lf 123709622509769) (lf 123709622509769)) (node (lf 25636552798) (lf 8191020976244990836744) (lf 25636552798) (lf 25636552798))) (node (node (lf 50031738707987) (lf 981894679258415176) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235375299) (lf 1080958476085968940) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926440472734) (lf 1026943874973335642) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309863) (lf 909831587460890632) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597573) (lf 3457381) (lf 747678906701889556) (lf 1597573)) (node (lf 6912663591) (lf 126458870415371) (lf 6912663591) (lf 6912663591)) (node (lf 42336231399437) (lf 1117010363385823290) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164155175485482) (lf 138001461198870) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 702640716170477700) (lf 123155771523083) (lf 6494019616045590200356) (lf 702640716170477700)) (node (lf 7449468971) (lf 900805692481929244) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632900) (lf 9150620994035402981440) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023603) (lf 138000521019440) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670547) (lf 119856096297018) (lf 114361961480272) (lf 117108525670547)) (node (lf 1515703) (lf 8043645201829859950636) (lf 1515703) (lf 1515703)) (node (lf 9150593986187843240136) (lf 136354475212876) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3285391) (lf 6272586614173472079880) (lf 3285391) (lf 3285391))) (node (node (lf 15944730714125) (lf 116557561364556) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853765) (lf 900819986133090358) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181475939) (lf 1117018066946818148) (lf 7181475939) (lf 7181475939)) (node (lf 3522871) (lf 7969903241739952013320) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630585349) (lf 3424627) (lf 7969786155846221561878) (lf 4630585349)) (node (lf 401417) (lf 1080989264223535204) (lf 401417) (lf 401417)) (node (lf 6375989323) (lf 1080990361923141690) (lf 6375989323) (lf 6375989323)) (node (lf 7584211051) (lf 137999044624410) (lf 7584211051) (lf 7584211051))) (node (node (lf 1302663) (lf 94567328596012) (lf 104465954029606) (lf 1302663)) (node (lf 105564995944592) (lf 1116978477548535836) (lf 105564995944592) (lf 105564995944592)) (node (lf 48934106587207) (lf 954873079279550536) (lf 48934106587207) (lf 48934106587207)) (node (lf 974935) (lf 138002669486160) (lf 974935) (lf 974935))) (node (node (lf 84023517546408279781031942) (lf 105562445021248) (lf 118760007204934) (lf 84023517546408279781031942)) (node (lf 4362575931) (lf 963864884029259820) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956933029675162) (lf 8412697198885266473044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 6494001586253917896712) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 136348770959436) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 9150539923744552026166) (lf 1646665) (lf 1646665)) (node (lf 129757741858980) (lf 137997837049864) (lf 129757741858980) (lf 129757741858980)) (node (lf 3260741) (lf 666609715362562060) (lf 3260741) (lf 3260741)))) (node (node (node (lf 73735) (lf 3473789) (lf 855775199000576026) (lf 73735)) (node (lf 1417261) (lf 1117024658043895920) (lf 1417261) (lf 1417261)) (node (lf 101553901283135817486237712) (lf 981890277923455040) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584211025) (lf 138004682096672) (lf 7584211025) (lf 7584211025))) (node (node (lf 11879456909) (lf 94567328989228) (lf 936839987327451174) (lf 11879456909)) (node (lf 12416491669) (lf 8855419025868775440412) (lf 12416491669) (lf 12416491669)) (node (lf 999917878962176150) (lf 1035951073020133448) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 136905708208312) (lf 1130534363252768862) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14563844233) (lf 1035933476740448320) (lf 14563844233) (lf 14563844233)) (node (lf 141300197695665) (lf 9150548925446248644652) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832803997) (lf 8486484176279750525014) (lf 14832803997) (lf 14832803997)) (node (lf 3162395) (lf 8781415865796572561416) (lf 3162395) (lf 3162395))) (node (node (lf 10625612834976808796176) (lf 1117009265149542484) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4899512329) (lf 9150620988537844842550) (lf 4899512329) (lf 4899512329)) (node (lf 135255434215590) (lf 1130522262853320712) (lf 135255434215590) (lf 135255434215590)) (node (lf 3440973) (lf 101164465258508) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548871) (lf 3440987) (lf 882806691430170636) (lf 548871)) (node (lf 6778363941) (lf 1035947770391609434) (lf 6778363941) (lf 6778363941)) (node (lf 99740291233317385855918090) (lf 15033008186) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 991345) (lf 1130525561656688652) (lf 991345) (lf 991345))) (node (node (lf 1663115) (lf 864776894657298443) (lf 792724797103849504) (lf 1663115)) (node (lf 130304007577765) (lf 123155771768860) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430150867) (lf 981890278997311552) (lf 14430150867) (lf 14430150867)) (node (lf 958547) (lf 138001058709546) (lf 958547) (lf 958547))) (node (node (lf 12013756563) (lf 1080963975187660854) (lf 972878686393663536) (lf 12013756563)) (node (lf 100617327796375) (lf 864785690750566444) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384969) (lf 1117009263874179148) (lf 14564384969) (lf 14564384969)) (node (lf 17249018049) (lf 6272568599774962565128) (lf 17249018049) (lf 17249018049))) (node (node (lf 120407194837147) (lf 1026930672914726923) (lf 120407194837147) (lf 120407194837147)) (node (lf 46734412161093) (lf 981884780365168694) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025179345) (lf 1117015867520909402) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244331) (lf 1071961174046523400) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597575) (lf 3441003) (lf 101165002440724) (lf 1597575)) (node (lf 126455045701766) (lf 131956428824688) (lf 126455045701766) (lf 126455045701766)) (node (lf 51132727140365) (lf 119853881704506) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315742797) (lf 1130517865746268182) (lf 7315742797) (lf 7315742797))) (node (node (lf 253969) (lf 1035913683047514123) (lf 7969876235535350530084) (lf 253969)) (node (lf 7583703087) (lf 1008916278163341340) (lf 7583703087) (lf 7583703087)) (node (lf 119311307530437) (lf 963880277192048712) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859795) (lf 16845881528) (lf 1859795) (lf 1859795))) (node (node (lf 1220741) (lf 126453166161978) (lf 107764488126532) (lf 1220741)) (node (lf 16711622839) (lf 8855301941074556616748) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 1117018059967332428) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 8781343808202534502408) (lf 3514795) (lf 3514795))) (node (node (lf 51129505521677) (lf 15033491532) (lf 51129505521677) (lf 51129505521677)) (node (lf 954873085387358340) (lf 1008916279908171830) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15369789603) (lf 136354475212906) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 8191327221019652587528) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 909831588400414742) (lf 4630683653)) (node (lf 32438613270563) (lf 126450951569419) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449862223) (lf 1117024657037197370) (lf 7449862223) (lf 7449862223)) (node (lf 7449960551) (lf 1130525562596212762) (lf 7449960551) (lf 7449960551))) (node (node (lf 1187857) (lf 900814488306286603) (lf 936849888703545382) (lf 1187857)) (node (lf 131954281685136) (lf 8412670146501176623132) (lf 131954281685136) (lf 131954281685136)) (node (lf 65426915254343) (lf 8412679177889687191624) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130775) (lf 138004682752110) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429708439) (lf 963875882433953856) (lf 999917877283504216) (lf 14429708439)) (node (lf 4362575901) (lf 1035922479140929580) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 1035951073825439828) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 747672309632122888) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 123159530528852) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 963870382929657910) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 1130485978969063432) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 8191020978444014092300) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122439) (lf 3383707) (lf 7674593216869081333786) (lf 1122439)) (node (lf 24741897609229) (lf 7084324429206577840156) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353743) (lf 7896161332227578953792) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510795824) (lf 138001058660388) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14027202705) (lf 864791188308672523) (lf 7969903258232626429990) (lf 14027202705)) (node (lf 11946721428) (lf 1080987066341130268) (lf 11946721428) (lf 11946721428)) (node (lf 1108007568553951382) (lf 8486529204579442917448) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 892989) (lf 6493884492663606050824) (lf 892989) (lf 892989))) (node (node (lf 118757323341960) (lf 1080969471201902603) (lf 118757323341960) (lf 118757323341960)) (node (lf 140750441922736) (lf 981879283881033772) (lf 140750441922736) (lf 140750441922736)) (node (lf 6376087631) (lf 1035951073959657558) (lf 6376087631) (lf 6376087631)) (node (lf 3326235) (lf 792708305905909768) (lf 3326235) (lf 3326235))) (node (node (lf 1297071879269629968) (lf 123159664746582) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 5973286921) (lf 900825483422728250) (lf 5973286921) (lf 5973286921)) (node (lf 8121016421) (lf 1130485979237498892) (lf 8121016421) (lf 8121016421)) (node (lf 3211601) (lf 6272640659568023879692) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286739) (lf 3211615) (lf 8191264172823892541452) (lf 286739)) (node (lf 11611185285) (lf 1080983764853276683) (lf 11611185285) (lf 11611185285)) (node (lf 113263322349706) (lf 136347495530554) (lf 113263322349706) (lf 113263322349706)) (node (lf 59930565173291) (lf 138001461182484) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 80999653353768227677749252) (lf 85771235721244) (lf 101166478606368) (lf 80999653353768227677749252)) (node (lf 1062946280693907620) (lf 1116978477548388380) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698602707) (lf 1035951072483262528) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 1130514568553513002) (lf 974899) (lf 974899))) (node (node (lf 46731190509587) (lf 1116992772475125814) (lf 936845484885590064) (lf 46731190509587)) (node (lf 135801968320663) (lf 123156845510700) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272277) (lf 123159932780620) (lf 15101272277) (lf 15101272277)) (node (lf 1157561459784024256) (lf 7231799291609604079624) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 981871590655615114) (lf 109958276907019) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55531042021381) (lf 1116992771199549494) (lf 55531042021381) (lf 55531042021381)) (node (lf 9445746397716005191888) (lf 1035947768177016922) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391789) (lf 7969876220142187741192) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335443) (lf 3285391) (lf 7969876226739257507860) (lf 1335443)) (node (lf 2617548809) (lf 136354475335800) (lf 2617548809) (lf 2617548809)) (node (lf 100344827939107644646129676) (lf 15033253946) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194605) (lf 137999044313114) (lf 7584194605) (lf 7584194605))) (node (node (lf 647199) (lf 1080949681536499740) (lf 828755801064947750) (lf 647199)) (node (lf 62126769446957) (lf 8855337961075482624028) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307415701) (lf 1035937872303718472) (lf 119311307415701) (lf 119311307415701)) (node (lf 991349) (lf 138003608961118) (lf 991349) (lf 991349))) (node (node (lf 117108525670533) (lf 131950724382778) (lf 118759604551750) (lf 117108525670533)) (node (lf 16711688377) (lf 7896107278036934131756) (lf 16711688377) (lf 16711688377)) (node (lf 12765570287955624935450) (lf 131948912394316) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211529) (lf 74771488571400) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 125351037075467) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276696404100) (lf 9150485880549023481910) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7315693667) (lf 9150621013826612281444) (lf 7315693667) (lf 7315693667)) (node (lf 3375425) (lf 666609712812425228) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3506553) (lf 101165404782618) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 1117019160485757030) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 8043681241621995257920) (lf 14966972619) (lf 14966972619)) (node (lf 110620845065368920025317422) (lf 138000118136864) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435957261) (lf 954857688331354156) (lf 104464745283622) (lf 5435957261)) (node (lf 3959840787) (lf 8043744272225569259548) (lf 3959840787) (lf 3959840787)) (node (lf 47834326425623) (lf 9150548940839411433544) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 138002668585030) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 981890281211904064) (lf 7969930296323065118788) (lf 7896026205551422750854)) (node (lf 12886466742) (lf 7896161321232462676012) (lf 12886466742) (lf 12886466742)) (node (lf 6241820749) (lf 8855464092651374805076) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 8781397851398063046664) (lf 3195157) (lf 3195157))) (node (node (lf 12819095707) (lf 1035944469373550603) (lf 12819095707) (lf 12819095707)) (node (lf 5973286983) (lf 9150566945342316298294) (lf 5973286983) (lf 5973286983)) (node (lf 61029808365639) (lf 1130494775062216712) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162443) (lf 6125012663782550487052) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205138888510980100) (lf 3506559) (lf 855777398023864346) (lf 9740205138888510980100)) (node (lf 90673421238059478307651620) (lf 8412490002516081475612) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353681) (lf 954868681233039424) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363505) (lf 1130525563267301412) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1812111379) (lf 100064886882358) (lf 8191327237512327004198) (lf 1812111379)) (node (lf 65424633159703) (lf 9150611967044938924060) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882121) (lf 1035937872572366920) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056429) (lf 630578719320277000) (lf 2056429) (lf 2056429))) (node (node (lf 118759605043336) (lf 1116998270033264704) (lf 118759605043336) (lf 118759605043336)) (node (lf 5033730115) (lf 1035951071141085228) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195679) (lf 8486529212276024311894) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178785) (lf 882806691161735176) (lf 3178785) (lf 3178785))) (node (node (lf 2886000675) (lf 117654858416139) (lf 2886000675) (lf 2886000675)) (node (lf 119311039013001) (lf 105560230330426) (lf 119311039013001) (lf 119311039013001)) (node (lf 7584145481) (lf 747674511809495052) (lf 7584145481) (lf 7584145481)) (node (lf 3375445) (lf 747674508655378444) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 101165002129428) (lf 1106053)) (node (lf 1026915284114751620) (lf 125359359058020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 123159664312378) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164705535475786) (lf 1130494776001740822) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 86321394720901) (lf 963856087935844363) (lf 828753601907441700) (lf 86321394720901)) (node (lf 3288719403) (lf 8412580074508629049372) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 1026926275271098432) (lf 14698569875) (lf 14698569875)) (node (lf 13651122103079349665842) (lf 101166881873968) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1243039678052057092) (lf 5100748811) (lf 7969930285327948841008) (lf 1243039678052057092)) (node (lf 9076626847213796245654) (lf 1116987273641410604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930377) (lf 125359358771276) (lf 136904298930377) (lf 136904298930377)) (node (lf 3219847) (lf 7969669054559328321544) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236565) (lf 1117002667811340360) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853827) (lf 8043645207327418089526) (lf 117111478853827) (lf 117111478853827)) (node (lf 1153045214564909264) (lf 1117012562409242714) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309873) (lf 972852292208869384) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3408241) (lf 7969930269934786052116) (lf 1089541)) (node (lf 319497) (lf 1035953267949748324) (lf 319497) (lf 319497)) (node (lf 5436465223) (lf 125351439925306) (lf 5436465223) (lf 5436465223)) (node (lf 16175177957) (lf 1130500273828397082) (lf 16175177957) (lf 16175177957))) (node (node (lf 1302673) (lf 1116978478555529244) (lf 828759099599880230) (lf 1302673)) (node (lf 106114751766673) (lf 1026906483658948636) (lf 106114751766673) (lf 106114751766673)) (node (lf 972894631594852500) (lf 8043735289215570313288) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 991351) (lf 12751642694) (lf 991351) (lf 991351))) (node (node (lf 47830836371475) (lf 900825483422728203) (lf 1071971072872398928) (lf 47830836371475)) (node (lf 1414163272303001626) (lf 900814490588217388) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 122610379350171) (lf 8486466160781729382484) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178765) (lf 828752500516749320) (lf 3178765) (lf 3178765))) (node (node (lf 120956816408724) (lf 9329000524) (lf 120956816408724) (lf 120956816408724)) (node (lf 98531217785703672605851654) (lf 1116992771199696950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076771388835266596) (lf 1080990361923174502) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522881) (lf 6493920523659648335884) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 6125057707475405668378) (lf 13221601413)) (node (lf 94569476931722) (lf 131950724382826) (lf 94569476931722) (lf 94569476931722)) (node (lf 1712209) (lf 900825485704495168) (lf 1712209) (lf 1712209)) (node (lf 16108085454) (lf 16844898336) (lf 16108085454) (lf 16108085454))) (node (node (lf 3288604689) (lf 123156846174252) (lf 999903582021730342) (lf 3288604689)) (node (lf 12282388643) (lf 1008926173768138780) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 981894677043822664) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775325369) (lf 1130522267282505802) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416376969) (lf 1026926274868150283) (lf 1071971067906097222) (lf 12416376969)) (node (lf 1581121) (lf 9150539918246993887276) (lf 1581121) (lf 1581121)) (node (lf 14832853205) (lf 1080980466318524500) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 7231889363602151653384) (lf 3162391) (lf 3162391))) (node (node (lf 14966841503) (lf 1080980466318344203) (lf 14966841503) (lf 14966841503)) (node (lf 5436416069) (lf 1026920777712959542) (lf 5436416069) (lf 5436416069)) (node (lf 135805726941351) (lf 138001461084168) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293515) (lf 855768600991186956) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1138699) (lf 126452897726475) (lf 7969786158045244817434) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 9150359765465805717532) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1080987069898670224) (lf 8412679173491640680512) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1153054011731837136) (lf 138001058676774) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5570224147) (lf 981884783653765174) (lf 104465954062378) (lf 5570224147)) (node (lf 11437512780695877238806) (lf 1080949679992946716) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709622509781) (lf 1117002666804592712) (lf 123709622509781) (lf 123709622509781)) (node (lf 1941725) (lf 7231790284410349322248) (lf 1941725) (lf 1941725))) (node (node (lf 32437539397651) (lf 954873081225707592) (lf 32437539397651) (lf 32437539397651)) (node (lf 13624713411) (lf 1026915280154820652) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708973774) (lf 9150621006130030886998) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293473) (lf 972878683709308936) (lf 3293473) (lf 3293473))) (node (node (lf 12013838499) (lf 1117010364392734806) (lf 12013838499) (lf 12013838499)) (node (lf 118760746287240) (lf 954873077803057210) (lf 118760746287240) (lf 118760746287240)) (node (lf 843849) (lf 1130500272888872972) (lf 843849) (lf 843849)) (node (lf 3490133) (lf 828755799320117260) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155653) (lf 3342681) (lf 7674611223571009454092) (lf 155653)) (node (lf 12013887651) (lf 1026940568519524363) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 109958276907066) (lf 58829979623499) (lf 58829979623499)) (node (lf 991333) (lf 137998105100300) (lf 991333) (lf 991333))) (node (node (lf 1155211) (lf 819740903416971292) (lf 882809990904578074) (lf 1155211)) (node (lf 130303739125925) (lf 864776894657544220) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107603027) (lf 1008926176184057920) (lf 6107603027) (lf 6107603027)) (node (lf 1153054011597390000) (lf 1130522264866586662) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10403111059) (lf 1035927979182309430) (lf 1071961176328224810) (lf 10403111059)) (node (lf 101717107859607) (lf 8412535047308448284716) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930391) (lf 1026937269984591948) (lf 136904298930391) (lf 136904298930391)) (node (lf 25636487262) (lf 5682272789415183171592) (lf 25636487262) (lf 25636487262))) (node (node (lf 85231410240267290920763402) (lf 123158725189704) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1017928978064244931) (lf 1116987273641803820) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1004422578034032798) (lf 1035951074228093018) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326247) (lf 936853185225162760) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1138823) (lf 3506533) (lf 7453232284685629177876) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 126458870718566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132458688525) (lf 123159932780602) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941613) (lf 1130511268676403222) (lf 1941613) (lf 1941613))) (node (node (lf 774698310208405636) (lf 123155772432412) (lf 828755800930730020) (lf 774698310208405636)) (node (lf 7449468967) (lf 7822320292945868685340) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632852) (lf 1116998268758081600) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056419) (lf 1130514568956166192) (lf 2056419) (lf 2056419))) (node (node (lf 14295408787) (lf 15033524282) (lf 118760007991384) (lf 14295408787)) (node (lf 16711622839) (lf 1008911881190506540) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 1035953265466703948) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 855768600722751496) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 117656804573260) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571875973) (lf 7822320307239519846454) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181492323) (lf 1080990369439416422) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 8191264170624869285896) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3506547) (lf 101165136658454) (lf 1409392645)) (node (lf 1400875) (lf 1117018060974129252) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 1117019159478976570) (lf 7449731147) (lf 7449731147)) (node (lf 7584211047) (lf 1130514567479771162) (lf 7584211047) (lf 7584211047))) (node (node (lf 1695879) (lf 864785690750451723) (lf 882806693175001126) (lf 1695879)) (node (lf 131954281685164) (lf 7896161312436369653788) (lf 131954281685164) (lf 131954281685164)) (node (lf 48934106587159) (lf 8855392028460266979400) (lf 48934106587159) (lf 48934106587159)) (node (lf 974903) (lf 118760007442520) (lf 974903) (lf 974903))) (node (node (lf 10671546515) (lf 954868683179196480) (lf 122058542137414) (lf 10671546515)) (node (lf 4094124077) (lf 981879282807177260) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029609626) (lf 8486484175180238897236) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162383) (lf 828753600028393480) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 963886877550231636) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453701) (lf 8043744286519220420662) (lf 44535120453701) (lf 44535120453701)) (node (lf 125909249589412) (lf 137998776573974) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342661) (lf 7453151215494289850380) (lf 3342661) (lf 3342661)))) (node (node (node (lf 188423) (lf 3506557) (lf 7231871359099246788634) (lf 188423)) (node (lf 26941055131685) (lf 1117024657037197323) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716465226540187664) (lf 123158187835456) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7584210993) (lf 1130494776941264932) (lf 7584210993) (lf 7584210993))) (node (node (lf 14026940557) (lf 1080958477897957420) (lf 972868784883286054) (lf 14026940557)) (node (lf 12349489316) (lf 9150566931048665137180) (lf 12349489316) (lf 12349489316)) (node (lf 9076798002144061571222) (lf 123158724952136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140754200232120) (lf 5460866824533992112136) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 14564139157) (lf 105560230330379) (lf 14564139157) (lf 14564139157)) (node (lf 106115624272048) (lf 1008926174841880620) (lf 106115624272048) (lf 106115624272048)) (node (lf 1008927827197329564) (lf 981902373625217110) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3195163) (lf 828759097586614280) (lf 3195163) (lf 3195163))) (node (node (lf 1297054836638056464) (lf 981902375571374166) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 5973352521) (lf 1080963973644107830) (lf 5973352521) (lf 5973352521)) (node (lf 135255904018598) (lf 1130525561388253192) (lf 135255904018598) (lf 135255904018598)) (node (lf 3457357) (lf 104463000141836) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 155659) (lf 3473755) (lf 1071957875780075532) (lf 155659)) (node (lf 11611185315) (lf 119853881704455) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 126450682921018) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 925769) (lf 1130488178797658132) (lf 925769) (lf 925769))) (node (node (lf 1155085) (lf 864776899690758172) (lf 101166210138144) (lf 1155085)) (node (lf 130304007577741) (lf 1026906483658801180) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 8855419045659984740416) (lf 14698586323) (lf 14698586323)) (node (lf 958515) (lf 138001461362730) (lf 958515) (lf 958515))) (node (node (lf 14161240211) (lf 1080963975456096310) (lf 1071957878195994672) (lf 14161240211)) (node (lf 105015642742935) (lf 900814488306401324) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885015) (lf 981902372551442508) (lf 16711885015) (lf 16711885015)) (node (lf 17248952545) (lf 6493929528659879837704) (lf 17248952545) (lf 17248952545))) (node (node (lf 120407060603027) (lf 1035937874518523976) (lf 120407060603027) (lf 120407060603027)) (node (lf 55530505183301) (lf 123157516599350) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345490641) (lf 8486529214475047567450) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309867) (lf 882780298453483528) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3457387) (lf 972878684514615316) (lf 1204363)) (node (lf 1035927981061849222) (lf 131956428636171) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162573) (lf 1117012562409111610) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742765) (lf 1130522263792844822) (lf 7315742765) (lf 7315742765))) (node (node (lf 385041) (lf 1035913685531148316) (lf 936838887815823396) (lf 385041)) (node (lf 62126769446959) (lf 8412616103305648078876) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330785941) (lf 981894675969966152) (lf 121510330785941) (lf 121510330785941)) (node (lf 1859763) (lf 16845832262) (lf 1859763) (lf 1859763))) (node (node (lf 14295408773) (lf 7114014731) (lf 936856486981271620) (lf 14295408773)) (node (lf 1581241) (lf 9150449846254446313516) (lf 1581241) (lf 1581241)) (node (lf 50033349713947) (lf 126450951569484) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 747672307484590088) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736280084) (lf 15033008139) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1026930679425286276) (lf 8412616117599299239990) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504007363) (lf 1117024664016584816) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 8781650052977196253192) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 972881983183716374) (lf 4630814725)) (node (lf 58827831877675) (lf 126453166194790) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 900825483691229248) (lf 14027448523) (lf 14027448523)) (node (lf 61030076833871) (lf 1130534358689366042) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1140957193) (lf 900814492802809900) (lf 972878685722574886) (lf 1140957193)) (node (lf 1466419) (lf 954848890023739420) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 8486466154184659615816) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130743) (lf 1130517868833275972) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429905047) (lf 963875879145439243) (lf 1071978769856446558) (lf 14429905047)) (node (lf 4094009373) (lf 94565114150956) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 123159530258516) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 7674593206973476683784) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 1026937272333533268) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852103) (lf 8855401025763917086774) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 1130488177992351752) (lf 7449927751) (lf 7449927751)) (node (lf 3260743) (lf 8781316788803793485836) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 3408255) (lf 8781397861293667696666) (lf 1237127)) (node (lf 59926403964941) (lf 7379472334386467536924) (lf 59926403964941) (lf 59926403964941)) (node (lf 132506252353737) (lf 8043735284817523802176) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 138001461313572) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 936845489248239752) (lf 864791193341919286) (lf 8781559997477323096102) (lf 936845489248239752)) (node (lf 12349374612) (lf 1117015863360159772) (lf 12349374612) (lf 12349374612)) (node (lf 1777753) (lf 1026930673317609544) (lf 1777753) (lf 1777753)) (node (lf 761917) (lf 828739306377019400) (lf 761917) (lf 761917))) (node (node (lf 118759605059732) (lf 1080969473014235200) (lf 118759605059732) (lf 118759605059732)) (node (lf 140750441873584) (lf 8855419034664868462636) (lf 140750441873584) (lf 140750441873584)) (node (lf 6376087583) (lf 123159664476246) (lf 6376087583) (lf 6376087583)) (node (lf 3375389) (lf 7969786148149640167432) (lf 3375389) (lf 3375389))) (node (node (lf 1297071879269613584) (lf 1026938372113596502) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 119311039013061) (lf 981890277923356730) (lf 119311039013061) (lf 119311039013061)) (node (lf 6913040457) (lf 1130488178260787212) (lf 6913040457) (lf 6913040457)) (node (lf 3244369) (lf 6494001588452941152268) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548883) (lf 3277151) (lf 828747003763834900) (lf 548883)) (node (lf 15369347237) (lf 1080983766665396314) (lf 15369347237) (lf 15369347237)) (node (lf 119860593516682) (lf 123159530078266) (lf 119860593516682) (lf 119860593516682)) (node (lf 59930564976683) (lf 1130488178931875862) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 81000833945388945089052676) (lf 954848888546885643) (lf 12752191520) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 7379562406379015110684) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134467) (lf 123158188081216) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 1130517867088445482) (lf 811091) (lf 811091))) (node (node (lf 46731190509573) (lf 105557411708939) (lf 972874282441424944) (lf 46731190509573)) (node (lf 7010591510958326464662) (lf 1026915279751823404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762026697) (lf 1026940568519524428) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162371) (lf 675614715594063880) (lf 3162371) (lf 3162371))) (node (node (lf 981870491076804746) (lf 109960491778120) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 97926090784102505085681668) (lf 7379562420672666271798) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013431976714764496) (lf 8855473103149164445786) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440941) (lf 8191237149027105013768) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597587) (lf 3309935) (lf 936830091722801172) (lf 1597587)) (node (lf 319525) (lf 136354475212811) (lf 319525) (lf 319525)) (node (lf 100344827939109294114897932) (lf 131956428636218) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693645) (lf 1130493676758532122) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370723245044590002182) (lf 1080949679992307723) (lf 855777398829170726) (lf 81605370723245044590002182)) (node (lf 4362477585) (lf 9150485866255372320796) (lf 4362477585) (lf 4362477585)) (node (lf 121510330671253) (lf 109958276939848) (lf 121510330671253) (lf 121510330671253)) (node (lf 958565) (lf 130854232694894) (lf 958565) (lf 958565))) (node (node (lf 14295474325) (lf 136347495383051) (lf 122058139484230) (lf 14295474325)) (node (lf 33539064422427) (lf 1008916279237083180) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765561280206010400794) (lf 136347495776332) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227913) (lf 936823494652723208) (lf 3227913) (lf 3227913))) (node (node (lf 121506572230797) (lf 125353654517836) (lf 121506572230797) (lf 121506572230797)) (node (lf 47834058006599) (lf 123157516746806) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778806341) (lf 1080989262411546724) (lf 6778806341) (lf 6778806341)) (node (lf 3408193) (lf 6051198665889813790732) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 104463939665946) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 1117019159478976523) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 1008916280579260480) (lf 16040714443) (lf 16040714443)) (node (lf 132507192058063) (lf 138000520839200) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2214731785) (lf 963864887586111532) (lf 909831589474156582) (lf 2214731785)) (node (lf 1499315) (lf 1008923974744850460) (lf 1499315) (lf 1499315)) (node (lf 65427317907527) (lf 1008926176720928840) (lf 65427317907527) (lf 65427317907527)) (node (lf 2039929) (lf 138003608223814) (lf 2039929) (lf 2039929))) (node (node (lf 10134659209) (lf 123158187737099) (lf 8191327254005001420868) (lf 10134659209)) (node (lf 12886466718) (lf 1008922876306948140) (lf 12886466718) (lf 12886466718)) (node (lf 6241820701) (lf 9150611997831264501844) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 6494019600652427411464) (lf 3227925) (lf 3227925))) (node (node (lf 14966579355) (lf 116555346771979) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964745) (lf 1026943872557416502) (lf 48933166964745) (lf 48933166964745)) (node (lf 65428391780423) (lf 1130496974085505032) (lf 65428391780423) (lf 65428391780423)) (node (lf 3195211) (lf 6272586616372495335436) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13490004101) (lf 3539327) (lf 765696603746287642) (lf 13490004101)) (node (lf 90673421184014633310388236) (lf 8486276978811053899804) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1080987069898670280) (lf 8855392024062220468288) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507191877809) (lf 1130496976098770982) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3422724115) (lf 954863185889493046) (lf 8781623047872106397734) (lf 3422724115)) (node (lf 1396146124410372118) (lf 1035913683316555804) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 66526426865737) (lf 8855473093253559795784) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056413) (lf 5534689829625983565832) (lf 2056413) (lf 2056413))) (node (node (lf 1269787) (lf 109960223096904) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 123156845903916) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162959) (lf 8855464093750886432854) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211553) (lf 101164197134344) (lf 3211553) (lf 3211553))) (node (node (lf 3422904355) (lf 117657073172566) (lf 3422904355) (lf 3422904355)) (node (lf 118761216090308) (lf 1080969471201902650) (lf 118761216090308) (lf 118761216090308)) (node (lf 925799) (lf 1130494775330652172) (lf 925799) (lf 925799)) (node (lf 3391829) (lf 7453232280287582666764) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 104463537012756) (lf 1138821)) (node (lf 1368103) (lf 125359358771211) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 1035945568885194810) (lf 51132727140427) (lf 51132727140427)) (node (lf 13355938164705535475754) (lf 1130496975025029142) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 95118293082253) (lf 963856091493089308) (lf 747687702794911780) (lf 95118293082253)) (node (lf 3288719399) (lf 864776897476165660) (lf 3288719399) (lf 3288719399)) (node (lf 8043744303020015894674) (lf 8855464081656258527296) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056439) (lf 138001058758704) (lf 2056439) (lf 2056439))) (node (node (lf 1220755) (lf 9328754746) (lf 8191327243009885143088) (lf 1220755)) (node (lf 9076653869361651826838) (lf 7379562415175108132908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272265) (lf 126458870415436) (lf 15101272265) (lf 15101272265)) (node (lf 3227907) (lf 8191029983444245594120) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 1117002666804314123) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571876035) (lf 1008911881861595190) (lf 125907571876035) (lf 125907571876035)) (node (lf 1153045214430691536) (lf 9150666044325327929434) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3359031) (lf 999873890375745544) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3482023) (lf 6494001593950499291158) (lf 872488965)) (node (lf 3288637449) (lf 125351439925259) (lf 3288637449) (lf 3288637449)) (node (lf 6376005711) (lf 1080989262411497530) (lf 6376005711) (lf 6376005711)) (node (lf 16175177901) (lf 138001058578458) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695889) (lf 1116978477548142603) (lf 792724798580326438) (lf 1695889)) (node (lf 132504104607917) (lf 1035913683047907356) (lf 132504104607917) (lf 132504104607917)) (node (lf 990909030104334484) (lf 1008922878185996360) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147479) (lf 16845881414) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256632915856606773254) (lf 900825487919087680) (lf 999917876880851032) (lf 10256632915856606773254)) (node (lf 1414163272302936090) (lf 8855337969871575646252) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 122610245066907) (lf 963886875604074580) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 7969732104954111623176) (lf 3195149) (lf 3195149))) (node (node (lf 120956816408716) (lf 131950724382796) (lf 120956816408716) (lf 120956816408716)) (node (lf 98531217821732469624815622) (lf 1008922876978036790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 125909316706469) (lf 1117019159479009382) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 828743704692031500) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3391869) (lf 6272640667264605274138) (lf 11074183301)) (node (lf 11544125578) (lf 136347495776263) (lf 11544125578) (lf 11544125578)) (node (lf 62127843418185) (lf 8855337980866691924032) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957436235982) (lf 138002265882656) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 5436088337) (lf 1026915282369413164) (lf 1071961176059789350) (lf 5436088337)) (node (lf 12282388627) (lf 8412697168098940895260) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 8855419050058031251528) (lf 122610110881943) (lf 122610110881943)) (node (lf 140754200477912) (lf 1130525565817438282) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14563860617) (lf 1026926277485690944) (lf 999917870841004102) (lf 14563860617)) (node (lf 175926223011888) (lf 1008923975818592300) (lf 175926223011888) (lf 175926223011888)) (node (lf 14832853149) (lf 1117009263874359380) (lf 14832853149) (lf 14832853149)) (node (lf 3227927) (lf 765686708141637640) (lf 3227927) (lf 3227927))) (node (node (lf 999903581552459926) (lf 1080980468130512980) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120437257) (lf 8855464076158700388406) (lf 44535120437257) (lf 44535120437257)) (node (lf 135255904018658) (lf 137997836664840) (lf 135255904018658) (lf 135255904018658)) (node (lf 3342667) (lf 693631313126834188) (lf 3342667) (lf 3342667)))) (node (node (node (lf 106507) (lf 136348770959367) (lf 104465953931290) (lf 106507)) (node (lf 97318390292645) (lf 7379517370382741323804) (lf 97318390292645) (lf 97318390292645)) (node (lf 8855446076609906933904) (lf 8486466149786613104704) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1153054011731837104) (lf 138001461329958) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10134659219) (lf 123157517230134) (lf 882806693443436586) (lf 10134659219)) (node (lf 1396180759362191382) (lf 1116978477548781596) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 119311441764553) (lf 9150666034429723279432) (lf 119311441764553) (lf 119311441764553)) (node (lf 140754267504860) (lf 666607516339306504) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 50029725442067) (lf 954873077803057163) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161584323) (lf 8855464070661142249516) (lf 14161584323) (lf 14161584323)) (node (lf 8265145767599913156766) (lf 1080981565830152278) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326241) (lf 999900281473581064) (lf 3326241) (lf 3326241))) (node (node (lf 15235063971) (lf 1117010363385823243) (lf 15235063971) (lf 15235063971)) (node (lf 118761216090248) (lf 963880277192015930) (lf 118761216090248) (lf 118761216090248)) (node (lf 8121098341) (lf 101164465954828) (lf 8121098341) (lf 8121098341)) (node (lf 3490135) (lf 855777397084340236) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 7453277316283856453644) (lf 286725)) (node (lf 15235113123) (lf 1026940571136852058) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 1080973869248479290) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 827465) (lf 1130514566540247052) (lf 827465) (lf 827465))) (node (node (lf 1269899) (lf 85765799510027) (lf 909831588668850202) (lf 1269899)) (node (lf 130303739125901) (lf 900805692213379100) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107619411) (lf 8412697187890150195264) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 1130525563401519142) (lf 974965) (lf 974965))) (node (node (lf 12013723795) (lf 100062672109579) (lf 1071950177185087530) (lf 12013723795)) (node (lf 105015642841255) (lf 8855256905078282829868) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272279) (lf 116555346772044) (lf 15101272279) (lf 15101272279)) (node (lf 17249018097) (lf 675614713043927048) (lf 17249018097) (lf 17249018097))) (node (node (lf 85232590831888008332066826) (lf 123158725222472) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 9150666019036560490540) (lf 1613893) (lf 1613893)) (node (lf 123710025212121) (lf 123159932911706) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162411) (lf 972881982244192264) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204359) (lf 3359083) (lf 6494019607249497178132) (lf 1204359)) (node (lf 127005875298467) (lf 15033253899) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928551710733) (lf 1026940568519524410) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194667) (lf 137998776188950) (lf 7584194667) (lf 7584194667))) (node (node (lf 774704907479523466) (lf 1026906486276390940) (lf 828759099465662500) (lf 774704907479523466)) (node (lf 1450033) (lf 7896107269240841109532) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 9150666030031676768320) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056403) (lf 1130517867491098672) (lf 2056403) (lf 2056403))) (node (node (lf 1286293) (lf 125353654517818) (lf 122058542874718) (lf 1286293)) (node (lf 12953526455) (lf 8412580083304722071596) (lf 12953526455) (lf 12953526455)) (node (lf 51133398212635) (lf 125351439925324) (lf 51133398212635) (lf 51133398212635)) (node (lf 3350935) (lf 7231817306008113594376) (lf 3350935) (lf 3350935))) (node (node (lf 33537319477269) (lf 119852807847947) (lf 33537319477269) (lf 33537319477269)) (node (lf 125908377182341) (lf 7896107283534492270646) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023779) (lf 1117019166458445926) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 7969930263337716285448) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3539315) (lf 999900282413105174) (lf 2483134469)) (node (lf 32438747504683) (lf 1117018059967332363) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 131948912394298) (lf 6375989319) (lf 6375989319)) (node (lf 62129856897071) (lf 1130517866014703642) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695903) (lf 864785695783780396) (lf 101166210400294) (lf 1695903)) (node (lf 131953275011216) (lf 8043735265026314502172) (lf 131953275011216) (lf 131953275011216)) (node (lf 52232775721031) (lf 9150539933640156676168) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 138003206357080) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282159251) (lf 954868679756480523) (lf 130854635290694) (lf 12282159251)) (node (lf 4094124061) (lf 123156845658156) (lf 4094124061) (lf 4094124061)) (node (lf 9224362949183415074970) (lf 9150566961834990714964) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 855775197792616456) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 981901276059746388) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964805) (lf 1008923976489680950) (lf 48933166964805) (lf 48933166964805)) (node (lf 1062975421309026468) (lf 16845881461) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3162439) (lf 7674512144379207122956) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 3539325) (lf 747682205236772890) (lf 319495)) (node (lf 26941055131661) (lf 1117024658312331376) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573321) (lf 1080969471202000960) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856716849) (lf 1130496975964553252) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456905) (lf 1116987273641295883) (lf 999890383050162214) (lf 11879456905)) (node (lf 12349489300) (lf 1026943870812586012) (lf 12349489300) (lf 12349489300)) (node (lf 1108004270019068054) (lf 1080987069293920328) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2056411) (lf 5534653800828964536328) (lf 2056411) (lf 2056411))) (node (node (lf 14564139145) (lf 105562445267008) (lf 14564139145) (lf 14564139145)) (node (lf 1153027620231119024) (lf 8412697176895033917484) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1826911) (lf 9150566962934502342742) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 855780695350837256) (lf 3244315) (lf 3244315))) (node (node (lf 1297071879269629980) (lf 123159664713814) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 48933703852041) (lf 1116992771199942710) (lf 48933703852041) (lf 48933703852041)) (node (lf 1108016365720846502) (lf 1130534357481406472) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490125) (lf 76970511826956) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286731) (lf 3490139) (lf 909831587729326092) (lf 286731)) (node (lf 125905692565667) (lf 119853881704459) (lf 125905692565667) (lf 125905692565667)) (node (lf 119860593516738) (lf 7114162234) (lf 119860593516738) (lf 119860593516738)) (node (lf 991305) (lf 137998641659924) (lf 991305) (lf 991305))) (node (node (lf 42333143932933) (lf 900805696441352220) (lf 91264163037216) (lf 42333143932933)) (node (lf 130303739076749) (lf 85769020981276) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 9150566950839874437184) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 1130511270018580522) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 1116992772206690358) (lf 972881984928546864) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 954857684640153644) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622493385) (lf 1035945568885194828) (lf 123709622493385) (lf 123709622493385)) (node (lf 17248952513) (lf 828744803935240200) (lf 17248952513) (lf 17248952513))) (node (node (lf 711654513434574986) (lf 1035937872303685643) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042054213) (lf 1026920777309962294) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890961617) (lf 8855464095949909688410) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326251) (lf 7453367386077380771848) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3506539) (lf 882809990501924884) (lf 1335435)) (node (lf 126456052375686) (lf 131956428857456) (lf 126456052375686) (lf 126456052375686)) (node (lf 100344827885064449117683724) (lf 125359358771258) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584194661) (lf 1130525562327777302) (lf 7584194661) (lf 7584194661))) (node (node (lf 647185) (lf 85769020735499) (lf 972867685371658276) (lf 647185)) (node (lf 4362477613) (lf 8486403079600620503068) (lf 4362477613) (lf 4362477613)) (node (lf 117112149942421) (lf 123158724706376) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 138002266783818) (lf 1728691) (lf 1728691))) (node (node (lf 1745045) (lf 9329000506) (lf 972885284000301124) (lf 1745045)) (node (lf 16711688377) (lf 900814488574951468) (lf 16711688377) (lf 16711688377)) (node (lf 12765570287955625001034) (lf 1080990361923141708) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3383707) (lf 101164196823048) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663781805736280076) (lf 15033524300) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8412670170696942895236) (lf 900819988146356278) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 1035953265735155812) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 5534689831825006821388) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 999903580947988502) (lf 9463472261)) (node (lf 58827831894059) (lf 1080990361923141643) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966989007) (lf 7822320312737077985344) (lf 14966989007) (lf 14966989007)) (node (lf 7449960527) (lf 137999715434528) (lf 7449960527) (lf 7449960527))) (node (node (lf 2214731789) (lf 94567060308012) (lf 999900283486847014) (lf 2214731789)) (node (lf 3959873587) (lf 8855392004271011168284) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470535) (lf 963880278534307912) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577781975) (lf 1130525565414785092) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145171) (lf 963875882702389312) (lf 936856480001867844) (lf 118209782145171)) (node (lf 106115691372703) (lf 1080958476085723180) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241869901) (lf 1080987070099226708) (lf 6241869901) (lf 6241869901)) (node (lf 3326223) (lf 7969741112153366380552) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 1026937269984591883) (lf 6375596055) (lf 6375596055)) (node (lf 5436416071) (lf 8412697182392592056374) (lf 5436416071) (lf 5436416071)) (node (lf 7449927719) (lf 137997836353544) (lf 7449927719) (lf 7449927719)) (node (lf 3293511) (lf 5682272791614206427148) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 3441023) (lf 6494019610548032061466) (lf 1368199)) (node (lf 26941055082509) (lf 774704902915325980) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085524113) (lf 1008922877649125440) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192107185) (lf 137999715713060) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1204243) (lf 900819990092513334) (lf 7969930279830390702118) (lf 1204243)) (node (lf 1499191) (lf 1026906484061798428) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 8855464086054305038408) (lf 48934106603593) (lf 48934106603593)) (node (lf 1711431637323710524) (lf 855760904141242376) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 972878684649324680) (lf 1116998269764829248) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1597507) (lf 9150566939844758159404) (lf 1597507) (lf 1597507)) (node (lf 12913148743045081579550) (lf 1080987070233444438) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3490077) (lf 8781442887394336833544) (lf 3490077) (lf 3490077))) (node (node (lf 1335331) (lf 1035945571099918422) (lf 1335331) (lf 1335331)) (node (lf 114912455598217) (lf 123158187737146) (lf 114912455598217) (lf 114912455598217)) (node (lf 843877) (lf 137998104789004) (lf 843877) (lf 843877)) (node (lf 3260753) (lf 828753600296828940) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 855768601528057876) (lf 548899)) (node (lf 125905692565637) (lf 1117012562409111563) (lf 125905692565637) (lf 125905692565637)) (node (lf 119860392116362) (lf 1080980466318344250) (lf 119860392116362) (lf 119860392116362)) (node (lf 61030076604459) (lf 137998775877654) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 954848892238331932) (lf 6272640672762163413028) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 8043645193033766928412) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 1117015865776078912) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 1130525563669954602) (lf 811059) (lf 811059))) (node (node (lf 1243008891726479364) (lf 105562444922938) (lf 1071953475719970864) (lf 1243008891726479364)) (node (lf 9076653869361651925158) (lf 94565114003500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564368585) (lf 1080983764853276748) (lf 14564368585) (lf 14564368585)) (node (lf 3187075) (lf 7453160220494521352200) (lf 3187075) (lf 3187075))) (node (node (lf 981871590588432522) (lf 1080973871060746312) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926681079912863791333380) (lf 7822284278442500816950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942040) (lf 9150621008329054142554) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457325) (lf 909801896486158344) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3342703) (lf 972858889278636052) (lf 1597603)) (node (lf 3288653833) (lf 136354475368568) (lf 3288653833) (lf 3288653833)) (node (lf 1695823) (lf 136354475212858) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 1130494776270176282) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187979) (lf 1080949681804935196) (lf 765703200816054310) (lf 1187979)) (node (lf 7583834161) (lf 981870486714155036) (lf 7583834161) (lf 7583834161)) (node (lf 990910679573217476) (lf 1080973869248512072) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 958549) (lf 138004682702958) (lf 958549) (lf 958549))) (node (node (lf 14295408773) (lf 136348770959418) (lf 130854232637510) (lf 14295408773)) (node (lf 32439015923739) (lf 8412616112101741101100) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765570287405265141786) (lf 1117024657037197388) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260681) (lf 6125057697579801018376) (lf 3260681) (lf 3260681))) (node (node (lf 121506572181645) (lf 126450682920971) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687899719) (lf 1026920777310109750) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693637) (lf 1117018059967381604) (lf 7315693637) (lf 7315693637)) (node (lf 3440961) (lf 6124985642184786214924) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 84667093221402) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 1117019160754192486) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 8412616123096857378880) (lf 16040845519) (lf 16040845519)) (node (lf 16108085478) (lf 16845832224) (lf 16108085478) (lf 16108085478))) (node (node (lf 3288473609) (lf 981879286095626284) (lf 936853187238428710) (lf 3288473609)) (node (lf 1466531) (lf 8486466129995403804700) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 8412697192288196706376) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147481) (lf 138004682096710) (lf 8121147481) (lf 8121147481))) (node (node (lf 12416376981) (lf 123158188351552) (lf 1071967769371164742) (lf 12416376981)) (node (lf 105565935550622) (lf 954857686116761644) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241755165) (lf 8855473099850629562452) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 828755799051681800) (lf 3277077) (lf 3277077))) (node (node (lf 12819095703) (lf 116557561544788) (lf 12819095703) (lf 12819095703)) (node (lf 4899528713) (lf 1035951071812173878) (lf 4899528713) (lf 4899528713)) (node (lf 61029808136231) (lf 1130500272620437512) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244363) (lf 6493947545257412608012) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13490069641) (lf 85771235328007) (lf 7453250302382673575962) (lf 13490069641)) (node (lf 90673421238059478307651596) (lf 774704904928591900) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1008921229322158224) (lf 9150539929242110165056) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132507057660081) (lf 1130500274633703462) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5570207763) (lf 963870384875814966) (lf 828759099868315690) (lf 5570207763)) (node (lf 1396180759362289702) (lf 8855473069064303984668) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1549287205854937160) (lf 9150620998433449492552) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2105581) (lf 6124985639985762959368) (lf 2105581) (lf 2105581))) (node (node (lf 32437673631771) (lf 109956263641099) (lf 32437673631771) (lf 32437673631771)) (node (lf 5570650179) (lf 1117015864433901612) (lf 5570650179) (lf 5570650179)) (node (lf 123710025162911) (lf 9150611998930776129622) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244321) (lf 909828288926007304) (lf 3244321) (lf 3244321))) (node (node (lf 11208532131) (lf 1080981567373705302) (lf 11208532131) (lf 11208532131)) (node (lf 972891882211803272) (lf 1116998268757737530) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8121016393) (lf 1130496974353940492) (lf 8121016393) (lf 8121016393)) (node (lf 3424597) (lf 8781397853597086302220) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 6272640663966070390804) (lf 1204357)) (node (lf 3691307043) (lf 125359359090788) (lf 3691307043) (lf 3691307043)) (node (lf 59928820162635) (lf 117654858416186) (lf 59928820162635) (lf 59928820162635)) (node (lf 13355938164705535279146) (lf 1130500273559961622) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 95118293049477) (lf 981870486713761803) (lf 7453232293481722200100) (lf 95118293049477)) (node (lf 7449485359) (lf 8855301932278463594524) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 9150611986836148224064) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 104465416757296) (lf 2023651) (lf 2023651))) (node (node (lf 14295408787) (lf 116557561364538) (lf 12752191558) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 864785691555921964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950553) (lf 15033253964) (lf 16711950553) (lf 16711950553)) (node (lf 3252619) (lf 8781325793804024987656) (lf 3252619) (lf 3252619))) (node (node (lf 33537319477275) (lf 1117002668079775816) (lf 33537319477275) (lf 33537319477275)) (node (lf 125908377182403) (lf 864791191127326774) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 1035953273654001764) (lf 1859683) (lf 1859683)) (node (lf 3408183) (lf 1071931485487415304) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 3359091) (lf 828753600967917590) (lf 1409359877)) (node (lf 401445) (lf 125353654567012) (lf 401445) (lf 401445)) (node (lf 7449747535) (lf 1117018059967332410) (lf 7449747535) (lf 7449747535)) (node (lf 15906676909) (lf 138001461231642) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302667) (lf 1116978478823964700) (lf 7969786164642314584102) (lf 1302667)) (node (lf 132503030833297) (lf 85769021128732) (lf 132503030833297) (lf 132503030833297)) (node (lf 990910679573102740) (lf 8412670170690432434248) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8121147447) (lf 138002266832970) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777031044682629126) (lf 105562176585792) (lf 1071975470918910040) (lf 10256777031044682629126)) (node (lf 11584825526706189451290) (lf 9150485875051465343020) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122610245001371) (lf 9150548947436481200212) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 8781388844198808289288) (lf 3244301) (lf 3244301))) (node (node (lf 990878240020267148) (lf 136348502523980) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768226848774) (lf 8412670160794827784246) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307497435301) (lf 9150666050922397696102) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195205) (lf 855765302456254476) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 6494001596149522546714) (lf 13221666949)) (node (lf 94569476931722) (lf 136347495776267) (lf 94569476931722) (lf 94569476931722)) (node (lf 12396716465226540220488) (lf 9150485886046581620800) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16040902862) (lf 138002668584992) (lf 16040902862) (lf 16040902862))) (node (node (lf 5436219409) (lf 1035922479140667403) (lf 7969876236634862157862) (lf 5436219409)) (node (lf 12416606373) (lf 8486484144393913319452) (lf 12416606373) (lf 12416606373)) (node (lf 122609976631447) (lf 9150566955237920948296) (lf 122609976631447) (lf 122609976631447)) (node (lf 140754200477880) (lf 1130534361910591562) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14564139159) (lf 1035933476472012864) (lf 1071975465952673862) (lf 14564139159)) (node (lf 175926223011872) (lf 8486466138791496826924) (lf 175926223011872) (lf 175926223011872)) (node (lf 15101305045) (lf 9150666041026793046100) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 7453250292487068925960) (lf 3277079) (lf 3277079))) (node (node (lf 35736342749213) (lf 1117009264881107028) (lf 35736342749213) (lf 35736342749213)) (node (lf 5973286981) (lf 9150611981338590085174) (lf 5973286981) (lf 5973286981)) (node (lf 1108016365720846502) (lf 1130514566271811592) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375437) (lf 7453178237092054122508) (lf 3375437) (lf 3375437)))) (node (node (node (lf 221195) (lf 774704900767711243) (lf 909828290133966874) (lf 221195)) (node (lf 97318390292621) (lf 8043600157037493141532) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898621072) (lf 963875880487796800) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1085498367919390896) (lf 137999849930790) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403094675) (lf 123157516566539) (lf 909828291207708714) (lf 10403094675)) (node (lf 101717107957927) (lf 9150666010240467468316) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762043093) (lf 963886874261880908) (lf 136903762043093) (lf 136903762043093)) (node (lf 210014640652382) (lf 7674512142180183867400) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 50031738724379) (lf 963880280480464968) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 9150611975841031946284) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708973726) (lf 1117010363385987158) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227943) (lf 1071957875511640072) (lf 3227943) (lf 3227943))) (node (node (lf 11476983971) (lf 1117010364661170262) (lf 11476983971) (lf 11476983971)) (node (lf 972891882211803272) (lf 123158724673594) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7584129097) (lf 138001058463756) (lf 7584129097) (lf 7584129097)) (node (lf 3178841) (lf 7231889365801174908940) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 104465953816588) (lf 548869)) (node (lf 1351717) (lf 1035947767908483083) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 1117002666804314170) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121098313) (lf 1130517865075179532) (lf 8121098313) (lf 8121098313))) (node (node (lf 1400971) (lf 85771235573788) (lf 1071961175254482970) (lf 1400971)) (node (lf 97318390243469) (lf 981870486714007580) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151123) (lf 8486484164185122619456) (lf 5839151123) (lf 5839151123)) (node (lf 958563) (lf 1130500274902138922) (lf 958563) (lf 958563))) (node (node (lf 14161207443) (lf 100064887128118) (lf 104465954111536) (lf 14161207443)) (node (lf 105015642841239) (lf 9150404810258172526636) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762043081) (lf 1080980466318344268) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249018081) (lf 6124994647185017716744) (lf 17249018081) (lf 17249018081))) (node (node (lf 87421711769747) (lf 1026930675263766600) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042021443) (lf 900819985864540214) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025212113) (lf 1080987070501879898) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195179) (lf 999903580008464392) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335431) (lf 3391851) (lf 104465953882132) (lf 1335431)) (node (lf 100066766635142) (lf 15033524330) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535388872717) (lf 1035947767908483130) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742821) (lf 1130514567211335702) (lf 7315742821) (lf 7315742821))) (node (node (lf 774704907278172292) (lf 1035913685262712860) (lf 8781442902787499622436) (lf 774704907278172292)) (node (lf 4362477615) (lf 8043681221830785957916) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726248130400518164) (lf 954873077803089992) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056371) (lf 1130525564072607792) (lf 2056371) (lf 2056371))) (node (node (lf 14295474325) (lf 126450682773515) (lf 130854635896942) (lf 14295474325)) (node (lf 136902151184567) (lf 864785693569187884) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909905947) (lf 1080989262411497548) (lf 52232909905947) (lf 52232909905947)) (node (lf 3449251) (lf 693629114103578632) (lf 3449251) (lf 3449251))) (node (node (lf 33537319477261) (lf 119856096297036) (lf 33537319477261) (lf 33537319477261)) (node (lf 1026937276696404162) (lf 8043681236124437119030) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15369789635) (lf 131956428636266) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 8191291192222633558024) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 104463671541782) (lf 4630618117)) (node (lf 58827026571307) (lf 1117018061242564708) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 136347495776314) (lf 7449731143) (lf 7449731143)) (node (lf 7584210991) (lf 1130522264061280282) (lf 7584210991) (lf 7584210991))) (node (node (lf 927828394321723526) (lf 900814492534374444) (lf 909828290939273254) (lf 927828394321723526)) (node (lf 1080969475564863632) (lf 1008922875233206300) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232775720983) (lf 1008923977697640520) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130791) (lf 138003609010270) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 954868683447631936) (lf 972888582937837642) (lf 14429642899)) (node (lf 4362575917) (lf 1026915279751970860) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956382669815962) (lf 1026943874570682452) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 7231871349203642138632) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 123159530496084) (lf 6375612447) (lf 6375612447)) (node (lf 4899528773) (lf 8486466144289054965814) (lf 4899528773) (lf 4899528773)) (node (lf 129757741613220) (lf 1130480481410842632) (lf 129757741613220) (lf 129757741613220)) (node (lf 3211591) (lf 7969660049559096819724) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 3359103) (lf 7453232287984164061210) (lf 581639)) (node (lf 59926672416811) (lf 774704901707366428) (lf 59926672416811) (lf 59926672416811)) (node (lf 132505178595529) (lf 1116998268757835840) (lf 132505178595529) (lf 132505178595529)) (node (lf 7583965233) (lf 1130500274499485732) (lf 7583965233) (lf 7583965233))) (node (node (lf 14026940553) (lf 1116987274916986924) (lf 1071947978161831974) (lf 14026940553)) (node (lf 101167016476820) (lf 1035951070067343388) (lf 101167016476820) (lf 101167016476820)) (node (lf 1108007568621101206) (lf 1117015866312949832) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 893021) (lf 6124949611188743929864) (lf 893021) (lf 893021))) (node (node (lf 101165137297544) (lf 1080969472745799744) (lf 101165137297544) (lf 101165137297544)) (node (lf 140750441922744) (lf 8486484153190006341676) (lf 140750441922744) (lf 140750441922744)) (node (lf 6376087639) (lf 1026943874704900182) (lf 6376087639) (lf 6376087639)) (node (lf 3277083) (lf 7231916385199915925512) (lf 3277083) (lf 3277083))) (node (node (lf 10625612834976808796176) (lf 123159664312331) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5436416009) (lf 9150666024534118629430) (lf 5436416009) (lf 5436416009)) (node (lf 7584145509) (lf 1130484879725854732) (lf 7584145509) (lf 7584145509)) (node (lf 3178833) (lf 7453223273088327909388) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548875) (lf 3539291) (lf 882782497476739084) (lf 548875)) (node (lf 15369281699) (lf 119856096428122) (lf 15369281699) (lf 15369281699)) (node (lf 981897982089117834) (lf 131948912148538) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030211084331) (lf 1130496974890811412) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 42334217805837) (lf 900805696709787676) (lf 936839987327189024) (lf 42334217805837)) (node (lf 792728653582860428) (lf 1080949679992553500) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 1026943873228505152) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 138000118366250) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 1116992771199516683) (lf 7969876242132420296752) (lf 1220629)) (node (lf 135802505322647) (lf 981879282807029804) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930389) (lf 1117010363385823308) (lf 136904298930389) (lf 136904298930389)) (node (lf 17248821441) (lf 855766401699463176) (lf 17248821441) (lf 17248821441))) (node (node (lf 8043492070650799079562) (lf 1035937874786959432) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042086981) (lf 1080963973643714614) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345441489) (lf 9150612001129799385178) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375405) (lf 7674728314962298044424) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597579) (lf 3539307) (lf 882786895523250196) (lf 1597579)) (node (lf 3288653861) (lf 136354475212807) (lf 3288653861) (lf 3288653861)) (node (lf 100344827939109294114947084) (lf 126458870415418) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194637) (lf 1130534358420930582) (lf 7584194637) (lf 7584194637))) (node (node (lf 385031) (lf 85771235967004) (lf 7969930278730879074340) (lf 385031)) (node (lf 7583703085) (lf 900805694495195164) (lf 7583703085) (lf 7583703085)) (node (lf 121510599237829) (lf 1026930672914759752) (lf 121510599237829) (lf 121510599237829)) (node (lf 1126035161941164210) (lf 138002669437008) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10537312389) (lf 131948912001035) (lf 114361557975110) (lf 10537312389)) (node (lf 2039993) (lf 7822320301741961707564) (lf 2039993) (lf 2039993)) (node (lf 12765570287955625000986) (lf 1117019159478976588) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3178761) (lf 882780298318970888) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663780156267462668) (lf 125353386082380) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1026937276495052932) (lf 8855337975369133785142) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 8855473108646722584676) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 5682263784414951669772) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 7674728322658879438870) (lf 10000343173)) (node (lf 58827831861283) (lf 1080990363735162982) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040730831) (lf 7896107289032050409536) (lf 16040730831) (lf 16040730831)) (node (lf 7449960495) (lf 137999849668640) (lf 7449960495) (lf 7449960495))) (node (node (lf 3288473613) (lf 94567328743468) (lf 1071957877524906022) (lf 3288473613)) (node (lf 3691405331) (lf 9150539909450900865052) (lf 3691405331) (lf 3691405331)) (node (lf 52232641470487) (lf 8855401035659521736776) (lf 52232641470487) (lf 52232641470487)) (node (lf 16577781943) (lf 138002265882694) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782210711) (lf 981890277923356683) (lf 972885277557702724) (lf 118209782210711)) (node (lf 105565935550622) (lf 1116987273641558060) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241869853) (lf 1117015867118256212) (lf 6241869853) (lf 6241869853)) (node (lf 3178773) (lf 8191102041038283653128) (lf 3178773) (lf 3178773))) (node (node (lf 10671579287) (lf 1026937272601968724) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 981884781439172662) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 1130493675550572552) (lf 6912794663) (lf 6912794663)) (node (lf 3342663) (lf 6051225687487578062860) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 3473791) (lf 828755800259641370) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 8043555121041219354652) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 132505178546321) (lf 8486457142587358347328) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363537) (lf 1130514568150859812) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1543675923) (lf 900819990360948790) (lf 8781587019075087368230) (lf 1543675923)) (node (lf 30239992635415) (lf 8855464061865049227292) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 9150611991234194735176) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105595) (lf 7231754255613330292744) (lf 2105595) (lf 2105595))) (node (node (lf 118759605059720) (lf 1116998268757737483) (lf 118759605059720) (lf 118759605059720)) (node (lf 4765294659) (lf 1026943871886327852) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195735) (lf 1117015867252473942) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522845) (lf 104465953783816) (lf 3522845) (lf 3522845))) (node (node (lf 2885984291) (lf 1035945568885194763) (lf 2885984291) (lf 2885984291)) (node (lf 119310502109321) (lf 1026926274868150330) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121098343) (lf 1130493675819008012) (lf 8121098343) (lf 8121098343)) (node (lf 3342673) (lf 855775198061051916) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342687) (lf 7969687075554907602964) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 1117012563684425818) (lf 15369281669) (lf 15369281669)) (node (lf 981897982089117834) (lf 1117009263874179130) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 58830516477995) (lf 1130493676490096662) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81000834017453136398098442) (lf 963856091224653852) (lf 6494001601647080685604) (lf 81000834017453136398098442)) (node (lf 1062946280693858444) (lf 1008911880116764700) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569923) (lf 8486529200181396406336) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 1130534359763107882) (lf 679987) (lf 679987))) (node (node (lf 10182981046450943836164) (lf 109960491499578) (lf 7969903263730184568880) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 1080958476085575724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885013) (lf 1117012562409111628) (lf 16711885013) (lf 16711885013)) (node (lf 3195139) (lf 7674521149379438624776) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 1117002666804314119) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 7896071254737473241142) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564942032) (lf 1080983764853407834) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522861) (lf 936823494653034504) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 999880487445512212) (lf 7158066364012550996100)) (node (lf 401447) (lf 1035953265466703883) (lf 401447) (lf 401447)) (node (lf 5436465227) (lf 1035953265466703930) (lf 5436465227) (lf 5436465227)) (node (lf 7315497005) (lf 1130496975293464602) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187975) (lf 1116978477548142599) (lf 8781415882289246978086) (lf 1187975)) (node (lf 91882494649641645491191824) (lf 123155771916316) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 990910679573217428) (lf 1117002666804346952) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023543) (lf 138001864179780) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 900825487650652224) (lf 972891881070067792) (lf 1237015)) (node (lf 1414163272303001642) (lf 8486403088396713525292) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 122610379350219) (lf 1008923978502946900) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326217) (lf 6493992579054663139336) (lf 3326217) (lf 3326217))) (node (node (lf 86321998758028) (lf 7114162187) (lf 86321998758028) (lf 86321998758028)) (node (lf 98530627489893313900199942) (lf 1080963973643862070) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778560549) (lf 9150666049822886068324) (lf 6778560549) (lf 6778560549)) (node (lf 3473729) (lf 6272559594774731063308) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 972862187813208090) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 131948912394251) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1071978771065200842) (lf 8486403099391829803072) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 131957436235982) (lf 16845881376) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 5435957257) (lf 123156845395979) (lf 972881984257458214) (lf 5435957257)) (node (lf 1466515) (lf 9150548916650155622428) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151174) (lf 8486484168583169130568) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693419988264583256) (lf 1130517869235929162) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14563860629) (lf 1026926277217255488) (lf 972891874627551302) (lf 14563860629)) (node (lf 12819284126) (lf 8855392013067104190508) (lf 12819284126) (lf 12819284126)) (node (lf 15101305051) (lf 9150621005030519259220) (lf 15101305051) (lf 15101305051)) (node (lf 3326229) (lf 855777396815904776) (lf 3326229) (lf 3326229))) (node (node (lf 14966579351) (lf 1080980467862077524) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852101) (lf 1117015865104990262) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143526567) (lf 138001058430984) (lf 131407143526567) (lf 131407143526567)) (node (lf 3260747) (lf 828747003226963980) (lf 3260747) (lf 3260747)))) (node (node (node (lf 900799099506311300) (lf 100064886702087) (lf 8781415875692177211418) (lf 900799099506311300)) (node (lf 90673421238057828838834188) (lf 8855211860285916020764) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1080978823360086160) (lf 1008923977160769600) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419117745) (lf 101166210785318) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1812127763) (lf 963870385144250422) (lf 855780697632538666) (lf 1812127763)) (node (lf 1396180759362289686) (lf 9150620974244193681436) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1549304248486510664) (lf 1080973869248757832) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2105565) (lf 828743704423596040) (lf 2105565) (lf 2105565))) (node (node (lf 50029859676187) (lf 109960491532360) (lf 50029859676187) (lf 50029859676187)) (node (lf 6644392003) (lf 8486529189186280128556) (lf 6644392003) (lf 6644392003)) (node (lf 122610245099679) (lf 8855473100950141190230) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277089) (lf 936849886690279432) (lf 3277089) (lf 3277089))) (node (node (lf 11476967587) (lf 1080981567642140758) (lf 11476967587) (lf 11476967587)) (node (lf 114362699776136) (lf 109956263641146) (lf 114362699776136) (lf 114362699776136)) (node (lf 991335) (lf 792710508083281932) (lf 991335) (lf 991335)) (node (lf 3473749) (lf 6494019602851450667020) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 828753600833699860) (lf 1335429)) (node (lf 3691372583) (lf 126458870685798) (lf 3691372583) (lf 3691372583)) (node (lf 44535388921869) (lf 1080981565829988410) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355929156955920744490) (lf 138001058545686) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 6346382602072256233604) (lf 981870490002604060) (lf 8781397866791225835556) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 9150449837458353291292) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 8855473088855513284672) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 138001461411888) (lf 2023635) (lf 2023635))) (node (node (lf 10537312403) (lf 117657073008698) (lf 111063426596938) (lf 10537312403)) (node (lf 12953526455) (lf 7896071249239915102252) (lf 12953526455) (lf 12953526455)) (node (lf 16711885001) (lf 131956428636236) (lf 16711885001) (lf 16711885001)) (node (lf 3260675) (lf 6125012661583527231496) (lf 3260675) (lf 3260675))) (node (node (lf 51129505521691) (lf 116557292929100) (lf 51129505521691) (lf 51129505521691)) (node (lf 125908377215173) (lf 9150449851752004452406) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913040483) (lf 1080989269927788644) (lf 6913040483) (lf 6913040483)) (node (lf 3424567) (lf 7674755336560062316552) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3391859) (lf 855775198732140566) (lf 2483101701)) (node (lf 303113) (lf 1080989262411497483) (lf 303113) (lf 303113)) (node (lf 5302214727) (lf 126450951569466) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 1130511268944838682) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 819749699509993516) (lf 8781442903887011250214) (lf 1695883)) (node (lf 132504104607889) (lf 1080949679992700956) (lf 132504104607889) (lf 132504104607889)) (node (lf 1761367) (lf 8486457146985404858440) (lf 1761367) (lf 1761367)) (node (lf 974951) (lf 114361960931408) (lf 974951) (lf 974951))) (node (node (lf 10256777044239291965446) (lf 105558217064459) (lf 1071978769453793374) (lf 10256777044239291965446)) (node (lf 1414162721943142426) (lf 954857684640301100) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224371956933029675210) (lf 1008926177526235220) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260685) (lf 6272640657369000624136) (lf 3260685) (lf 3260685))) (node (node (lf 120956816359564) (lf 136347495530507) (lf 120956816359564) (lf 120956816359564)) (node (lf 98531217821735768159698950) (lf 8855392018564662329398) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129757741859012) (lf 1117024657037197418) (lf 129757741859012) (lf 129757741859012)) (node (lf 3227973) (lf 7231790286609372577804) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 3441021) (lf 828753601236353050) (lf 13221798021)) (node (lf 11476942986) (lf 136348770959466) (lf 11476942986) (lf 11476942986)) (node (lf 12396576851988690042896) (lf 954868679756578880) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1974385) (lf 138003608223776) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 1035922481624170540) (lf 909818389160575014) (lf 9731940489)) (node (lf 12013838485) (lf 981870487788011548) (lf 12013838485) (lf 12013838485)) (node (lf 1108007568621101266) (lf 1026943873765376072) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1153058410315055288) (lf 1130525566220091472) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12416360585) (lf 1035933474257109003) (lf 8191327260602071187536) (lf 12416360585)) (node (lf 106115691389105) (lf 8855401020266358947884) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101304989) (lf 1008926177660452950) (lf 15101304989) (lf 15101304989)) (node (lf 3326231) (lf 8191120055436793167880) (lf 3326231) (lf 3326231))) (node (node (lf 35736342732817) (lf 1117009263874179083) (lf 35736342732817) (lf 35736342732817)) (node (lf 48933166948361) (lf 8855473083357955145782) (lf 48933166948361) (lf 48933166948361)) (node (lf 130857387704486) (lf 1130517864806744072) (lf 130857387704486) (lf 130857387704486)) (node (lf 3391821) (lf 7969687071156861091852) (lf 3391821) (lf 3391821)))) (node (node (node (lf 352267) (lf 774704907143184412) (lf 936849887898239002) (lf 352267)) (node (lf 130304007577771) (lf 8412535038512355262492) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728595) (lf 8855401031261475225664) (lf 1728595) (lf 1728595)) (node (lf 9445818464107209818288) (lf 1130514568285077542) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12013707411) (lf 123157517262902) (lf 936849888971980842) (lf 12013707411)) (node (lf 105015777091751) (lf 7379517379178834346028) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384981) (lf 981901273039798348) (lf 14564384981) (lf 14564384981)) (node (lf 25636552814) (lf 7969660047360073564168) (lf 25636552814) (lf 25636552814))) (node (node (lf 50031738740763) (lf 963880280748900424) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 9150620983040286703660) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708908190) (lf 9150666042126304673878) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260711) (lf 104462732017672) (lf 3260711) (lf 3260711))) (node (node (lf 12013854883) (lf 123159932780555) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1026930672914726970) (lf 1663051) (lf 1663051)) (node (lf 925797) (lf 104463000838156) (lf 925797) (lf 925797)) (node (lf 3227993) (lf 765688907164893196) (lf 3227993) (lf 3227993)))))))
set_option maxRecDepth 524288 in
private def p37829 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b945908b1f0ace3ac292dc44f018d39960318e951d1e39940e6925aa56b111473e527b81be49ea959c0fd2451483e05c80bd241d382e9598e0b1bce06646f54e0b8346066c70552b39c1a38c40d08deca5630cc41948350a5534aa41ab528fa51e384c0e18e14a55f070472881c3038a38dc3cc8e1aa55b04ec07b80ef1c154aae12980b324721e1a3c2c8550f0948961909224a5530c7c1a952a7908e1df2952c1d506020d5a951c7752543211c399529f80c602cc9318140a53b0374059529b90d21e8a94cc0c506ad4a5e37292958112104a949c5cb1b714a4606c80d51b994a3e0e281c91c614a3673f85d51d9d4a2e42b873aa30b1a64376918510794a269428700a50f1ac48f592858dda4614433528380ae027a940c8570f0d49fe0e1819b0166024c3a188550e7149f602c80a2a4f7020c026809ea4f3190461f52778de6054c0dc52758de6013402781bca4b3112c92c52738886111c76747258f9e02cc392874c8e3b1c74938c747016549be05983b90e8e49b642387c8a4cf01940338e7ca4b3020c929c6e50825484e1b984d5077d399e018825e9c2f18541b9852908151e6604292128e331e64920921f1d6a1c6470b8e889ccb03b407b92291c6d385e75a87990e321bbc03f8e1706d60d441a982ed061607040ec81d124b1385e75a87990e323a6a5b4c0890896031a38cd241243e01b437986e505fe0d5c11380bd018a07040ec81d1006a07b40fa81bb082e2da438c8e531c7237e47338e871d4e3a8c0cd852904d229ba38cc06324be385c732871904c609946f74e65853a396c7028e431db603640cd844924b9385e37981bb0dca37d47328e371ca23a4474a826d033614a45374b6983aa02f490f8e171c351e66036925303ea2da475a86ef0f3207040ec81d503a20dac1a882ed24cd49ae93180b28e431c840595269908e1d6a933c08324a2497c92c8e9aa4cb135470f5259853a387c72a8e3b00c603dc06c813b24b2498e3ad88470e8d1c8639087488f331bbc8fe47238e461e62930c1c9039638b292fc07d00fe38da92ac8550eb1494e929806d0d4e4954113525d80c648aa908d2110e5d496e26a8140a4b3387c7588063089202ca92bc06d16d30bfc113476790621d9a38cc2a100fe1b94221861516d2094c3c387190e8a02cc06c8e310a52397a70bc031245200d437280c503b2075420b8e1d1c2e384c7138e2d04c618542948b68a4a71a9c929925585fe0b8a929c01f0de2020c9288291240e028a928c1fd04bd493e1ac81e0a49b48ec3b8524b86be0bfc1a847218e421d7409d524986b20bb41a85247839204ea922c8570ec5490e07b8529030949063788293247f0a5c91ec08703ee097a91dc8550f8948e642b8744a46f06143b187670e321c843a287d7016600242025235a4221dc2919c6e5246302140c8522f8d4e1a6c035806d0632482a916c0b9058148ae05987158e861c543b881e2a45307448fb52278eba20c43bf522586560d42911c7732443215c3a84eb5a4420cac75a522186a20c8475a521f810e096a3c0c7230f014876435921b90ba209a90cc78101661c8c3a552138dca484a90bc73d0e3a1d4c08a5215810a484e0818194a42321543a1520f80aa027a906c4451da9482e0608356a4131414271520781720d5a902c06d240707d4113520186461b728ffc06d03ea08a28fec36b06a547ee029918ea3f31bcc352839f096947de37291f5810a06528f9c65d0f4303141a9472b8e561e828f8c4fd0dbd08060ff82010d5d1ca63948850a3df1ec41ae51ed82960c620d5c17d035547ae35c8700a38f471c3d151e985a60b928f3c6cb06461b7a8f2c7050db5478e0a584e4a3c307ec01b472d8e5a1ec28efc6c30e01477624491d4a3b71ec43cdc8690f35476619782e4a3af122427f91d58ac2474e09384b6a3a30cac09682e4a39f1ac436b51cd8d92142c384832d0dbd210642086988feb213c3fa51cb80b608628e4c80d10321eaa402c8691009471e4348848a38b11c42cd47278e4e1e7c17b51c3857e031a8e0c50f0e0e1b6a23ec86710d220da239c473017611f28dfc5bf0df212d28dec6c305e946ee35a84ed090212828dbc01d00660ea212cc08703ee0962681cd090c06340a7d2d1b71f4a0f347cc51b98e0e1b8a8dbc3e307a23e5a8dac0b9017615fa8d9c7cb236320c43ae51af817e030c01b51ad8dda207c427885e83f707e40fd86aea35719e48d4c455018d469e080849aa34b1a7435484e2a3471c2437151a18d8e1b828cfc37b06fa0b7c357519d8a321b8a8cdc44d08f5466603480e500ed465e3e2919590aa1f9a8c9c11b041600da273c4e70d3e13828c8c58b0b0e1bea2becddd0a52378a207c08906f2103a2bcc57d018a15e28c7c06901ce0fb403b440f8896103a8c6c6ed06b6216c42e87b2a317085c1078036a31315342018629230f14b43768805230b21a442c481d90ba20728c1c27123031bb43ca883b10c145fe356869f039e074418b517d8ad214d422186fca2f71534201853288db119423680c6a2f31bfc8bbc84922eb21a443351738e0e0ca48b8c51d0dbd45be085818ea2db1aa434f82270bc145ae6a684ef1ad945a635886bd0dad459e1a4834b16512a7654e834714ed4596246848f006d452e1668341066d43668a591430baa43628b1c2b10c6209c28b0c45b1a41) (ReplayFast.packedGroup 6 0x70403086e5032e078c3ba88470e661d6c929813d097e15e495a8ec12583162476284cb1d754ad61e78ebaa4a71bcc0c881bb05da0d4409b81db0aca034c0308071007e08d49298e9ea46b1d8c42b877303c5480e1ac8e3305da0d4473d4e3381a606440e080611c6608e471a807d25fa1d643ae885510621ce43a48e4d0166480c11f8e62a407064471a807d06b2034c05c82a71cea48441608df304c200ec9014e4da56a3932901c19b012138ce1ac81910de606ec9018e3300fa1bcc0c881bb00c2070471992fd046208d43ad88470eca03dc0cb9235030a14a49298ea703b23a7a929cbf11ce207647354e33832208d41188e331c7148d63798191037608d411892351cde2fc47515235818a02f492952038322065c0e080c5017a01843728e3500fa03dc97e875b108e1d940c29203082639fa901c5291c9b3a140ec8e7a8323074411c8e7b1c9a074c3cc80c5017a1b94984931d0efe4c5c0c8477f8de61a6c37786a500fe01ec0408df51d223a3c92c84d509d2165c4f34191a612074474581d125864c749018e4d03a2070406280c1017a01843728191032600c401980ed082e04ec3ae88310f9608a496c8ebc832301bc0c8923503a2064412381970382018405987430efe215498f877104ca078c729424785323a7a0c8c197263a39340b992f103a607443cc81c1018a0184379869b0dde1a940c882470efe02cc150824d1d921964339859709d23aec26a8c188eff480c72681c100c21d0c3a38855108e1dc43ad813b01de078c3bf4e0d86420c5a3bfcded25823832123c17325e2031406980d71cba37b492c93151cb506460cb930902e64bc40e881c100c21bcc377808b019606fc98f8261048e09a4059874310aa1dc40c8877f26430b841b3531f81964c749018e4d03a2070403080910e7a211c3ad813f09aa3aea98ec1d303a23b1a98dc43f1da5480e11c81d1240639ea98cc06100820f840385317888211142098ecea40708fc90153158c2a1e8c730520385da074473580c124054b662e492131d75493e2e48228a46b034c9488e52a41b11249064ee1816648d40f44e4d83a24b623bfc1c101721bc414a8e4d249e0b02325c29f03e201fc3a4877f0166088c2e4864b0cba48347705239802e02cc91c8716a62720543c5531186022c52981c1f726051efe42387be8f9f1ebc3e7530f810609f412d530d8e8a02ca8cac0b308c646543a147518ea20452956c6e5255a04ec04280ed03254c2e0e09233251d4c260439250a60f03841605305832e066c9088dfca607021c13d825ca4af07d492b530180c2032c048807125ff4a8439e52fd81ee04ea97dc1d106a5094603f8250a5f3194c97bc6a30d36176a0c8c0850de61b9416080b901c206448fb80fd037d4bd619082e4a5e70d041ad52f18dae4b8403783210f321a9c34d816725660c5a977c86b0f4b21743d252ed80c2034c0e281e102764bae934877488cb1bcc37286ef0af2160c232859aa5d31bcc34d86ef0d4a4baa971c7ef0f5e1d02719cbf11c654b8636b83211c7548460419210a5071bcc0dc8a5f15f6382c908c0e1050e4a0a904d2dd0f6935ae376884b10ba216a63ec0b3242201c261cc01d009a06fc0c94b9d8dde1bcc2ca869b0d4a138c70c8e851d06131c6b5490582aa0d9a3d1c6730cb11ca639487f88daf1e8c36b892d0dca1a9c4828b151c7a2e7470882e9065630e4546819101720b0472b82870346380261cc6f3037e2fc6070828705812e7649686e525c12c561af8350920b241417092250dae1bc471e92e91d3e4b045f88297055a2c52482c6d70d4e0ba49128e9f06560cbc5f88c47055a2c54109860318711b5e36b8c7d120a2e7263ec6d725c624141a88ea925b604dc1978ca318fa15948f5886b10ba1e9495f8603068632641098b2698fb1b94644869b0d4a3b1c2b38c7d2412324a95ec6a725794bae263856509c616546b552e38dae1a9c17182e906564b8a974c6a725cf0cac17152e38dca0d444b28e3d25c3046c0928192a5a721ac403c85d100d241619587a38d4e4b4c75446d786b20d041a892db026e3aa436b82cd06721e8c3d387ad10d2213c3dd87b10f3e21cc426832f12092f2615a835a920b477c3728d990d361a942b285671afa48246d4484d8d7a0bd411b835a8daf1b945e7890506b20d4496d81371b8a0d0434d86a525c22f9435c92e306720cec0f982d125ce1ed43dc884f0f76213443986d723d613ac2b2856709c62f22973c06306b60d7415682a7038a094c09d92e5a4d21e22971c6b90dde1bc43d187ad10d21eec3d8887306b61bfc15282b50c7e19ec5f152e186b24b7e1a8832f1d5147be95f87a310d247ba96ec84f10991d2e3a580b2a5b738f496cc7991c414b5e3cc8e3a8fe721743f952d5824a0b92969c2e5256638ea968c32b06cd4b3e20b8ebca59b097c745472d86b61cb43d152cba52e3af2964cebd08863b22963c08504b54b160e883568f33073c3cc52c1810a1b9496052c3810a1b9401d803d1c023844960c0fd0362064a95fc2cd0671219e434886723d51d463a888570e614af695982e4a3fb38dc30a8e42963f489415286ef163e47f295dc57d1b954ae63418658963f489490f82a50d361bbc35281c103a207540ec925f06d60d4427482ed163e3aac7588445054e0acc70f8e3b09aa4ade07b929e963f)) (q (ReplayFast.packedGroup 6 0x11842018419083e09547668e0904c249f26fcc0d5019637e2924c5292492113c32c8673252e090475152498dca492494a92490cb24c5c29480390de61bbc75e835326964d242cb8922a6971bbc3788682a693470c1af922ea4934c5c29486f30d361bbc35284531d9e492427483b309aa165c60c5341846a3a8a999d25104be39fc0fb82311cdd4c5e0be8181262e4ccc71680391d8e0d5c1a982ed06b24bb472f53378052031a999c6e51d924cca131c263163d4cce2949317030205f401c83b31d7a0d5c1a982ed06b24bb472d5317a62e3b1c994d2a51d614c8e22786a30d360d5c32e830b0bc14c5e29486e51d92492675e92a51d59483e043825f006a1b942298416a407178432e4ec98112114c2094e8d8cb23a843398ed09c471a9434d84e90dca3b1c7108ec91d82380426a92591c46358a71ccec71d823804294931683233a546fa8e930a52496474840398322035406980391ca64ccc92981909c3b492c7444e17a6123a223b1c74d01650ece71685291c4d06460c881d907663aea0c8c7631c3a00e40c881db24960ecc75547638766075475d43b3832200e4984925f0382018471c93370766392c71b9341054202ca1d9ce3900724c243728763076630a470b81d91d163b249a78e238c2a3af270bc6e50ec60ecc6148e171c720644351869b03b63ad432485db184d0ece3b18e170382483c71181d924060ecc7104e239c2e4cdc71c819100724c2492f81c100c2076c75a8e2301660a8474680f71c35388e711920f9c2e4cdc71c817b241e076474693228ec74d2c70b93371c72064401c930924be070403092490ec602cc9a886e50d361a9427481db26923ad23b1ce171c3a064401c930924be07043a288570ec6061407b93291c4149269a58e17266e38e40c880392612497c0e08061030249240598e8d26a30764927ce8b05423b22746c039261206440e080c5017a018437281db1d6a0a8470d8e9509aa14a49a38e910eba105c418836d06f21f2c1db83c91d1949260e0874310aa1dc471181e32405388e3a388470eb61d0c42a87711c2e387401c8191038201840ed924b1caa388c0f0924925f9388e70b93370072031406080bd0dca38b42948e27082e493c1bc8e229c2f4cdc71c819100724c2492f81c100c204dc0ea931f1d163b2415080b30e8a215c3e9934f1c2e3af29a7c19100724c2492f93370382018471c8ec91d160a8405980c5018202f4372934d882e493c1bc8eb6a69705f40bc920f03b238e49078eb503aa00e498486e50d361a94274932326930a8470d8e9509aa193c6b15323a41e075470e803924964cdc0c8930924be070403080b30e8e211c3ad8e1f268e1354758520f832e4cdc71c8e1d032200e4984925f038201847458ec91cae0a840cc819b0166384470087452422483c42b8e6b04c21c5c3c39322a6834cdc71c80390322031406080bd0dca4d0420b924f06f238fa707ce510332383a9a3c06102794d1606280b9017a1b9420980a11c0a14a47045343803e08a29a0c03926120644978933fa3fa392a99ec61508154cee05c80bd0141493e3a388470f920db401a80610792493c1dc533985da089a99bce39088e4cd675a8ec89c73387406280bd0dca19643398e39087e10e42098ed69c73387401c81911c7238f49258e3a9c7338e472b8e1d00724cce9258e54a59b480c72f4e3987aa387406286590ce6197c32e85c900c238e42b281d9263e3b04966933187724cbe3e2932d90aa4cae3f38462a59b001c00a92cc9c73387401c8e391d8e4b3e9258eb09c730f5470e80c50cb219cc32f865d0b92070403092cf03aa4cac07b8e38a59f031405e86e51d82118c3f588470f920ee41b68373259d4cae70e80390322076c994d24b1c3d4c9e95087ea9c7301849934e1d807206440e080c500c2090471c8e9f03aa076438c8e1d1d4e197407b85c91d420f54222932789aa04f48d983bca64b4a5c767532380724c24745819124be031405e80610dca00fc0f7801704a60db430a92cea4e749cc76a843f1db94c7e76381d71c414c763a180b2a62f496475e4247848e3a2a98ac2391cf54b662228eba807308e401c81d51cf54ad676482a31cf5494e0698e56807300e411c8e18a46b02f40f681f104be386a01cc2390071480e0ec8e569c6704cc25d473390ba20fc34c40399c9e00e411c87331c660bb458a8e789c6738cc11c81911c6a034c0e0806125fa1d6442a877103d11cce11c82411ce900e671980d30322070403080391cf608d471e8e9f01ee4bf49768759032e066c42a92b51c021cbc0389211007e39aa01cce33007239ea1d9c0f700fa48d40c140398322034c0e080610de61bbc71e807d01ee00e40cb81b90376494c0f0805506d21dd43bb930f108e20c474587330eb61d2414f813d0166480c03883b31d75480e05c80bd007e39ac14380a29c670d6471982ed06a2480c9298038a59b064471e80f700fa034c06280bd00c21b94038872f10aa1c4c00b836d082e3af41b98eba80734ad496680b9017a00e401d80a11c014b360c88e3d01a6070403080710e66211c3ba92d8a58302f40f681f125994ad695a8ec1032238f407b813703b6034c0e08061258204f43ac88550ee24b660f180b9017a06640cd8e111c02015405052c18dca12fc9608578a4a7064417683511c7a03dc09b81db01a6) (q (ReplayFast.packedGroup 6 0x111c93c873ba65e0ef2206c4470dca1d1c42387c9076e0ef41b6840d251910761e7817b24064cd4223869b0d46179437281910072160c25f807d00c20dcc1db87c50f92215442387e70e8e118c20e85d382fe02cc1519250883b197c3218c4082f7064422a817b1d7610747508719046a39f220ec039266605ee0c88455089a05ec760841d1d4a1c6411a8e80883b00e40c8844d02f63b041a9835f1d5d05ee0c88455266a114422684350aca01f403086ef0de20f3c0bd82a10e7619fc70487191d7a371474f85250c2a1994622817f066602cc3a1874710aa211c3f387c908c2498420e85d3251138260c88455089a1bbc378873b0cfe4cd40bd82a108a210d403e80610d461a6c2f28ec90c2a3034059817f1be731043218c44981b1d1c42387c90e8621543f383cf24c2175473a866508c51cee0c884510e76303475e924b1d593036606819108aa4cd40bd861525ee3822606c73b0322114401c817d0302303475e835706a60bb418583591cb64bb47134c0d886a01f40c88455266a05ec150806102fe02cc3a388470f921d0c42a87e7079e398a39dc19102f6114401c873b181a3af41a9835f1d5930360c884550d361a8c2f293350072185461f85d51d451cee0c88455266a05ec1508451086a01f401c806102fe02cc3a388470f921df492881f10baa498411192491d7905ee0c8845502f61cec98487191d151cee0c88455089a1bbc378817b0cfe4cd422884350d461a6c2f2873b181a05fc6208def8baa39c473a4c41a4f23102606cc0b1bde3b22605c29d054639d239dce87046a39ca0bdc17b26123874745417b8322115499a8451086a02fc03e803900c21a8c34d85e50e763034605817b261e39cc1518ea7255e1c920bdc17b038637b2605c41f18153036748928d1d7a096c93c835305763102605cc0d0c92302a39dc43500fa00e40bf817d1cde1cec0bd930f1d160d4c1af8e8882f7064422a933508a210d46fa817b1be539be0c88455266a114421a8e911cfe05ee151817a8e7700ec20f80930e76215c3f48e6e9cc301b406347878d461a6c90185e51cb6398472786150f0d4836728930f1bd9480e351869b24053b661ed845e9d9f4a8c0f44e8387a60f3c76c85891dad209e413885d10d61bf2737c3cf08bd104e04484510825398e930864308c537be03e8def1cc639d2736ce830b123a02731c08704be07dc11d8e629bdf0dcc03080b30e8e211c3e480390dca175493083bf097e160c226871d846a3a920bdc08700fa01840599303261e096c12f826103da05ec767874510ae1c5c3a188550e7201f40308e6d1c0600fc38e417b80fa0184059874510ae1c5c3a188550e7237bc01f82311cfe37cc1b9817a9bdf1d1442b87170e86215439c807d00c239bc6f78373007605ee0bd80909d4f00e403086e506e617541df9261097e3a4c71cc44d0b0537e66fc8e389ce31bbc37884590cca19fc3248c449c13172c61f47878baa30fa0c8c78703223b1c7048e399d0a4b3c38c4e09832237e66fc82351d4d37e601c8e0906a51c767668091080205ee0bd801683231e1c01c8e711bf2064406980cb01ae38e498b8718832306443c38e711bf24cd41508089241a072c03e80610dca02cc3a388470f924cdc38c8ebb0e3a4d2c76053378f0e483403e81cb032239c46fc9335054201840598747108e1f2401c8c1d266e4d3e760924b1d5d3b7605d82c89bf339c401c8edd01a6035406b8df9262f307472e4edd83221e1c99a82a11ce248340e5807d00c202cc3a38847262e4d043be87c901121b9438e8edd2697112c20953419cfa08d475053178f0e483403e81cb03224cd4150806101661d1c423877d0f9239c401c8c1d262e4cde01c871d26673aec1a9932986be3aaa98bcedd1da1494601c8ea39cf63a8c1a9524985da0d5a60ec0890dca307276ec2a1007201847408ec103e217541ab82ed0445307622580e9266e105a38ec061079e02243728567076e0db420a41919ce21e1c90681cb00fa00e434d86a5266a1c749848e8f1d160d5c1a9819105da0c2c1ac8e1b09d2394407b84d525da4a7c0be864f18393a5e11a8e9e8e3b1c7474b8e709d470d7c73c4e978dca02247514e658c82190c93c817d15e51c767388787241a072c03e80611d2e39cc74582a303221c743ad803906ae0bb47328e1b254a3a2276dc5af043137e66fc92591d49064604480390192035406580d70322097c01380c708963a949878e069d9b00ec04a4ea384be00d420a4e718f0e14a476e8ea31d220a8490681cb00fa018473880b301a6396a738c529039600e40308747108e1d6c75e835706a60bb47388ecd1cfd3a8e2948ea29d934d0473f4ea3810e4cca738c2351d5a0d7c75147878dca3b243c3844f2492196433982411d4d1e1e9248edf0f0e39c474a8edb1cbf070c72f4edb8cba17249248edb00723b1c1ab92511da6498621b806106e6498293ec06124c30f3c1dc4e71a492021c7384787a4923b7c05f80bb1da63b1c7388e950f0e4ca4930478780720d4c1ab83cf24923b6c1b9843701ae4c5c03e806124a20ee42e486550cbe1e1c14c8ea71c130d7c7584787886e02cc3a1874510aa215c3f387871c1149461768edb086e035c03e80610f921f2c42388310e8e1d74059829f1d0a3b3618592fd076539c6928825f1d0a07dc1188e709c13) (ReplayFast.packedGroup 6 0xe41ab830b1cda01843a388470eb639fc71380f709aa04f273fc747108e1f243a288570fa60f3c38e873b00720d5c1858353017602fc036817700fa01841b99261076e10142e484d5083e19549a18de91bfb0aec0514d5f8d4a1a6c27484590dde1bcc2cb86e51c3613546af471d9d7637f439d817700fa00e403083cf1d0e072473e93351c42114475e83730e3a1f5442387c91cfd3a1e39d93091bfa493c0bb807d00c202cc743874510ae1f4c763933508a23af41b9871c9d0f0f3c6fe873b02ee01f401c806101661d1c42387c9266a3a1c73fce7f1d513a1e2b286e50d361a942748e2109aa3a0e6b18649077939fe0368303044e08b401885c902a212fc1de4dfd88aa39f46fe8eba9cfb072c7634e7188b21bcc37785971ce137f6229845508b21cec984817700fa018437986ef0b2e37f40598e718dca308c6c2824d1d1537f61e7874310aa1f9c6fe85c90caa197c2314e5fa5fa38b26fec747108e1f249308ebc8e7700e498a8dfd086a1cec9018eb5088e3b4460e92728e7710d422c84390e761f126fed31500720d4c1af922f02ee1b946fe8e5f1ce23a040748c1d0f46031c73f8eb5010e283c30a8e729ce34c5401c835306be39c47554e758f463aba738ce5f1bfa4c5401c835306be48bc0bb86e50d461a6c9018eb50bca17547578a0901d2031a72fcdfd262a00e41a981770de61b9437784590e76165c6c28a01269219646c386411d69395601c835306be39526fed31500720d4c1af8dfd038639526fecdfd262a3ad401c835306be397c73c4e6988b21bcc37286ef0b2e36143248d829cbf00e498a835306be0d6403e8061054602cc3a1823110aa39547348771260a07826fec039262a0d4c1af844f1d5e4c5422a8e5f00720d4c1af8dfd1d55397e0e58e5e9bfb4c5401c835306be39e498a845300720d4c1af807d1ce20a7c2e78ead06e6498401c835306be05dc03e87c710ae1f4c202841f1d124c3c6fe4e7180720d5c176806101661d1c42387c90efa173c93e8015044539be320932a9c9f1f1c704c8570fa5311604380c68f8b10ec769425b810e096c3c3c2bd018d1c7699e84051d16107c9878e008e331f1c3e48857108e1f4c3a384050166107c14f81919c024c3c745417b80c21f120bbc039032205dc06480d301aa032c06b8e571ca637b41a980831cba0d7c2268c4482ef00e4377871d02ee1c641a9835705fe0daa0bbc71d0f0e05dc3728191007205ec2bf806f0e32492c1ab830b1da216240b7471d8f0e05dc3728191007205ec2bf85830e32382438e85890d361a9427292a51d551c7638e8e809c131c643728191007205ec2c186a70d360d4c1ab835f23d937be01c83530dde4aa41b5478782f6064437280390b0605dc3c38c0d266a10f498484bf00fa1c641ab82ed061639b4620ce8f1c4a0a8495b4c0d88b200e437786f10cb23aec1a993290d051e1e22c8177032200e40bd871926821cee372857f0b061bcc353869b0dde0d4c1ab859b06be136c18c471982ee3aea2e9c0b324c604f2206c6ef0de24ae20bbc1910dca00e40bd8583097e15fc03e806102ee10342e9873b266a1c642238e9f0f0e395c14e83d3038602cc3a1874710aa211c39787c90f8b01c400383b68e771b940c880390afe160c34d86ef0de21a9432c86830b12139499182411d3d174e206817702f6064403e80610e764cd422385d318161f2442387470166070c72982351c9d1e1e76085891d891cee0bd9202881b05dc3728191007205ec2c184bf00fa018421c83cf081a4c2420e93350e323a2c74f82a10cca118c3f587ef108e1ebc3e4874d077a02cc0bf8e70881b0f3c21c81770dca064401c817b0b0612fc03e80610e764cd4605878702fe02cc606840c8f0f1a6c35185e51bde310239dc3cf00c210720bbc6e5032200e40bd857f0b0601f4030869b0d4a05dc94b873b0f0e4cd49398c03054239b40598e091d7a1f1476b4e6d82e6070c9478e5706160d5a704c37300da12fc01c80610de61bbc3a388470f920edc1df83c107921724114801f005a00d473080e90b363b2c27c83a898074c24372857f0b061a6c3528e931d161f162c48357061613923c3c6590ce64d3a39dc17700721b940c8817b252e4c242c184bf00fa018421c83cf083a4cd439d8ebd1d220d5c1508e5b05da0c2c0e192b71c4d1cee030817b03221b9401c8583097e15fc1e7841d266a10e422c807d0de61bbc1b983b70f8a1f2442a88470fce1d1c231845f0806191c059817f180614042cd441d8872196432e865f0b921cea0bbc17b032201f401c806124064cd4223841d1c12174c3e488470e8e02cc0e18177262e396a0bbc17b24064cd4223807d0072107470480610322174c3e488470e8e02cc0bb817f03861f1442a873902e61bcc1ff8787241a022c01d8093080606ec54645d3888e1b9401c8583097e15fc03085d306da0dcc731928d1d060ef2731c6e51c3b022420b4e0985420a8c95a83531ce63a041af808701d2311691780c68ba7111c37280390b0612fc2bf8061076e0efc1e985d51cd910760bd9203266a111c37281910072160c25f807d00c20f3c20e840d0ba6175462282a10166070c72745d380c205ec0c886e50072160c25f9203266a0f3c20e840d088e1a6c35185e500fa174c6204c458dca4a342ea8089082e39cc01a825e9883)))) (q (q (ReplayFast.packedGroup 6 0x395a232ce7b04b64cd475d85d50d361a8c2f280391bb205dc12181911d7a021c12f8027261e1bcc2328d0b1d82054c20f81bd1c162aea685c0e917871134063425b9c7a05dc12d84551abe021c12f824300721b9434d86a51bb23af476081911d8e3aec232841f0a523884274871989aa342a12dc08704be009c12d865888cb00c401386a70d361a940ac83151c3e05420bbc6a30d3605dc2328e511d7a39ec74593350c2a179475d8c0d0baa05fc61f44659c7a37e473e41779d161c64728869b02ee00e435186a50bca376475e8e7b1d764cd403480e50baa18546068c3f0a5205f47638ea915e649d403b816509ca119238cce3d02ee357c353869b063a497c37286a524ce480c6fc843509d23af473d8ebb1d8e3884760837309aa14a45e18221077e381438c417782ee38bc7284e538de61b9437785971b09394699f92e09c5f389c71781591d5938be34d81770d463a2c71385e51cf63aec99a85d50c2a303461f817d24ee2bca713c0391bb105de9018d5f032a38140bb4e1f82b6137a702cec101b6395a6f7c0391b9a036c6ef41959d160a7c73d4177a4be05dc0ca44178a523ac20cac43524ce02cc3a188550fce02ec6af82c90cbe3b0475d83cd08c505de3778367007205646ec4039832a105c01c835705fe4af40ca8177082d1d564188754882f065420b8dee9bf31154901417780720d5c17f81771c7531f697d92c506be0c6220bc19502ee00e4353869b06a60d5c1af92d7063106560bb80390dca38f404281950066105c20a8ebc882f05dc96d8e3d0dca021401c819501da0094018841718fa02046fc8e7b2612091c70b8e05038a395a702c0611c0a02ca70bc43f1d7538160308747108e1d6c99c813a9bf3105c74b44d389a638ba66cc46b0d0531f606980d51ca5105e0bb92f1007201843728df91c7a4b6c99a8085032a4b0c0198cd900fe0a8430a8ebd082e3aec21a844b08a2385c7608ec7079e073463e44d38c2a386a266c4d3099a46126fcc17700721bcc3728d5f1c2e38f476080852466065401280fd1c0a05dc96d8e3d2586018421a845308aa3af47638ebb06e637e2702ce05018d385e06980d71cb9381607081be9bf30f3c26a8071076e358e91d872e9abf113c3d14cd982ee00e43728e3d1d1631060428e670329307603080810e4a49820bbc17701a603547298c1d02ee034c72a4c1da4a605da606ce7b266a1b94351869b0bca3aec2ea8d90981702249a54177848205da601c6a30d3617720bbc1771806489474d4c0382ee3a7a39dc7cf076d1c763728d970c92364a327d2b518163ad20bbc17700721b94152873b00da193c21a871d181a3a3499a8443180603a4063864d141d303638e8435087e300c60e87a324e5300e94b8ed68e3b10d421c84372649193e39d80391cda1c7439d930900da0a940bb807d02e600e403086f30dca193c606835306ae0d64176830b18063a3475a8cd9054202cc3a388470eb631040748c1d018e020c50781bb0c2a227c72d819b1c09336601c8e931ca2386c07480f7018e4bb4041819b1be9300e03e80611d1e300c15080b30e8e211c3ad8e7e9883018497e8e28981b193c75d4c039daa113c768464f8e3a1cec0bb807d00721b94606835724960bb41858c411cea3ad46af80f70c9e37e42c18c03097e0a8494f4c41981a1cec01c835706160bb438e930902ee01f40308c411d6a357c3278df9089a11447498ed705423362327c69b0d4a1594274864e9abf303439d803906ae0c2c38e930902ee01f40308e291c3630741508e2719b302cc7508e090e89193e03e86e501ee13546b1864f253d310603e86f30dca1a6c37786a508aa113c66c859709d23a4c7148e8701ee13546b1824d253d303638e873b261205dc03e803900c2303462087a31d81336622a844f1dbd303638e873b261205dc03e803900c23034620d24f01661d1442b87d31d163b0499a8c1d1d423af2606c44f1d811c7639d80391cda1c7439d930900fa00e43728d5f06ae0bb41858cd91c3e303475a8e170b0612fc6204e1780fa018474a8e5f054249aa66ccd5f0e7600e41ab830b0e3a05dc03e80610dca1a6c35283cf1c2e387c7518eb51bf20a842c1857f016613943a1850110aa39bc66c4ea3a4963a8c7584e1f9abe385c39d803906ae0c2c176835324961c7422c930902ee1bcc37286ef0aca387c2cb93351d0e19649a482bb141e092c46a4d5f9d761c7439d930902ee01f40308d5f1d4a493c059874510ae1f4c74593351d424b2a752cec71d470f3c01c80610dca160c25f841c9abf1c7439d930900da05dc03e80610dca357c92780b30e8a215c3e98e8b266a3a8475e80892699357e1e7871d0e764c240bb807d00c2196432f85651ce2465238ec73b0e3a492c6af8eaa9cff4bf47124e5f80c2397a70fc07d00c23a2415080b30e8e211c3ad92fd1c3d357e38e873b00720d5c185835306b239b4925930902ee01f40308e7f1d6a357c6fc84511c2e0a8405987430e8a215442b87710fa63a840f48e5a9d430dcc99e4e178e76492c70b4d5f879e05dc03e80610d361a942b28d5f09d20a840598747108e1f249328e838dca3a0a73fc71d0e76492c22a8eb10e3a1cec01c83570616115422c86ef0de6165c736930902ee01f403086e51abe39fc0598e87049a3612743c6e5184539fe229871d0e76) (ReplayFast.packedGroup 6 0xbc4199804d02be3032199c17706be0d4c05c82c125c2076415286f30dca1bc435281bb052a0144958816502be4a0c25b8e0b0d622b2c54d8a8d15be2af42a58341268a10948c642f185da02cc0bb835f06a6076401c8dd12576096c01c8bf10466373a12dc0391b9a4b8437986e50376371c0cd8ade816706540bb835f06a6076405e9311251e133404086f301664c0c987921f04be06ec130801f048e057c9568e0b0eb21d6c42a88470e721d9412d8e3124864b3212dc26101020ccc6f5825b05e10cce04080f7030a4d1420182f1819a025a123c0391b96373495d8dcf1b8e03dc022819b019a02440c28739032321543b040b382ee0d7c1a981d90de61bbc0598191053e18541268e351d0a3ad42948d5f0b2e3a1a0c8c17706be0d4c0628e730546480c75a40b382ee0d7c1a99311251e02f4123819503b2020417886151d6a357c0c88e07016638c49668e5d1bda057c07b84410a52107c7059236832305dc1af83530de611940c840b3818a4a3c26686f3037638040af92ad0eba20c43a4864b1c9a02ca178c6f30dca1bbc71b8e950a5205940af85950372383c56c4247807237446e9829f0c2a0ccc6f2419582ee0d7c1a981d9018a02e4988928f099a0a9404086e51c32384c70a8dc3246a38b41d98441058209841238e1b032a0a7c644825318520d043c4878b066a0d6c42388150f661df43ec885d0446102c41f86bf06ea0ddc34c424782ee4c441af835303b2384c1d98dc31c2a0a9437986e5261e06ec6f4819b152a2a1c55a8341084a108c8c641958102386c269829f1abe197471485c901b6486411141779d5206540bb81730072106c984824725b6376475e8e571d3e018c0e2815f0102036470880ef02ca3b1417881d31d8e185c20e42f182ee05cc96d8e57032a3a7c06c8ebd010200e46ec8745038a018c984824700da02143799233032e06fc17880df1d8201dc8c783c109863adc75d80b306e2132c39d874c8c2f110498d44c380da10d4063441b832a05dc3cc81730072133496d8dd91d7a39ec72b8e9f038a1d140af808101b20a6c70880ef02ca3b1420d923303a63b1c96c841d898e174a20dc6f30d4a12dc7628e571c2239ec14d80391bb2071426686a30d36065c1788ec1231e3adc75d85e109ca127c2e784cb1a710bc606c80810e2a2aea09dc0ef027506560ca81771d7a3aa401c8dd900da4c24745817325b61e640b28ec505e2357c17793351d8e185497442f182e64b6c01c8dd90e8a01b4072815f1c2203bc03b83c11cae071403193091d163b04702843705e21b5c113861500624cd48fb80c503a63aec76384d508390bc603182ed064a04ec16487590cbe4cb2177c08503a6342a0d2c0391bad06560bb8ebd0072376404286f30dca0654987825f0062064c0df815f1d51065601c8dd90e8a01a407280770782020472b817325b6071473d8799099a1a9c34d831d0dae065474586150c26185c99a8d5f1d82381421b80b30e861d1c42a88470ee21f9c3ad8ea9086e071401c8dd91b8a057c0b28e111d8a03bc09d813d08be078c17782f10986106c0d291848e8b013c04286f30dca30e2266c06300ca3862199c08100ca00e46af8ddf1bde10dc0598747108e1df4199822303da07c412f8dd2866700e42e78dda82ef38f40bb930924be282c75e8e8b06664cd430a93351d3e1a8c34d86ef0de219ec2ed8ebb0cc64a4a199ce9f1cae03640e180391bb24c241238e171d76019c1b980b30e8e211c3e48333089e19742e483b9078e47ec75b43339c2e395c0e18e9f01b24c241238ebb00ce02cc3a4883110261d1442b87d306e63a2c6e286ef0de61b94760840d08aa165c76385291ca61014611856d0c26185c20d8333066a1332711c145021938860fa82189c3f05242724a0b82ee4c2403680390d461a6c3788e1f1bb23af474593350c2a282c75d85db0452172c00f81f5231e39ac2e08eb70b6e36b2505ce1f007237647108a0a9af335c43018d789c431bbc378867901ca1bcc372869b0dde1a94164836702b205942cd84e50af1387e5058d5f08aa196432e865f0b923af470b8ec11c0a3aec0338373079a4cc2703ce011cba03446f64e0181b603347034df9879a49ba505c1772612497c03680390dca1a6c3528e7d1bb23af47458e571d8e039422085291bf24cd492786151416394c22c8ebb1d421f543e9884710ae1f243a280b3019a3804711804d00ee056c1e08ec509be13147414df99d8e110401c8dd92612357c7608e051d7639c403380b30e9220c4409856d09aa1314710815b1d8930360dc80a082ef05dc6068e7a987f01a40288076981b08dc74f452b8a5614948c24af38e9202ca55dc437253905de0bb8e3c84b700e46e58421083e38fc8c78e448323013499d417780fa05dc0e080c524ce480c93992b51d7a39ec99a8ebb25820dcc2ea825b1c4203dc55d86151d1606449818e6b008a005c38b88570e8a1f1c0599213019a4b3255dc69b1cf6031490193351d76175401c8dd90d4617943798c0d187e05f45798ea908cb057c0dc425b9cf6031490193351d76175434d86a30bca1bcc3728137263e395c2948c0d0c2a3a2c0c8930f033606ec56e41779c7a05dc1218191260639ac0228e7b00ca096c9648ebd00fa4ad4043825f03da3aec1b984651c4203dc0e480170e2e215c3a280b3019a)) (q (ReplayFast.packedGroup 6 0x39f634b8e7b867a249a73ac6b9239d39ce317842e9ce316a42d380369cdf1f6c3ad4e198a963862736d20906b939ae1a189269cd313ac8e74e6782660ba2732c6fb1c63188c7184e5f856209d272ec07d010215242ab855d140e38644e84e5b8a921bea72bc2bb0d0539560b181b89ca71dbc3764e518a264792726c08100fe38ba722c20904ed38fe96e91ce9c77113423880c69c63020403f8639146e2924717c5a10c3d38a638786fa9c33120c29947d18102110c3e84e1780b202820a0c06309aa20c48d981409c23157c0df4e0f80820f241dc8e0b9ac601c2703c673089e195a702c1cf02060632700c51b0b33166437b85929bfb04240c64df38922155c2b7853e9bdf054426d81709bdb086416a82e49bd703440238427012937962c786fa9bc707642c04de1810606f26efc5610df537761be83a89bb715840dd428b8516028a61cc0e11871376616982e29baf0b146eac70d06cd374e21d87d09ba301ac0ea80c69b9f00ec1ed84271b9b01c46e5d2ff012537268ed835a9b8f01540514dc586be0d3a6e1c04d0141211642287348e7f0244422873e9b8319dc33a86fa9b230a849384c3980ae30e26c2c0190141357e02a80a099130b2431d829498fb07646854c39850e028a614c1d92351308e1b783b6983b03ec0a84c0d80be0ea2601c1d500d6496a5e7c37d07592e762a886ec95f31d4c39e486390c6045256fc42701252b2e3d9835a957b04f49138222957746c400b4a9d81720d4a54dc28d0df52a3694d875a94170c7c1ab4869806a0eaa432c4c703c64bac09e4863a4aa1d3a430c49f022d217e0cc81e290bb0bb494f4335866a461242dc36f077121663f3845e90af015c0514855a35a16e2427c7fb0e91211e07180a2908b1ddc0f148438dda1ee41ae437d86fa0dec357431b8e0a1b8a189c3130d420c6a420c1cb24b920fe066927e907b10fc60e483b8252464a41ac0d71db120ce21d84628eff15943bf48318882484a415c07b260104ee0e2813a904b07149a3482180f63b3240fc039257520668fe92e08afb00e42be407180c201c22dcc6b30b71025603d809484a701fc129418580fa06121ddc06707750ee603383b8812301ec04844078102101a1dbc067076d0efe03383be877b019c1de422380ca088a0a0c063028104f6031813c827f018c09f440581021012204c0810811024e03d8092812f01ec04b44a78d6a129a252c6b50949128e35a84a284af01fc12b440b8102102a250c6b50941095603f8254902f459c54e4815868e458a409c84f10811e7e427879e901b213c40f475d90ba1d723efc85d0fbd1e4642e87908e37211c38d47ff908e1ffa3a9c8470ea51f4642a931c8e27215438947bb90aa1f423dcc7bb0f711eb63dd87ac8f2f1eec3cb476f8f761dba401c81910191fee40c87fa8ff320643fc47e590321f923b6c8190ed9200641d882a8fc720ec3f147ef9076208238fc8690e3d1f6e43488248f5f1ebc41a47d38f5e205a3e4c7af10051f163d787ee8f871ebc3e147bd902a20ca3cac83110251e2e41888008eef20c43bb471790ae1c5a3bec8570f791bb643286ec8ec3218c376475d90b61bb23adc8590dd91d6643086ec8e9b217c3764699908a1a623a4c8430d311c7e41e8698802f1c7c00b471b8e36005a38bc717002d1c4e38980168e8f03dc03192468307070c0c147458d9247c2053c083014d028e04180a2844f01b411344118112104220ac089082908ae036822a845301b4114422d80da08b212fc08704bd0976043825c8a831b942a045438dca150a2a2c6e50a8914fe372853e82a301ac0a840a18106028204fc083013d029604180a480ef01a403b4743810a45ba0c7c085031d0636042818c832702140c945478dca151a059c3ff01651cee21c87c48e3b1b1c8f2471580a24662388c0391bc51b5e01c8de08c9700e46ee46178072376a292c0391ba9134e01c8dd2899b00e46e844c38072373a232c0391b99109601c8dc8884700e46e3441d8072372a20dc0391b81060e03e80f10332060a20bc7110df50dde41d87948667141c12dc6c90db5091e1709022832b15fc2c084910a8902ce0bb86a70d3602cc3cc8c7c816705dc37980b306ae0d44062825b261e487c0dd82bb0cb23ad4601819506664b820cac17701660d5c062835104b6487c15d865918063ad4123817701660d5c0ec8b150329096e059841b04b60ddc0bb8b1506ae07543728bcf034a01340ec920b240e01dc20e8eb5180636441108b9d1cd20fc4740437788364b840bb80b306ed096e20d92e102ee02cc1ab81d9162a1bcc37286ef0376096c20b8adf1c1605842ca8d84882f05dc1ab81d9082d096e01c92bb04b51076026817706ae031405e8351240e37f432c441b82ee02cc58a8e3b01661bcc0bb841b162a0d5c0ec80c506a21bbc74486151d6a357c32c859705761b94743824b16c5106e0bb837786ae076458a8416832b105c71d40b3832a1a6c35380b306ee0c62199c6e5066637cc0be8e6515f10dde353837582a60b92199c71d0c863642178c7af0fb5091e320871c832b0694059c2ed02ee020437986e506be4c441a9928f017a07640ca80b325c20bc4981930f243e097c0dd8261003e091c958815f1c162a6c5468adf15f62af41a085290a4a4d14212928685e30bb4059817706be0d4c05c80bd0de6) (q (ReplayFast.packedGroup 6 0xa84068841f01261ce43c287bb080e102400480150fa205fc12b4861809221828c9c55b0379463e07780f71f5d042608491f48ba7018c2e94edf80be00da76cc5ab1daf1b3c3574ec781761962754c4470b960ee2753c1cf02060542438c80310e2202c40086410c321a3437e4e9389f214041d44e8b81c2028a740c24b0c82440a73ec5690c9a1bf273dd16922ee1c02735ce6b06d50ec62ae83b09cd731f42cd4e5d8a3a46e2718c51d14a7157c2ca4a4d865e0d9a524c32f25a928de3848a21865a1b8a503c55d0df527be2ae8e2893a3157425a49278e0a1b72454c4910a8121e607e818c8fbf190437f425b8fbe294c8c788a910f2200c493825b1442397476089d090f322a440187e510f2020403d8927144239742cd84591d1527467498a4c936b1a848ec48a991523b1c4da48a990f227443b087ab13dd21e643c88a893df274403e807f0d1639ea4e8ce8110f327bc43c882d13a238c452649d190f220b476f487993de188c510855f124e21e4503807d010201ec3f288031c32274473e84b5136a0e142a6843093df28842af87df14a61c1c49391ac931b12d44afc6a90b7d249e3ef8a530a3a288243cc12510f1237624584b490f3288443c87df14a6249c75448798ab61b943ef8a5310f2293438286fb0c4618ec31c8e3111ba28dc4008e6b0d661d6243cc55b0dca464c51088790c461f7c529808100f601fc5248e691002249c4e886b50eb226d4735843111ba0e3c31e8a36924f143c7504879810201fc3ee87db1db11f861a0833a885b115432d425b8fbe294c8c78a21131a1f7c529887900f23b5c12d88dd0fc20d1c4af832d0763166c2ca836b18fa0d9a12dc98d1dae0ec42168a370c7a1bec12d86a5096a2742216c98d1dae020403d91990df6188c31d89b5149a29241c5842c8fc3263476b83b10fbe294c4938a370d6618d43f089d11d4e0e348df916713dd1f8625a8e7d10160ddc3f051bf8fbe0cbc52949278fbe294c36d898d1dae0ec434f869b237e1bec25a892713a2200435a8ea70eb13b5e2ae8ed713a146fe31b89b4a3331f7c8cc8a5284b73b5c3ef8a530e0e096c5038e838dca1bea12dc07d0102096c70c4e658e0a1bea4f7d1bb0dbe1b244f747e18c6a01ec03f8e4487630ec44da87e11cca15547414e4d8c721a0a216c45b1c9a3a242164e65936a1f847638385010201ec21887dd0fb639941ce8a371c9a29228c9d1930df539961c289b507621f84259805d075639943ef8a53232646b637d91998d361b6a8c9c7df14a6463e3838a208fc326d41d8805d070a2634040807b13a20ea42a883790fc23b1c21847e180fa02043f087dd0fea20148dd8e1913de281c6f98a209ccb020403d8623124e3a2421843b19cca28821d3c3a700420ec28b1c0591d470de41d44e65931a3a8c4e88ed70fbe294c03e80810e0e399470c8a070dca458c37d516f8d5617128b3c7f90ec1458e4c68ea313a23b5c040807d1cca38645038ea70fbe294c383807b0c4626d41c484310fc21fd48dd89ef204715bc2ca4ed38e0e1bea732c7df14a61c1c75189d11dae096c50386e5101620047329023149939963ef8a530e0e399212dc80b10021f7c529825b070a0e3451b89271da5408e40588011dbf020403f8ed99cd2292212dc54b10121fd43ef825b14a53b5e3ef8a530dee15245108e5d101226d43fa838904b746ec12d89ee9da716fc34e86da9d473a8c2ae8a209d473a8450384b7091239f44f788030d82159c43887009d43156424584b68fbf1f7c3018a369d1f189c7264e7d80fa020423f848b0912281c4f785358ace14d23efc7df136939a63128ea08fbf39a4425921b124e1e943ef86eb1d1d249e040807f0c4618e47518a4c8fbf39a44258807144239743ef92dd1cfa1ac4040807b1d8e1d3421883851da61bec387895f0682249a76ac21305d13b4e03e80810d4a1b9425d8a071c322742768c32b05d53b36315875b0fb61872765c14b1d8b1b442744ebd8da20c5a734ce6914413ad624484b89cd33ad475e8e691d893b261cf84bc9cd31ae47344ec78c522922762cec10c122932760c70b08d6166a75eceb5136a1be437b8e5d1016200c40088711cea13ac040807f1d7a29343178ea29d7b1ae423586790b3218fc2b286fc9d6b1ae44c68eb5239d3aee3ac88010c3d3ade35485c10b7e017c1bd83a89d6b39f427584f309e227444f7855d1d63122425b4eab85a60b9a752c7db0f1d39f673e8ea51d532744753c55113693a9673e8133115322a42aa89b49cfb043c03e807b1d4a1ba473e81af1d613a7e368814b062d39f63b5929b1d4a1ba403e807f1d3e281c04088051cfa14ca752cea5024a3a0674088a89d4b3a7c503810f0d6201f4040807b0eb61d84402876d1c3206bc7524e9f8d62020403d8e9f1d563aa452686391c6218ec51b882d100226d446e87e51d4e1d62755ce9f1442155c3728eab0df61c3c4af83491d6304944544eab8d621d6c94d8e8f9d1e249a754ce9f0d62020403f8ea90eb61f6c7514ea98bf628dc31e8e6b11b93a9e218834b071e3a96454813313a13a8e5248ea18c82187274fc6231442155c3728e93149a3a5e38586fa9d2718bc4da4e8f80fa01fc19d4e8d8e1e0d9a745c42f13693a263ed87dc9d0f1b440a584ff09c53a161cf91be9d07049c4544e81868a249a73fc7f50945) (ReplayFast.packedGroup 6 0x49441358907110623fc82b88f30aa6044c47c85571be6150c2a288f70aca11fc34f86a90d7613bc80c875b0ff645d426b86fd0b9618fc2ed8902822723cc2a9890710ee0d0c358808300f2021c042817d0dda1d6c3b788051c3223c404784011fa63f340d781ad0492044c0888abb0275415e84388f902fa020c04290571fad09ae93c832b117e4944932908725624aec13589ef140109ae3588083010e02142a7817d059a0d0c8378fd704d649ca95dc8bf24a2499495882cd06861ac431192bb0a9e05f493952bba4ca421c50086f90dea0cac05a836b0a22166c33a82c4a563421c44f832b0112021c44892b1115d499645f925124ca1ac495d92bd253a26862aa89a0a57b0b342a986b1245d4aee513870f25730cac05e92b786ae0d9a932c89511220b34358855124c94ad6355821905c54ac6125840321f91d263a487f909414ab62a88e3ea54b18e437d529d859a48ba4dcc63713714a3631f86fea0af023c478501986861ac4428876122d2241a45fc8bf251a4ab482b887ea0274064809819b1f75415e46883450aa61ac4467929d0eba212c2a983450d7a4a948e7817d09de415c46952afa53a233a946c8bf0656020c042908711aa4abc958928d017a02140be835720f54ac684388d5059a1ac42b0887f119e0d140be929d24e749cc37652af8a9e21fc956d25311b14a36946887ea54b1ac47efcfdf0dd94a7631488e0a52f15542a789a6a02b020c043863d20294a4e28684b4a51f020c04382bb24ed376e04180851bb54a3609981bca5071b34272527f8c5624b2812c55d09f23ac271fce3f0e993fde04180871fee0684812527d817e02f4044808524c616042a15279817a02241ab8176937318ac4dc5247880614b2843c089010a156484352338806187a843c48b0a891c9e84380bd24a21c9c1ab9232a46b04dc17b5233805602f40a89235248e48cc45e5235866249e445e50878e4e494491a802b017a05441a7927d210e49e419788bca10f421c45e8345059a022493f87ad067205f450b8df3146949fe042887324fe285c0be907aa4ff022404284910a8e15948ef5087817e142c92486f70e0e1c149318659210e228c0be8a00a10f0224043808520e242148438615144d49f601580bd02a2220c488850b24f2492438388fea4f305547f152778c760a4a91bc8010f51405610982949cdf092c482ce6f0c351c9e3939251246a40544828883059a1ac491b8609116948de2a4923710fe499691788aea4874a1437f52378df2020c04382bb052548be1a19212920b405439380bd06ae241282bc08911aa37cc46c50538d560ba2482cfe30dee241280dd01b0c5a189c52c501b947a18945205015a4a202f41a7901b202a220a80dc7270a921be43589251246a04dc0418087059a1af480d888b06820bdc3ce879f0f4a1d743da914b06b60a94133829310fd406e05e834f202b020c7f18155245d23be47790148e4f1c9c0ae815709d6494409b92372036405c441501ba46a1c9c0ab815d24f200ac05e872702a213ac9319235026e415c47c4727817a00ac0a8926324a24994393889f06ae3f8a80bc6bd24ed3f8e041901711df490c80d81a11fc51c9e05e802b02a249947589251246a020c0428727069e23bc441817d202923be09b88ef02fa405e0418085202923be35e82cd0d62225444584830a960d0417b879d0f4a1ccc3ae914b0c2222ba393c0bd005605449328eb124a248d409b90170e1e16542b288ef0d7a0b348f5872710d9405680a90529fbf1eb495f48ef8d62220c47983450a9e05f42418fdf0a5e13cc40188ef0ec23b04485862f11e1415e35e82cd24ed405e928923511fe04dc82b4fdf810602147ef9016a4f305f4041808520a23f5c0d19012a0af1af41669057114549de17b91cf0e56214a93ac71506d5415e1a2817d06721c9c3d34fdfa0ae068c7ef5265817a0d5c93252738f5a0ce2933c7f910a245a2483c62b120d4996932808902ee055437d83670c4604b405e802b02a2498c93381550d62494491a9273110623cc1a2854f02fa120c3b088030a5e15942ca88fea4e71ac409b82cd0d7a48cc44a888b0a960d04393874ca4d71594943526782aa4944919889ea4cb055492880bf2466228c3858659116a449c32088aea4c70224042925d89221512410c07125fe20828a3c403228d494e04180850abe06ea928c083010a04940db5235a46a221c0929235110e020c04281b6a4931b2436f523785960b9291ad237246a49243878922a49302f41ab9248a49f02d41624e7f9cfe1d328b3d1670941492691b83672469491e364850b0e121b7a91bc0bd02aa020c042832b069e48dc9219015a02a068c7ec52438332066c7de5237810602147f190530342406a91ac0bd069e48ce041922fa45e401c0cd9092a45f021483d522783fa08a290cc0590145484e315824b0eb64a6c19b420384060814357474b80fe0a643a5520d81ee174a831d0670842418a904c0e104fa028a8fec6bf0dfd47c630085fb19e5476e2f785f50bd233b2433c8671091474e03584e6a37f157c27c848923a526be2d085b892e746fc4b9838d135d46fe1c78389130d46b63589169068e35aa8ccc34705624632705ce0b076d1f46969852e85f713dc3e4873685e70bcc34882fa8f5f00ec20f809284af14a420240158f5e1e32004c4430c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x4d742c580390782161c9b083e126be453a9b0c3e91ef54d7e37d933f818602dc99f8476a1e30f0406180b708ed439627884ed13b9162e387870b21ca0f54878858b26bb0fa48ad50f1a1c644441f29112a1cb01b487283cf07a608d4878858b21d94396036823521ca162c8564f7b933e01a47bd8fa4a6b73ea42cd513b80d23dcc7bc83cb1eed3dee2f1899f1ef644ec1e080c3016e01a423b935b07a20f747c5933f23214d6e05b83c1018611dc89d85870b1601a47cc83c10df64cfc9ae53498032211c98dc63b0df544ee06180c100d61a9434d86e509ca160a899c0692256149282ac1c503d13ea6014801909660ea27bdc0691f360f447d4499f8bc63bd40349055133e16240b18f7aa1c702dc164499f9dea178c82a90e3078201a44cf83c302c6144499c8f7084c7098c269512b818601b403480291cc602ce059864a933f4154034913b1de925ce4b9899f0716272a871d05521c63bd282ac5e31dea44ac1e483db070a4d242c49054a257178c77a83c1226616240b1851126724c8c895513387aa41560b191328bc74c6c2f18ef507aa27b4034905502c64d661e38f70a0ab28c41e084b120aa14829a4c16326914c6e98d85e313da28c403489c709e64d649ad935d878e3e429adc3c126714d661ea85e2a1c701a40b18f72a0ab17d49ac45e39dea178c98d845913da28c403489c709e6415487190aca0ab01a40b18fe48bc727b45188ef507824c6c4e384f30bc6058c82a45e393da28c42f185f5143d4c6e0968ef4a1c73e6489890ab85c208c485550ad80da438c98d90e0a15742b41f290aaa06f0f9c1f491569deb01a477a8efb206e0f9c81950379dea01a477d9037018603041f490350b1227b451885f50c02287c50c93430b013bd61ea8ef4a6af3a842c1535580520064780c51107513bd60348f011dea27b42818eff078a4d5477c4ef59e0201a40368ef526ae28c42e793598c02287c9a18a18a6af01ac034850502d14d561e08029003240941d453539dfe0f2c77e4f0180d23c04035816926a616249988efca6a701a49928f00a6a31f2c93691b124e2002c09e534f878e3e3a9a6c5a50b814d2e354869d09c944ee0b18f76907f01f441f45e3818603048ad85810d9a44ea2efc5e30d3a177a9a4d12f268f0f24895534587824c5a82ad317225d3f961f38f7295f3068c57c4fdb9fb641540d08fe49fb7068c0cc8fdaa6871b349755341897e160299fc029003218e41d5533d9c9e1012719c5611c654cee1b98404a41b07249065339805200641d453378ab21bea57cc09315f2045a999d3231ee54cc603483cd1df54cbe0358069079a3c4a996c5f9143d4cae31c85bea6530aec1b55325818603042c05323879e0f6c89443278d960c9c47b531f8c7a1bea98ec48109414bc6365832325e1383e1b78e0e93eb252415a89f4a63701b403483cb07ca3d22905c98309da279289dc0c3018201ac2c0931b0afd23ee47d8221143d411632c85e293db0cbc905931d00d6139c036913b2266411486684cb0dc21b1c36589ed044223d298ec0c3018201ac2c0857f0d924c6e24884e4a62f030c05b8474a27f44cc2ea913ea4170cbc98b80c10186142c2c0920b06aa4492905d31724161c241b35317818201b403583130d9623dc1a95315a3be4c461ad93058f7221ca981c56107514c0603683d50472438297fc55b0df54bf631e821322de0b8a978c06d00d60b4c18c52ed8c7a171a975c06d25d316942f0417b8e6a1f2c1e7817aa5c3156c0df52db86de0f141db52d98176197296bc3791c394b4e07881a1030914ee29d91f4a59f0804113468187021aba111c29f044519f633e86f50d014b3606f80769017200440552cb80d601a40b452c98da21aba962c48d07554b0e2af8596a5830c848f44827904e186295dc34b2575371e37c81bb1b8e06e295ec5a50b7d3a8e2e085bf00be3a8a95dc637011e1d643f18432a5731b4426f52b185ae048c174527387360e8c01b52658c6a0d1c10482ad04f1415e2888ea0a03301640534fcd9e86430c1e490c4957742c48638615219d26562f98a54920f241c089928f06563f3452785f70bf2299455d89949f9b1824483832b0c1617cc52a898f1577147c8d1490782264a3c19580bf017a241c36383571576182452f86590c82449a55dc0bf0112021c88f90f914b2196430a9126920f044c947832b11ee241c5328603202a2902483c609065623dc08985ff202a291a481c6c711ef1c2436e48af82264a3c4989015115d23ce38485170dbd22be2ff892482770e7c1fc41138226248c089832b118202f40419253110e246c0478357200d044e195813b0e1e044c457851d0dbe238405f80bd0d8e237c32e83570c92449a457c32b24a602f404388f7115e092c47948f786561c3c0d680bf017a021447b852302fa160c84089030496159c4f94903810e021483748f786561c3c47b824b0112021450785570a8a1a7c8b848f7817a021c479c35721f1044e09d925302260cac47388bd1382023c479824b14bd23ce04180871ff123c640687a6917f170435582e2910709b47fc413b822604ec51a48778b7e171c2ce82070c363a9413847fb821e128a26bc6c70db91006016822684d702fc05e8089010a1a7c2c0854684931ab417241ad8a06492209dc7092571044e19587270112021435888bf0686) (ReplayFast.packedGroup 6 0x37c8d44dc381be370a7cbc1f704313e3e0e988788357153c0d54f678d5e0df479dc5ad006d3cce1b8841908093cbe3828f01865e1b7277bc55f13c71c2c98d49c38bbe176c18886cd02a1162e0ea8354846313bc4f240399f1e08c41ea8069007201ac2c59345265e3c5a2c5c23107aa270c0358069007210941188eff07824cfc2c549c3878208c401c935500d6270c1e483cf209d163e37e9177239d00e611880391f1e3cec2c789e3079a0f0478083c101de01b40348f9f1e963ccc21f8373038a3bdc09e875f0f9e173c1df4ef780d212fc26a8fa726aa4c924f1c0c3005210424b9c53d031d163e79d8f8f007208c41e080c3016e3e5c77b858f08ea278c79780290186398c07785890a223d9c4b98efe9ecf071403680691e8e3d9c7c9829b01b2135422285d29e5f01a41e38f2e9ddf16242c04e93838a03642e9458f9d263e3c79d8ef71f2e0f0406180b708ea3bbc2c6858f0a221bec036806912e63d1c11b8f669ddf0304954817693c7030c03480290102278c731864a93c73bbc1e080c3016e278a777c07b00d20f1c7774ef79e763bda7cbcf3b1f1e3bdc1e080c3016e3e5c878912b1b813c0606180b7005200647804f978b1a11d27c7c039021e4b2a7b5c0c106a93cee1ea82309e033c0423a4f3180d605b277fc58f0b1a1bea77ec1cd1de3135409e46d9881e3a841d443e787c20f9c8a6423184621b6477849e393c611d277dc0b70032028a77cc49d07513bc6036823921191b6677886d9260208c2778c3e704613a4e01c810f1b0b01ac03481668db30f0406180b708ea00e436c80690c2e043c1e0806b02d2278e2c689e28db300e4087806b00d2384436c81690a3a183445c46d98182065c012803904621b647ed818f0aae068c08783c11b0a4cfc1f0900e9b0b01ac03486170df6163c0b446d9832e02dc6c2423180d2185c01c83c100d63c4c07782310db23e6479881c5027a49a43ba8ef91d263e5c2c68efb019a3bc277dc58d00d201ac78981c50c2e078c0d18ef193c63bc2749c06900d63c4c0e280ef027a49a43ba80b70032036c74981e29df301a40358f13007208c479881c501de04f4934877507824c5c7cb80db03c6065c06d806900d63c4c0e280ef027a49a43ba80c1004a078c0c681991e4d37960d180cd01251b66034806b09d6043c0b44231807201a40358f13078212fc36c8f9704623e6426383d71f363e2c08780c301824d5c99c42318462144436c8de49d27065c0d180a11de137961e0802900320ea477b46d9846201a40358f130c2e00e408783c1018600a400c8f31038a4b2c2c6858f0a22147436c83a926923e2c7788049034603340f1877308224a2c7ca8af98842024a36cc60d0c1629821b0c043019a2be2118c3c1018602dc23a80691ee601ac78982311f320f04014801906c21b6428b8ef7075a4bac99643618c1a28c2118c4c709e227b4518403980d208c401c83611bca3a4c0b18efa9bcb0d8401c80691bc93bde0348ef5933e3e2c1ec8f969d2701a41e381631df137969ac8f7293c7163c06180b7269211da4e2c06d0d9a17824b9c3c1018602dc23b863912e5270e03580691e220f0c78b499f879a4d3a4b9c3c112e523d62b280c3018201ac0348029004a1a9434d86e5084a398c8fb84e909aa207c4f1458b80d601a41e38f1086c30f841b0426d84da02521b0c3d5007208c48948163205d00e6118803906c20f5403483c1005200641d484b1018602dc0358ef32662135477e84751d26143c30689f886c3162c1b0903300d20f9c77d436186c2058c11845938496452a2c5c23107824d142c680690c2e162a1b0c3c1005200641b083a88b174cfc6f2436180d208c42588ef707aa40a2118c3c1018602dc014801906c2162c118859311ea0ea42ae847491eb01a42f1c5e31ee60f7c89445e387a60f147b8459384620d841e0806920563de48988fa9079244b2118c3610a9200e42b291d30bc6155c2ae899f065e0c8447a82310ace2712118c0390aca474c1b085490bc6155c2ae83c1005200641d4899f0b260cbc19088f505c201b4034848109461fe442889a3137a0e247c890dd046242a24d1c6bb239d23d64e189e313f223d44d1848322d20e2439484a0933f0cbc87289c309e627e22f1d3450b15164e0348eff206a0f24818458b86c200e42b285e31dea16642c9858b215642b22c9c5650b32474c1e080690b26482c1e983cb098a0f144e184b31f1d164e036899f079e43b41708231215d0d8601c806d00d20d8481c85e31dea44442c98f6b1e9a0b841178f3a8b274d4c2b291d3098a164a9a9c0690aca474c0358f991e26131c2c9c59313c944469a990ad26b60f9411a9110a6b742b411a9112a6a701b41e983cf21da08d488c5039a68a40e401c513b87a20f747c550398aca43c438585949deb3bd481c903507ca40ca81cc3d3079e40e277ac06926a63bea1b0c06b00d20d840b745e3a276178c1e983cf226d178e89883e5225d0d8603483611dea40dc7d243618072178c1b0912b016e37041644f7b87c20fa48a745e38aca0f042ca93170bc63bd61ea80691f49267e2b291d300d601a478c84d513c9178e81b858b8aca474c03580691f323c4c26389e480733dec1ea8ef50bc6267c7bd858b078200e49ae83df07ca4d6c8a6535d8782455c1ed935b229d00e62f1899f1ef6)) (q (ReplayFast.packedGroup 6 0x187e30f8f9ea72b19049ca542f95e61e542b6542d8d8212142b3942b8fa21c02a14c54d26c9479628f91e4a84f159494454258e0a48063659200a8471b2428391e4a843141c370541f824e145c25b541d8b42186aa0dc4510af550664058618a70b00d424d4d259a4a1d325bcd38516f1505e1048b20a82b02ec2c05413824a0ba28bcd179239d50460628474a81f124c8c5540d88aa15eaa05c2b51635502608782e8a80f0cac96a540589261abaa01d2210f8d500619191e8a7ff201429753fd825e085c17453fb8a3e28da9fcc6411d754fde19486e0a7eb0e8c2e153f38aa2347a9f8c2ad26294fbe37a836aa7db114420853eb871246ea9f4c5a526dd4f9e0b981b8a7cb16942e153318d764cc29f1c41f0cd14e7e31c934c9a7f18e42e34d05a73e34fa5aacd050c6e18a45aa4d059a0a18ac59f53e1890645ea9efc01f006a0ea269fcd010a9a34fa76bc5a51dad2dce5b986290c562d125b9cd1d0c6e2dca9eec2ad06b54f6e5dd84f317514f6624091669a6f34dc9ed93d89a6f34dc6a784f119754f6e27784f3198d4f6667384ed1add4f5e22893ca9c7f1ac471f53d581c20b126f0c0851bc14f4e0df80df02d14f4605d82c4a79f045c91181e2a79b1d6c402917aa7970de42084aed95da18a431586251699365e6cb862b16d52e065c0862b0c4a2e129e4d3c90c5218ac5a753c9970618dc69953c78ac2049c28a84bca78b18e47325311a6221bfa9e1c6c10dfd4f0632086190d1a1bfa9dfc51f23414ef61c085be970336fc3188b8295db2bb4698863717012d2e1bc841495db18bc3188b4a94eb2bb431a8a74a77736242a68d20a7731b3c2d686aea76f159c6b7514d9b12153c57543dd87c60f741e8914ca76b159c6b353b38ab2122c25a8ea106f201741d553b18c724af29d7c6cd0d5d4eb6313862b14e14eae57585551a414ea628a84b6a74f34642aa8ae4a7130ab48c6521d8c924e2490e91fca71f18e49c75359a6b2137a9d2c6350eb94e8e2418d65890235923dec7bd0f9916ce2d99184a743120c8b3539f8a961544688539d88d638029cdc51f0dc54e6600f8226a35315441a391a8a72f15443ac5395a6223aea9c9c6cf0631459e35a9166a7231164152867ca3530e3c31486b50ec21d348d487e5101a10c41348f9e8d030dfc340538f8e0a19e29c6d34d0bbe40a4902538b89de359a9c2c62727094e262d186490c314a369468678a70f11ac33c4d25901a3e7a5bccb790c6a18cc5a54b7996f218dc69253858c5618a45a35383a30209da9c0c08f0ec21f94218537fa6fe2b1c2aa8d00a6ff15442a98ab6a6fb015c050537b959e15546845379854a0a429bbc6290c4e34a29bac0e301414dce22584530cfd4dc62258410a6df1b342ed536d87e6014c1fd536b88a619729b4c4ef15a51afe35c86bf1b614d9e0be8aaaa6cb1b042b39288a6c703141aa53618072266249bc039126d0cf68e4833ca6bf00c412f5353818a4d4a9aec0e700ed4d6e0b981baa6b31aa42ed5357892600da717c6271c5d4d560a590ae9d771b0c37f48238d9a137a349d1c91c31187e3fc8822840b081434386890c3e202c29942058eb63aec402869283ef08140fb85c0a6a7097c01a8e1ca69f125401b53498a0a137a9a2c4f319c54cfe2798ce4a6731aa434e84dea66313bc71f532f8b4a4c5a996c7f909494c9607482c8a62f1b1c2ed53018a3e0fca975c6410c92368a966c4950d5d2a663018a98a577159c6b452a98c4e323a827d04f02dd4a4e013825e90cf219c8e746218b461924310525f9cd21904400886f0dfd39b67369168a41f08542e2520b8c8647f28f8c16b07de059a446c039111925e601c8978a3b71acc8d451d3a5de1bfa8d4c6270b423aea8cec6b91c7d44ce2aa92ba9cf71b0c73d473f819a1cfa6f7c1d71bdd21960e38864a257114c208417b81ae05ea819c0d303c505060e68140907b035c41e4f9f8c4e40ca136c0831f3d06ae1a281aa808b0114136499f87aa267a7bdc3d51ef521c631288709e6717a48f84adf81a22b7a29ac4850a6933663858cd89b9f03446e7483381b620ca3bfc1370efd20c60338830905700ec4154e4b8aba4a4a721c4371e6538de0e989729bcb010c6f249af8e1a4ca2135c6c904d523ce31389ae86630cc44794e3583b20d52145c0e3051523d6383919c8bcb01f40408e431c8201fc71b93091c6a483c72586a30d36179242ec6e5032600cc91880c51c3a07440bb429b804e097c01280c123ee497c0358069084a107407b861700521b940618e1d0c9610fc899806d099a0a6c47a87110b0612fc0e48177252221741ab410b83a6042a0d6c707035944a609292c0a223013496646938d2614ca2f2c5d50bca096a878c50d0b21262628c850f13120e3c4bd50eda30209d2872c4fb096943763c88274a15f142427350ad83ea08aa855c6ab0bc142a63568318a11b0dbc1dd504f983a05c281cc0e3014940de22a903583b215fa111c1f104452ad62a58ab4a0670e3c4d75031a06240cc317862d1a4940ce8188db30c6634c2818c6250c52189c6934ab58aa6154455a502f8aba12da815c0e90b31181e2fe85f10c0e36c2814c6cf0b4a176a7edc6090be633d27d2cfdb1f49403e07282c89fb70f5481b4fa98c1618246774fa78bce17f42fd8cf48a7733bc8ed8ce88217042c29d4f9f80d2) (q (ReplayFast.packedGroup 6 0x158495986f7005218e417081b723ea46dc9d892910cf153360148fa1058202e4092855b036e04241745321953a0b02959c0e905814a4696c82c0a45318e42e0516381760b0258fd21f163e09942694adf808e2b7a7d0c70d005218e43bc8fa10df61c340dd81bf25664c82874c24b23053e862ad870d0052501c092832b05ae06dc1b38efb83a247d2505d0e91f4208d488b481f86f200da3bcc32b29211c8e5fe84f31825193e1108d48856f03bc09e409b85760a5a014c0290e1a026c31c856102661bec35393fd05d2084c051884701c21a0a04dc0290136084c02b82b689871a9ca0342b78e1a020c77d80a3017202ec070944714160da204dc029013606d476842638cf611a432e409b8c724d3438683592222020c32f81970df61a8c14d81a5098617148b1817706be14942329291245206e420e81550386109407b81e70ee61de49228723030a207c131826101360a4415b8c29244e193a131d21f04c548a68b18177236e48a2a64c61504a5531601a80310dca47d491480c52987398c0bb54c186fe3872a5fc561026612ec25e86a90d5a122c246848f0b8a0b948c58e55018247d2a54c6292439503e8e294b9281d52561a393dca91b118ca42c11524421fa2a40c6a90a89514e05c94528a4f1e9439985270671512e11491eca41b44341208f849bdf13549064029a896015c6f780292762211ca6080a2a89700a431c85c50d56504a9b9c34106b94c1e1a092bea38b0b4c96451af86864afa8bcc24b04ed37be6f786ab0426504a7ccc3c71f3135962ad8d649bdf18e401491c49acb12640c58d6527da15126b2c55b29021504208818b235d115ea258d651a8907e69b9929483131a0ca54867a805318e422b934d00521c2c10994af260d00a622b8639269a016404181f904c20624a4a80288dfb1a8416984a9a59e1782014c0590752458c0c481f904c252bc22b8639269a01648888083005200cc1bd938d2432194c05c80e1153a1a0c0bb86f7095234dc2c0948123ea06e4170912289531b34272943d09be0b7416f82d31bdd06260fc8261295e115c2d28639269a016404184eb298a15841ce84b10952486405b80b90176038433e86830c7e1bbc9e581b902e6062401b94b103161abc76b86b70d9a45e49dd948519021bf46465485a90a0d0c37f948d10d6092c3d294bea92b0e7490c80b7041e5252a5bd18b2962530a0fcc1f9299252bc8888fa5166507e622b85a50c72016404184eb298a0e7425494c9295e486405b80e10cfa1a0c31f86ef29621abc35b917916e9062601881f923ea50f40c494b6a993532422b54cb8d9e529435754c98c72531e109934ca98b115c29086cd0b4a18e49a6820f2252089c2f05307a60e1a0aa61c11f05c9530607092d90cf952fe95f8be4a97b00f403854bb8c6e09e2a5bc48b2901115e02c84571d1652da7f2c3cd1fc952e636892cca96f115ca57867d00b24b6405154b58b821aac2d385a905d252ce08f8036a9630b5416b8036a33b1ac48ce54a585b25292a3cc06d28f152be02c8846a95b075c0b754ab892252020c4c57909160622a54c44f08e9529616d8036a943113423a44578426115aa4bd1f302ed4c0e35c9178831315e42ad85450312160422a844d0cf9163e35c858e88af0164041845722c60de49e580c32949115e02c93030136020c31c94a9052252842b0839d024e475ca558dc10b821aa42d48e9708ae00e4a4b4457806e52bca568456a95f00dc0638187037152b62bc818b0a8952ae0bb92fb03714bbe1a0870125de0ceaa54d29300b2020ca5094a7873a529609394a2a91b5234a4254a3a5620ba416a8036a943016431c949f8752169c2e0549d82660baaa4dc18903714c0e31c949b052219c42e086a30b4e4c0c37d549b8c7207dc12f5109a21209047bc5499830e06daa4bc98b0bee2662a4ac56122ca00dc09084b69d2f157c74b549384260a5a8f6c6d123d9524609282eaa91f3b2c290548d8682474c19d548b992a31b42798c52a9130cbc1755485a90a30aa769c55f1da503fe07f81010d5d51c636385e09ec751c485c82391ec5521e8fa81b6a90b1bf461054839fb633cc2fb8cfaa903156c29f547f8bee287a8dec2cd044246f2a3ec2b5262951ee1108da4a8f301ac0608353062551de22d8e72a8eb12642a0414f8aea053c27454738c5e15448c65471846e51be1208f42a8db15c470052ad8d6213bc95651c58426171242bc70b0abe471409282e910ae06faa35c019005201a41d783f89a7734ec27984ef199934ee66084f11a7551a662684f118d1519e8ba8ebaa8cb120c2a593fea8c71b342ee54619d4e06e2463c039118d517e2d086188bd717ac6de545d88d60fea946c6b910d64a32a26c38f2899516e28d8ec0a8b3140476053ffa7fe1d6a3fdc7f30ff5515e7528274a8ab1b1c3e8c7070a321b6a37ec6c10ace12143e886fca8a702ec2c1545190d61bfaa27d44f0a961534684544f9a8a154468b544d871a32daa25c483090a34f268ccd470aa234628bdc561096d202e405917aa893168c30d54478e1a470c1b5544589d645a29e6c54d2799510e36686af1e7716ac79d5441a77200daa1fc035043150f63668f66a8771a5c29748678d72219a9f8c34727e150e63c887b2a86f124c76c54358c6a189c5c15433a5c6117a692c6b31a4950c61c7838d1969) (ReplayFast.packedGroup 6 0x1004063555b85c20daaaacc03f00e1555e01d8090aaab03dc09e555381ee0612aa8c4510a7a4b5a7cdcf9b0a523e52aa7c45125ad55362888594883b217420e553d825a54f2aa5c77703d14ece9d98544aa9300ec03855478172031423b553daa7a4094387855d0a2205c42ca8169096e0c940eb9545820e05429e5c44b2795550e31d8b3d011e32daa9fc01d2a7d550603f807d1fa554fe01983aaaa7b1c3c2ae851123f6166a3e1c7c30e8154ee31e85beaa731c1c2cd553581b6078aa8ac1fd044d5086710939b85a60c7c02d82e4a3e33b7432d50f18796117a741c3810a8a15049eb85c28f7b1ef432842f980c6019417c4b498c760a425a3c14b02dd2c76a9994a523d92c0621b846094db1c1ca8a48cf8d925082466d4b114da00da42bc55d08d61c2c8784507919a233c5a488570a0e2d3c30186090c1a2d1c5a68b2d273e4ec41078217073649cca588a6d82360b92283c8571692141c36386dd0dea1c145a685ff168e169445f92050bc1215e42b8b4d0c120cbc5a748579692141c1978b4f0c0618345a38b2d273e18e416e832b16022d1458e851b19b2215c1528a6d05820d24815856526292d265a485f70bf217cc5a78b2d169a2d061978b3f8e0a4e6a283d1f1169e0c8c3659537169a376428385f31691141e3678507168254d45a69537169e180c3068b47165a4ec431c8385073e2cfc12a85490a962d145a1870b1d0554de1918926aa6b1b3c16988cd119e18242ff860b169e2d1c5968323041e1b7437a86ef257a3b5c8f4810124e5141e36791f1169e0c8c37086dd0a0e1c14596860b169954ce2d585e0a3e317dc3048b4923e22d32a70c32105a6538420451f18642233446786030c1a2d1c59693b1273e0e6c8c58145023647c2a98c12d0a2a12e21c0c6a90a8215141c093ecaa5f1b942ad8e64aa5b114470e435d86920d72a95c1331d4154a609293d2902315b40c292451021549e24a84e4aa4b0c7c8f455238a9e512e1a2875c94530c7c6ec47d985761ce638683688887017c40f44098642512a203d1c90a5d09562778a291ce909460378f62812f36d43198d3280130dcc21f8067010207243b1930d05e24a04945840504a205f404b40058c2a0a74221841f001209940038005080e094c98987d88013107c1328615053a03742218009012a1ce43c287bb04aa05f4204401786e2012c00b54fb807a03c40cc80d3030a53ec03852db888a4b6aa3fc43909964b6a5e1c0e700d207645e15471887e0dcc1db542381e2070c0c24dcd87be10846e653a9838e40ca978c1031c6d40fe1b783c5093e0e4a518c3f101ce287e2c494a089b31f2c8d8813c890f03bc24384d893db449c2ea911c93cb158409393a883c3034c0f092a300e1260e1cf932a91f713548664231846228c49788a1f046228c47979471143e08c451880391306508c4f289ed018201b403586c706aa23ec86884d5207d51c61188a3100724fec4c14231846251fa50cc2cd05e9271e31d870d057619ea4d4c551263908c650f80391306180ca918a19138e4d0c2d2932b046227941c289a91cea1544514c84b0fe64c7250fca29143e17fc50c4a1f943e51c4a928a30a8e316940369470aa4b18245144a1f945217cc50f55238c12180c5148a192a4318e4a8fc39f257929363848a4c82f710e40bd55158d925452a2fc62728bd507e2b0941ea83b189ca0e551d8e1e4b0a136c1d904d9011606780449c631c1c71854db8aae536a964c55b259153ae31e94ea91bb156446e551b8d9645ca43bc62b10ed1c86031872087631c3c1d8484180fa21029a8c06326a10ade0e282b6aa330f6c02080709c1705ec1e791b1104a004c0018e0aa74b1acc9d255178a120feaa8ac5030db5544e15a918ca7d715449f55511825a5432a87c05d07515436288902eaa17197433c5345a68a352aa84d5091b7e18bc69955098c4a18a469a4f999ef63e647c85507829a0c62a82d4a52971540e0a592b90d5a3af2a80c69f0d420432a7fc0df014553f62d3839d0b7d527ea4f85c6a743152c9d04c5798ae192462c54fba48a1cc2931c55b24c553e62ec86aea9ef120c25254f58aca1652a79c1d906a553c665d85511959539e2258474a7b71b3c2f04189a7b62f5a014c0290312084ca7354a7874a529aa77c48b091e47d2a76c41502ed53ae2d4820d0b814ede9db8d88a4c7498c6b28036a9d34a540bb54e78c7207de14a81f729c553962498382a80b1b44a0254e384be0a52a5bc217296d53860fa91ec9db30b4c76c54df849609c2a6ec5f718ad51a6a3484ef09e6313aa6dc56f11512c7e2928b1f084553660939056a9af0e7424684baa59b1b3496654d59a9e15446904883a1ea220c8514189824a00a40c481be903f022440f54d3824a06faa68c6e5294a4422a67c44d0b0151d609281bca87b02d416052d9816e0b02964c18b28e9442624892c89f4306542a146fd84960cda0c4cfa10abe158437986f70c72062469b92d90c7216943668eb70dfa1aba0c4c6391f42533c10b855f0ac2156c37986f700523adc0c4868325b202d405b80b901ce4ec42d286fd236e50f48fa8521036e0b8488454cf9f42157c37b8639269a4b62a08c0b928214b660c492d90cf5533696c8188a90f017c2df52b38bee33827d0c55b1f4200a491692b325aa049416b9486a5673e8491694cd0ab6)))) (q (q (ReplayFast.packedGroup 6 0xbc41df8223026e20c44c780bd0f9a1aa427483572a6e022450b8a5f13fa13547d1840313811f362f088311f2a249c5238605133a1e06ab58a3485e320c405f80bd0112021417885470d3e1aa42ed85e106ae1964ad2835285e320c43c082f1210e1b944c780bf017a02d40448085032a160437b86cd0f9a3c9c23c8659133e177c4ce8f950db91f3605e808706ae0d4c193928f148e27844e08a5f126a239c1c7824b1eb11e0604480850aae151434f86a90bb617847ca84dd2ad61c2c36e8a470c0a267226ec0bf0cb10bc6843802f00360eba111c5c9131e0224041802f0036088c1788ee51e2a0efc291908708160ebc788440b86e610fc1e38421267a0ee21dfc2f1131e02fc05e802f003615fc2c18f830d9a0efc3c085010b120eb44cf899c877f122427c84e485e320c405f80bd05e21b3426e84db077e15fc7c18a1708161e0425a953d06a51e0e0cd81e28f032784523898f005e006c1d789c107f20e3c4ce83d11f21102e2ae8f8b14bd0efe044808524ba536c37b86db14690bc605f80bd011200ac04281510b02160c185855729024f6a111c8310112021c04282231e423d747848f5f0a520efa111c2f1106202f4111835701120c047ba422390620efc4c780bf017a00ac11184030816054436783010616177c32c892714bd102e3c083bf817a0d5c05f8089010a1b3c180830b0bbe4f6c32c86a90a8e249c50b4223931e0dcc21f88310b9202f4015840b0f0610143ea926d254e0efc1dc84bf078e0544176830b04463d1a3c1c373087e172405e802b010a1e040a887d70f061f3c1dc83c71e4a14a47c9478186e610fc2e480bd010a12fc3c083be8817263c1b9843f1062172405e808508160eac1e083b90f031f343c087d706ad0eae017801b07551f5e176830b04463c7c2948f4e88170dcc21f80bd005e00ac00d84050faa49b495383bf077212fc1e083d102a20eb4176830b210e088c7a68517142d0bc62e4898f0112020c017801b010a3c0c7728f1b1e2a14a422281cb06e60bc415082991e3a3c2c20584050faa1f5c9368767077e0ee496984c507820f1c7798f191e2212c41d6440b9e36022478a80851e0614a40418ee5005e006c20f84211e2e3c4433992b507563e3450b42f181123c541b980851e06072c222852901063b942e480791bf23c5c178840b080a108495a95a11e210bc60e5844500ce0bc43b180cd1e094ad636380891e2a020c77280bf016a00bc00d84211e220eac1d794551ca211e2418c98f2b4e4ad439388309bf3019c0688df89f0f49b41dc4f83817e02f42bf8a6d0b0520c62e48089010a3e0479188311e1e13647c3483181123e040418eed0d8e00bc00d8f830e0e51548e086db075a16244184f8381123e040418eed017e00bca6180bd016a006c04281950afe160437b9087066611d41d788319f06267c20f897689b3072407b84d509b220c295ac6c7017e02d4041801b010e00b419383230dba1bd4382865905924c5c14992b4ab4f3dbc1908a47017e02f401180b5122210042ff85df14ca18fcac289711d763d144398935046e1ee497955a5803628a49478e20ab471bd4149559d81ee05047af4f9b91c6296412589309f1b02240428f270a853e2e4f08a47011200bc00d89c1075e0e3c2018f8c9e4f02fc05a802f0036155c8438479075e0fda4c7c98f1e4e3e2c52f4f95817a0bfc1ab4f8b810e3d6c0448f950c2a3e7452380bf146a1964ab589c12b4226741c58f8a9e4f021479380871eb602247ca8617017e02f4363832f1f35263e4c795a30bda567401682291e9208841918900ab4717b452355a1805e006c4e083af0806421c50b556b805e006c23583fb2ad60fdaacfc4910a8d56760428f27010e3d6c0448f950c2e02fc05e959d1f371b7437b87070e0a19640ca85431f3a3e6c30a8a0eab3b02fc01686cb0cba08acacdcf9d0b9a3d224c7ca55131e0cbc8dc8a22931f28e4302851f131d566605f86590e3a1972acbc6a105c5565631d8e64ab2704740a384ff02d9564631485550eb94a4e9498c44ab1f1554544520f8c7a0e94907558d852a562e07080a0ab131be433c527b84fa49eaac3c5010ade1642ac2d28f0225560e91d87fc9ac7358ca38558181c6112c23b557fa5163792abec7c90ef555e61fc95791c2d546606b9518aaf711bc341557981c6037c1fd5577a22205a281fc049207d55d63618345248555ce07e8e36a6f30d048a5835b04864de2ab8c341231907fe0ff82e2aadf03fc01b54df8686537a434c01f10d155b602a80a6aa0b0b5417154c78c7a531aa60c63d0b81439ea828036a1c31244a604005a1c2439c85d80051fe155ae1d7850d07553c4e030806300ce3c4a06ac06101aa0a6457951e38da2478a99bc6e5266d4f3e07781c5279d53fe02694feaad3015c4235567a9860de40bb4e8789123a1aab1c2cd066d491e2429246a0a3115432c4fe1aac641447f055658ac212ea872c48921c9558e0d18fe0a50b068c0cc8fd0a2ab44742e790c090df189443788010c324f04343928490df21bc3ac86850dfd1cb6396914aa14b429411e8233217142968528237213143ae35a85530eb9437e8aa90df0b9643aa8aac5cf0b9a45527f0cfe103323f5a828c1a120a1557eaaf95618bee180c3048daeaabf557c6db85f31b61557e2f685ff1b7955763028db68803) (q (ReplayFast.packedGroup 6 0x256c2fd896a8d2b001449285fb1261195e002928f202a184e2dc8609148116e630180048a5f1224a98452d880618a4a0c852c89b30cbc46744ab8a3e1006363832f0dc10f9e37283bf8aae1bea1a7d17527850cce8e4853284d705f483e42518d421aac2ed42478c624662011c083010e49da004c3d507cd00160028009048e008c12886cb016a020c043953706460b24ad186dc84a3008c3658247017e02d400d802d05820b4ca9b832305c6094410c8229049f1964814424d9dfe1a0a011c32f004602f405f80b50802091c044802b010a093412786dd0d9209ac0a885830cba08e4866903d218e417c86290cf0b961362127c0b50e0a0b24128424d8d8e249c3ea4247864e241a111c239048208fc84b40098012494c51a40cf849624d2046c0bd06a5002649a88bd14be001411f8241047200b41a280090452089c04690290c7e033c11188e70c56092ca6f878f25361f6c30d8695066d088e05f928f0cb1033e80a80ce82eb121429740cf816a021c04282c111ce092c85090f520da0b847fb408d800a01bc52386050bfe26743c08a64801322f40028061017a020c03c8085001205d4111843f06e6091c126824f019e0cac1a78fef20c2032c01d808c848f020c043808520b63fa484a81a105c24072111c0890106021484e8ff320ce06841234175810602147f89065213606841709020819f184c0028009010602141ea80cf1fd63f446f8817d1fde285c1af908712e227842a99570819f0dcc21f8615049e092c126806100f20214065803b011a41ac82e905910420224042841f20c641a4ad085bb27b6381a046c17502f248e2004c0610112020c03c8087010a431c7f6905f218a42c4065803b02ea05e421f8373049a093c91c4005817e021c016822300120ccc1148005284a297c52a8935202a239c125865d09550016199808d0012033c3659173147202fc32b802d045202fc05a8479144600141df8f5089bb24841258a0e800b021c255808921be020c04285cd0b96001483244ab895617342e590b4895744142e790b6877f173c7ce408d866600242559425044602d41528009066612ac046833314aa088c52f8639005a08a405f80870e1a4a3c49a88e70686092c1df950b0c9247ec43b44ab816a0b2419380ce8667002411180b50b4a40a49ed84dd0b72088c00490290b4a4f6c26e82a50dc602d4043863927624e7c3388385040e0ccc1608327063e0b4c52f88e7126a0b94315824b29be043c26987930df63b5c3fa8549095611fc25289e089bb1b8c26e9015010e509452f893511ce092c7a982ad12e20c7c7aa46e3817e1b8c32c8a390d9e4ec48fd8e4d0e1a25c441887d68dc728e452f8083010e0214371867110f60bfc4188971251e24d44739129049622f48378ff90336424243dc0b5202a0b0440ec32506cd1b8e05a85b9a02a0b12046d01505810026004833301190efe7ad85cf1e7d0cce80a8222819f2654532408d816a241c1604009801202f41ab4009844602240418079010e021419983bf10f6297c39389351efe3c8c7ab8eed1f023d94787824d0496093c067843f06e6072407b800915e648e42018767011a06121dfc223066602fc2dc865d077e1b8c38286390cf50efe05f865d005a08ac1df959a8dc702fc32e8a4f149619047c445b9817e4cbc29586390cb10efe2e783be8a57169436385e1240a4d32199c52b0b72207493c80bf017a008c05a80830036021403b84010666147c77986db0dc656647c186c702be06dc7f188ab1136227c2b390d8903b02fc04180870dea1c1c38282930cb24cbc488881d11b124460438f9b149e267c52c481d810e3a0451345b98b721c1c49145b9816a006c781452b926a244401180bd017e02d42008a5f010e14ac52a82212166092c80a88e68a5702d400d8023017a02fc20080770bbe196431c8cd91469102e85f85cf2229088e111898f13fa291c2f68a550d66244405f80bd004602d40448083010a10042ef85ff0c7e299452f86c30c4e16841ab958512e224d47828ebb06820b340af886b223e4474860907b200e2074119852b081616e2784c6a121553c1605e8083010a0d5c0db8fe3117927f605a801b13fa1c14781c0770a3e0cbc37148ab810602140db88ef11553b967d985b71f7d27f605f80bd004602d400d80770802147c4fe832f1dc927f605a801b00ee1f443ea89fc9de702fc05e8089010a09ac3e886db0dee3e82135c089010a1a7c13585570a893b9636391b913f9263e111898f14731b2c05a801b00ee147c9fb49fd944628b42f38a1c931f263c111499f8c92440a4c7ca470036021c01685ed0bfe295453286cf14be1f5c4188971251e0c9449a821911ce082412590a2906302f41ac83528faf4b0419082d302a60c5a178c2191451088e17882230fae28e452a94250bfe293a3ebc2f10446263c2e785ed017a00b4523832706a608a47a242f184460bc44c747cd817e19721dfc02d045602f41ab8f4485e300b411580bd06ae0bc452585cf1e890bc605f80870cba0bc47ab86151f110bc60448f80844702f441882230d9e0d5a111c2f1077e088c09b88310b92263c05e80890f9a1f5c2ed86a909d20d5c176899f13fa3e8c26a89f70bfe27aa4fec08513fa18547d584d91e5127f604380852b3a3c824cfca3d0bfe29623ebc7cd09b91f5605f90448f9b) (ReplayFast.packedGroup 6 0x20f43e381390e2d246e0ea8150922b0bfca8a491183b23ef2485c90b1f79126e2288fc885ff3eec17f8fbc820f01b418486af06fa041c8b2849a801b002c0068abc86070714181490b86be38d2480c07501d523fe21d919491f30bb46e28fba91d701a407280c691c7384497848e1889e3bba46fc37d1dbd0c0e7dd83031f59037606e83c30fd6199c3c948db8176196a46cc3cb11810a3e0fe81f5051e03947dd8c8906be3ef2469c8d31f65235607288d3847a3ee2452c445114a3f22468c0dd0cce118a328d39900ed00561508253002a1942462c2ff1f7523067e388b582ca3eea452c43f08723f0c7e280891785228e11b823d113f3eec7da8fb3112b495c7de489182b23eea445c287295d221e7f09012910731ac62f924718d121fe1b78ea890f710e41e5846290ef007c050479388322c023c0d2e308c11a562e993510c27004c1db46118c2208e41198f388c23426411f8f428b7316e477482371dcd16e611c82411fd514e60e985392461150e11982391e79088e2dc82230a8616e41118f368b7308f411f82331e81150e11b8f348a0f0d241a08a8489bb0d1c1a48a6a87b30394178c05300ed06061ec915682ff14dcaa7400582fe1e040c08915068e001426e86b124fe0ab42dc918c830302d43c0817f04c20b04002854305e21a5431c84dd0a4602f41a1818112ca258431593b10c1a0e141a985b9127621fc3088cd9073e120c8b383210c2506060bf8261000a137435882ad0b721e4cab8417f85e205fc80a88c082ff0bc40bf88770c524054283417f85e21e040c0817f10ef4054470418186824054462417f8f0202f41a984dd0a86001430685b90d621d6c94d88050eba21ac3c0869505e21ae473e887702fa05fc445925312a905fe00284dd0a860bc434a87810c1a16e40be817f10f60604358875d10d61ecc04480792ae24dcc99891eb046e0a9c74985292092447c86983030e4d21ee358875d10961ecc43f957126e639d49b282b309ea55f40f1487790ee21ec43fc961127654844a3487b811202143f086ff0c2a421243bd3e11c3225043f088318c2a1bfa3c0c54309ba0014358928f02262674894812d10f61e04470887f11822344283817d09061f5e31493cc8f03150c94782f1022644a44ce812d112a21ec34a84dd000a1ac43eb862b0f0224a444393b112360e1420193808faf150c94782f1022644a44ce812d112a21ec087869509ba001435889d51496120c9d887930ec20e1499647818496150c947811322520c9426e8089010e021487e906f080605f444846958bee001232bc489275d184e27580bf017a15fca8189c88c232454358929d11d516e629188311bb62442178c5b905e1149e358918c85e3150c26e8523000a1ac40418085147a0bc44ad861312021af4293854928ea2442293c925059a0d0490988db00460a948c6835b0e5a4c5430885270f65184e492852306420b4c89488a5122205f430942f1803600b41784613817a0d4c74f942d13d5150e002861309ba40544d089b324a222d226ec4dd210e21dc26e9087000a180c30685f7140a2604a908a0889bb020c043865709ba405431d878100460a543eb82a5040e20c44fe8543126a0d0449088870ab61a52418c549112a1a560928de08a870014358874d101a55c448e892d1f3e249226ec0b50d2a150c43d82c109b91b8e1bb82748a87049492989e91401137634a8793000a022404288950dc620c444184dd0a86227a441c089010a150c46a4831810a25444a3894129b6284c4a644dd8dc622543c980050112021426e85438aae49ac2a144dd934e023c26e482186423aaa26ec921112a0014358875906ee1d6c94d8083010e13748a5827711f2081c41846e38dc6081c32b88950f26001435886950eb64a6c04180871042255451389230496452c47f88318642220a371c8d9112a1e4c00286b10eb20ddc4d68a271246228c04791788d2b195c195870d06d6241c894887b112a28a4103899d021e1e4c002801b005a0a9410c883111c61a5446a88d10dc6237c46948e3a252247449086e311be247a418d129141e275437188df13e51a5600286b121d1195e0028831000a1ac432b90150d2a273c30489db137625ac498890b14b2238c2a88341059a484a4e7d0150106021c1909129134226ec45a8f9b11c6023c7fc49a18c12001234ac657202a2bb40028907133a28a4894810f0dc61a5443d88df0c12276a46fc6b1090213bc73f855311bd21ee49a8887068621fa371c2d30dca124476b94e08d2b001430489f68caf006c01689a110f61a54178c9070cae0bc234ac5510d2a273c80d80050d62022404285570a861ae4a1346958dc60d0434a49cf939e0012509c6bb2559281e2af945a93fb18cc3148a3c93d3020c04291929393272427789e8939f28b42fd8a1c9373120427784a29367238c7cd898f1375268600289db0bf6273a4cfd169238e452a4ced525120d1e06002928f0f012656125898f8112020c0438085011e40047e9840302fa24b24afc70b140d24d61a4834b068a245432b88c092234a5c44f854d1121225644a85531341225644a88df8aa22242455c50d1d81226e1cf895f1c9521ee00289bb0bf626ca43bc005106318245094821800a180c2fb88db273e237a3ebc0050c0626ca3eac50d205d1e4e4dc92ae8f03180c4ad46e3800a))) (q (ReplayFast.packedGroup 6 0x3ed401280bb12a900967e0819d1f6a173c09c8fcb000a3ec4034803f05fe25847dc80250e423f140638fc308720f3422a83731f920ee48cb883285ff3f040ce8fb50b9e04e47e5800500d200fc32f828f1f72199c4a6428f9f8204e47e580051f6201a401f80250e420b247e280c71f860d644928439079a11541b98fc90772071caa587ca833b04e47e580051f6201a401f822d244e08a48ff83031f6e007c7d988d5018e01dc22783c11f8a0a3c0ce865f0cce24420cecfb102723f2c2278fc508aa3f24492843500fe3f04033846311fe1fb414c87771f7207a41ac9162827304e42e58fc0827306747e2813905fe3ed4073800500d200fc11b8fb91f763ef41af80c708ce403a17fc49b244e47fc17f449b8c7e0014034800d0bbe126c02881f5006e16ac2ed86cf2409126e31f85df122a0bfa180c29d24e10bfe0ce8fc523f63ecc09c8fc1088e3efc1e3836f07721f1c94080e7000a00fc7db88d303de398422584671f860b1413087a2827306747e28fc123f63efc1e388b51f8e039c61f8ee502723f242628fbb02b2139c66593e51991067646082ff04b63f041e68661124a111c033800510f61fac3e2926d07720ef41b984bf098a132c7e18fc91f5a0c04228819d0ec50bfe7e088a31f7203941e68661124a111c31f8005007e177c73082ff0ca23efc1f78fc710f61fac93683b9077a0dcc262849b1f8519467e0863f0bbe0bfc002803f11463ee40728e61079a19844928fb1046a24b49368fc90fd611443c98fc285ff228c7dc80e505fe1942177c439038a0f2c26582ef001e1a52177c3cb05dd1c8622988ea86033ec401f81c703863f247d7845111c614f42bd42ef838a132c119423588720f0c42d41fd8872236446840eb87aa3aa2012c0e924b500360198fc101d63ebc0068435088a10fc7e488911f8500360068fc903fa08d40758faf1f820c047d6893b01da0094015803f0e423ee41778fc51f6207147058ee311d611447e180810ba51c864628960846b00347e481fd06023eb44ad83011f5a23147da87211f760bb47de8fc109963f1c01f896b046a2252390c4bf06023eb449d80ed0e4200347e480eb1f5e0094015803f01023f0c228853d28a6031a452c451112314f470e41fd804a00ac01f80c9124a031c2268fc4801b00c40068fb503fa00347da83011f5a07347e084d5127603b4448929f00fe4c247db4891806226842e48228801b00344528fbc801b3f044488fcb0baa0c047d681cd09aa24ec07689a1001a4a7a452c2371f7200fc47c489186023eb40e68fc109aa24ec07689510ba600c403f825f1f6d03ae44880ea912b0594771489191223f2c1808fad039201f47e0893b01da0094015803f12a2225406380e91f8a10e47dd8def0e423f24176890a912b22447e583011f5a072403e8fc100c624ec21a845308aa113c3b18fc31f923f143e7837309aa251c1db40eb81d63ef4176896481d73ee44628fb51f823ef407588a5046a3b8a075cfb91f7a22544488fcb06023eb40e4807d1f8224ec0768025005600fc94f84bf09aa132c7e48fc71852238445a80ea912323147da8891046e3ee2448cfbb1f7a22447e08447118a3ed42ea83011f5a072403e893b01da0bb439089a19f820c047d680ed004a00ac01f80c9124a031c7e2844d08963f240a08fc2918b00c47de88c5044d25ae6e28fb892cb00fc1ab4961846e3ed24adc1c51f610c067de803f06ae0c047dd4955807e08dc11c8fb911d63b8a4a8c025005600fc0648925129b031c2278fc4927724ec018822705fe24ea4a3c3cf11b23b8a4a0c5d729f124ee7da829f26be3eda49ac1c711fd24b67e085cb125924c63218832925b3f041b7843907820ee493687eb0cc220ca48fc43708bd224601f8dc4907b034c03847a38542532209cc44d01ce00fc0028e6102723ed2119d351076d070648e859a833b00fc14e88eb1f7104e611982371f661c547dc403f923e3b8c01f83c111223f1405c8fbb02ca3f1c17883d71f7d00fe4488fc5007e10ec41e403f91223f14492803f1f6a07047d887a31f7a07540e881d91f5a3ebc8c78fc902723f1c26388650ba604f40ce82a30ebe1f143e4883308be13dc27a862f21d61ae4a284139923e04e2494c7c508bd249606d8fb092430f0c6114891807e3ed405c891f1dc608cc7d98c3f12423f043e591b111223ef2490c91f1dc600fc7da83c107e20fb47e38fc11f7e173c84684c509963f240eb8fac8e5b0d04396491f807e08e47da47a380fa1e8a48ec6f90d05225606c8fb0912307040ea81d103b23eb48c78ef11f911e8e7d781d11f7900fe01f8fad1122225201fc91d044e007c05c889500ee0f040fa8fb3045a17240e08fc1007e08f47dd8fb902ca3f1c26587a31f8a10e41de87cb23623ef409e81d1231d1e8e06287a2807f089c05c8895045a00fc7de491d86423eea488c2c51f712256771823f1f6622547dd483d92223f220fec2ed044d00fe7e0801f00ee0f040fe8fb71f960a8403f822503ea16b4018802d0b92111c01f83bd107a3eb40ea89c2907b1f2c8d88fb1026e07149a8813d01b2036c8c78fb91f8a0744730846707e24c941af816a807f00c425f891b1f5a00fc26a81d91f9100fe7d98fad09963f1c26a8fc903da00b401380c7089a11447e28fc3007e04e645a8ee2807f0dcc033803f24c2) (q (ReplayFast.packedGroup 6 0x7446fe4bc597522f541da8bc488f702e4062847a9f4f45a48bb8eba9f4713cc5994fa180d2013cab74f9d8aaa15445514b5189e213cc5a84f9ba6f63e562a9855115813e4e0288dec961b512c1a58b0c9baf02e40ea8dd724593e3e7c781b69df706dc0df855b1df53e461ea912e9f1f4b8477941018d5e0b9408088de9f1b03a423d4f8b8df21bd42cd4f8980fe01ec7ff4e4f9e2e393ca384f398c7a3ce4a7592728a73042c7c78539096d3e1e26284c7208d398e0e9845123ee00cc7314f838d421aac2ee4f81a86a2df43158db48c3312140be86189ecb18bc3ad4f5f871a1d227aec6b30c5a512a6e4cdc923793d6e0e992309eb3113c23d4f57847a4bca7a9c29901b22c027a6c5f715593d163d9884c9e7316fc73882150b8d101e2a9817d0906101a79acf350ee9101e20392be9e6f0fec49b4a0582fa153c5024f35a4d23a024e8c48913a13cce24484e09e531d6c944929b0d223ba2793c55515d12a5e6368553152d3c96307825291534aa46494545892222a470284e0820b041448d42038d421a9c356820304bd047e08f85449e47180c664412b823a04ac01b478383861e0a790c6cd13413c7e0e194fa93ef01044fb48e183b22382177c0db05dd3c760e2813e90f7036c43d4f1b8c56537a78cc54d248d035603f80d49acb00c46b24f17887e4cea729c5151ca5294e3878a5293931c344e4496186522582490c43912413c5636689248e4302243904b1fa4822c7a788c0cb2a912d2615d8b489e1f1b34a994f0b898a4b6a782c1992845026e31d809a9e0701ecaa04ef3839e4852071c0e31c2d3bc635a93308e931ad43a44eef8c76538a692c6331a493bb631293c0876314441d84d65803a3592774c34106713b963729108829f1b440a74ee38ab6526a16cc2d927713b7e31c938c91ab14f446a4eab80b647823c1c0cd0f053a060e495549cff0994aab4c4583a2311243fc3c710fd39f634f90a89cd718e4329938c94d34ccc89741318262048479d4a678e1229a23a2c12d118113f627e8a670e89377e31d8dde9caf1c3415f86392af5394e09583a1097138d62d290510bb5382e35a8e7e9be31b0497993050e013076aa28c1d096d37be387855f1cd63a3225ac3990969379e28891d49bc3153c0be93fe9ba7157c2cd4dc7838e2c026e2c6cd26b111f637f847d0cd136be366848909bd32261a4951298d71154a854c698aa20952462c70d1189317e62f8dbd0c9236fa62fc6410c8636ea593c6270c6a2c9a5e1c321119a04a48f442798696023c2aa918104f12c0603f92aa957b13e42b78df327961662438c54d10e100960128318954f481c1624a8386463762534c32d10170b8c35086de8c33100c405861894cf1224758815509c92996169940e94b304940b84733859a1cca527c20725cd292ea708a28948310e423047c3808e0e4c3e18092947b1924a244a398a164922392c0670e4928b68e18738944f50c4661838b1a0d288e2a8928894132824a694a1d8872382a507c1c503c528262ad855f206d28168f5886b0f4a201ca1d8338831b0634534834114cd06361a383431505047e0c6819303a614fa058c12f023e3cea056c4f50ffa1ffc91d8775076e02c405681e29403111426283b72b0613d24fec44b1c3927de1ef93a9254620f24f9d5352446218212bc44104ad27ae0dd8055037106f602d8057037927a6080935693b715cc27349d58e160cac99443378c3648dc19b49cf85a63b64a2049c98c764cda4e1ce712a7506ae1a28e53035526ee10994a2936703f40c749ad80aa4dd245ac2130df222d48b782e8934f52c4a6186ae9343142427246078c6e18cc5b245f59a2e18dc5b645eb88a64b5a0fec1fd0c0e17ac30085f51b5d17ae3038db70b5e181c2f5472590fe111c392496b8c76371a4b2c3451c7d150e2a18f51047e427a4b0c51f0d961b824adc70d0c76395a4aad5970dc12546a5882e8929b414c2e149478b4a4fd24a0d39b14510b9e169832102520b9a49dc2d306423a7a496c14b0a0a242c11289151222124c272491586423762488c321122a2442492c5ab0bb5245602d805102d9244601b811b2581242e169832123d923fe17e822524ae559ca5c88de91f30b4c2d2940f273d238e1a48341150d23662a98aa691ab074ca0d48d38d3e1ab418b48c585760d92438c40310e214c20cec06d0339230627f8eb0916b0e741d284b32945228e16b811f1da9227e1a58637270122561a58637011e15549c148918c7a171242dc60118591d8e3a981168e33092c1668343066d128627784a08ca3158425b83eb2ac91286240838f0aa212822ecc11f037104d6108813505d114ee35a946486030364180449b8a521c62181c6f7037d0bfe0e881b6851f036c6e94201a40a549416041fd8a763ccc7d38cfa833b07d446f413985ba237a06ed515240a0a5201fca29045900360068ee3047208fc44f4025840208a2006c03f00d2001409c8fcb004a172400680dd1f720a3c32980c681bb003409c8fcb000a01a401f894d001a00942e48fc102723f2c0028069007e10e41e680c708a607f47e187eb06e63e1a006c0250b923f0409c8fcb000a01a40068de701ca039c7dc8fc508720f340ce8fb50bb208f47d98fbb00a248140fa82fd006e250446f836d06fe3efc1dc8fc324da03720cec0bb000a2552012c005033a) (ReplayFast.packedGroup 6 0x42bc9a58565138a4a1cab086230b8122e615a88b082c724244468729126e0cbc49e80c311721ca401c80b700da01ac03482c90442422481d90bb1e82077c118894302c60b8485e909709960becaac49438a3605a249eca61056a030a49bc9090e5202dc0368069059224dc1708222926f24dc27592ca926f1ca449b832f14a124de24e80c300d224341fc8385046251544de8f9528d622e4530862f0b4a0d244e293d913f1243628d8230921308c428d8936911b08c428d888d121a24dc3048908926f01a4a2e488d865e1ca23a3c06900d604b40b445b38b66459a394d47900da01a47b58601a18208e47b745fb838e078a257cd85021e00e4035806902de04942758505111a25f42a989a30e5226e2124c13304925592061c231095e24dc06189490a021802061c9370a361d1c25780c312da1ae48e7884b0fe624dc03485fb07f2255c1c2839f127a26a44a148c5935a412a061c65f126e030c03694550a32257432d864322ba173c8794747918a1d1c4b648c5895e13ac3008949126e01a427789430bf60fe41cf8956915704b482b4747895e24dca2a85f312b91806035934b0c0229b44b64601938a17bc4ae44af92ce08c449b846b00d2146c79b43b18aba22aa198c8c50e8e474416b86ad131a04b4768832b066212ec02f803729ae37b2198c8c50c021454275812d23a20ec435083310d560cac8f486f90a92158425785bf09522de4539919d19db33b46d88e158c0a33d2676c5f90bda33ba539c343068a29e42fb8a72933b1c540b348c5a3a204b476882130c0214543508331118a271c1bf48c586561d1c46280b90176511c32c48c5825a0cac8f48ed123a21a8419886010a2a084c27f8c3f118a04140b348c5918a0dfa254c6ab0d421a9c35684a88e8f04b44ce4601825a0cac8f48747120e18023a3c0691e6118060968ed123a21ab425c805f06560b5c3508331131a1d1c01b839d0c020dfa544c05f1bd922be1a1834514d5180602f89af04310ec6096832b23d222bc30083b10a224b2a42dc60317fd18064c6885b025a3b4419591d10d5a0b5c11891e9115e017c01b839d185a1d1c5fe86a10662180461a485b86564744356812d046247a445786a1066230d43a38bfd15124bf442d4a89865608c40968ed123a21ab48f488af0e8e2ff45448e2b05ae1be401b8edb29fa30b2544c2170422017c02b8c09185a2c44ab2838b1512023c80447479ca623341cc8746931b0b548e84513873e144c36d86f50dee263225ec56109792d6e34e869f0a263a12256c0ff095a3aaa513c5a903ea17023a1cb5b09de2d4a34ac04f00ed175e56c856715a5126e1738076881b08243cb8f1a86ff0dfc3018fa90c1a33b21bfc37f2aba33ea1bfc5ff1f510c260fa8023044e47fc7dc83090d2906061e3818086130144011807700d207d438a80e701763efc20680b5044e47fc2eb82d31c2a1b3c24c8fb928a602e489486af0e86459419083090b9203248889525064e05847d0919f06fe556ca2385990dea126c2df8e2104c23f0c3058d9f144e3f168a883cd229d3f0e7e2915f22b6454c3338fc29f8b4edc669860327691a560288077153a384a24dc49b20810c26011871500a201dc07380bb1f7e10348ff85d703ea1a5411341078612052c24c81068d2b13ac36780e7016a01a416983210932385435791a10d293efe0fa80510046089c03b91ff016a01a47df4695a2ca3f1469b42338d2a003c1194fd38a7a47d27e5c07b01023f721bfc0890d5e0dfc7d04fc9810a45fc24c89b29f8f05f4a16486f8c8221ba7e2d4530b31126e889910f2236445c88c90790832126a7e1c2350f8e49b494587eb1bd61e4c8084fc1888e0ef27dac4ef1aed3abe36884e526961a943568e149b6736cc6b98d8d1e32349a72cc2ad056a2e12724c6b30d6a354a723c07f00f602048004e418c763362716c50d0aba12f2715d165097538963018c789acf180c6b34e15a80a439a4d6c9ad09aa131c8a049ada286132c8a4402383ea3ed40fa80230451040603f8067088e49ba011c02300d248140028fbe804726b4080802307e638362278658935b07d44d6402383ea008c4d6c1612582089a011c10103ea01440348e0d135a4d2c9958e210046538485640238e764dbc3398022935b0404706846708d607d4028806923fe4ec4710863b1c2a495c902830d060a378c8f492d5025a26b471286730cee4bdc7df85db0df604fc04286a90a8e158a712c63b03ea097c1494e1583ea47fc1138e138d9e37a2500c49f1401383608083f29c0704ac25c4de985a63832568c153258124462629042827f022409f8bc289331b9424c4747a2ca54c224cc6af076712641d9473b9e42124c9a744978abe06e21d9c497006d04fe1bf8ed8820307d41148069000a48147df85d70d9e0bb42e48fb900ea0fbc8fd83c103ea4b0416f832122522444080831706da0de41bd86e510ba4c2c6148d5f25063abc39d8747027e384c7158e2d1c2a38946f483b3098a066c56847478ebe49a43e78775077239647018e41033654d209fc747027e391c2638e489f7f1b3c0fa85db0b562f0a7dec32b06c53eee1a488429f7307d47dac1531f693ede64d860319493ed60ac91e9044d3ece2ab870720453c9e25691a684a707c414f82529a3f3c9c68f4fb1893204327d7d1a528c53eb62638e809f57)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x219c9818449109632f45558c5521d639b41ad860f04ce077c5804fe38a0e2ffc5fc8a8521d63f263198bf693d72eac5c38a7b17461ae42a984a18942259219ac55f1d1a26bc1ab81d903a254740dd89eb108d04de1bf8335026e13ac7c9c12506563b444d78f9302e104de1bf83351f92216c1669017026e3f86092832b1da226bc7c981669f933f245d44fdd86864e927e4c3351f4e216c7d082cd202e04dc092832b1da226740354fa78c062eaa19acf6b06fe3f0c19a8f6b8c06337a71dc63319590cd642d837f06a20cd471d8f6b1f91210616691691cf621047d34f6b8abe1c2c35e86b11ed60d0449b863b26361b940bb8c5918a2302c2d084830e664a3271dce3b1f93157c3858125037205cc95f87a70f5a4b744398e7523d613aca7a433586fe2eac5d48b87066a3f0e385810a866b0cd45d444a18c662e8219acba317260d043588bad0c4e0cd43728ef715fe2e848d4855107fe37cc25043358c4e2e8c3588ba7066a2e827a0c8ab19cd38be2888f40823f081c71792b107fe047a7dfc17d0a9e3f7a7dcc70f06d13ebe662890927413ea62a88cb68a8b13ac0c48ba50aae15bc2a24f9d9f3a329a420ce6d1096214c22490170f4a1ee495f956306b60a8406c88409f4313ac1958a5299572e1c1a28a7a8ff71fec4354a53a4a632ac5294f67a6ce335237ec6fd1ece2a8a7cac6c30eba4a243ce886b0aca0bd417b86ff043604dc31f8fae9ed72fe41a08c4c820f041c5514f678aa6153c65c4f418abe38440dc91111de605a219ec24b0679380ea9f8e029e771534656433d880612140be833d0a653ce602f896c9e6f0ab413c4edb86423b6a798c5f719d13b6e09691e8891b2aa42aa8cac80db12ec036848f091a08443a4c20b006d141e283874917d13abe2b081be9d57082c4b64e718ac204cc3a384bd205e017c9624e3b97fe0d0462a4b0b84961cb249bc93717d20d1c5854e2b85ba2a22552c1d10371042e2b08de7024e14442ca810b0371041e55984ef1549006600c8106895b00642564e03803238aa6f7c0191d5d37b600c8fc88933006424c43b380320eca09fc019027d361600c8e028e77006439d433180320cc2685c0191d5504ae00c812a998f006479c4131803204c2622c01918892f0e00c8bc2995700646f749bb803226ea45ac019116924b600c892c91f3006447c4951803225424e1c019138523fe00c88fe93d300644f44c7d80323cea614c019288502c600c80b0963b006458e49a78032269a4e7c019139d28b600c8a2c96d300645b448df8032237a09cc0190271110e00c844294e70064a654a65803239c2466c0191199298600c926294a30064a5a481f8032207a521c01929a127e600c94b693eb006453249dd803252c24ebc019294d272e00c94a2938b0064a5249bd8032511a4d6c0191ecd26a600c92728f0f00643c349a3803238ea4ccc0191851263600c8c7c9317006468549878032470a4bec019235520ee00c883a92f300648c540c78032031a236c01908d900de00c803692db00648b24967803245b226ec4dd15260d2c58d495d8a9615446554957868638fa3a4c341068a2a4a2dac5530aa22a82250c74d0eb61fd494d85b5189631742508c4e8b6b16d4125914b17622e842508ba48b6b32cc67c84a1199916ce2a98aa88b631aec24082cd0b6616c42da87489293459c3478e3e92871474a9c47238e46301a46cc6bd1c7d1bf62a588d88dab0d0c37e43358b42100c241838f0aa20d048b387d723b61b5419a493d80624e1249bc34306822c6a484ccc5289a33ba476c4d5198d231e1c78c4c8463006409794b282c71c2c9c3406981d2398200cc01900d20cb4034816304610e4e1b783929173120470548b1842618f445f45d586563a32257c70d1c990a6e89890cb0baa44f2035c70f06d501a60349361046201ac0348979053612ba035c23100320cac035406980d208c2036c06d05d1229e0998e670d5a55923a3c1331cce1ab425b47298e1a4a92203c3451bc107ae1a2840683cb0b3410f82f4827704ec17440a983d602a40f2406980d20a6e195801880d3146c03441638a3a01a2035c51100d301ac034816e82771ab481740c39d6e3b12060c439076d02de2918e1c80db1ab425d4039a1b6173c8a24027826612f200cc72906421ca401c80b700320cbc4cc4019816e006496c80390c0617dc4c394c71315006601c80b711da030c060806d00d601a400c80270276231c11182190bee262c9a185df06aa25f431f93031f0e4fc209dc0b7007201b403482230426180c4c340b782c622e414d813b042602dc3a388a6816f02dc160863919b208c209dc1630e5222c409d829b9172058c3948019004e0864197890913ba290c14d85ff14c10a6e14d863b12be08c2486c9ad209924260b187470c06272a09dc0690a2a04ea45cc909016e01b4034894291630cbc4ee47478a2a1d1a453c60913ad225e28a888da3aa1ab473345ef8c7a3b4a0b1c163024a01ac034890d02d1058e446806b1212058c45c8937127a22c444b8509269627142f788a6927b24f42758729016e01b4035806902d20b844a1c2c9044524f6061834922d2214c3dc835a926f08c40b184ef1172242428d90e301820d5488648b982c624244468729018601ac03488b9069224342a98169021e0b8449b84ef24ce26e249bc9f500d6) (ReplayFast.packedGroup 6 0x1a0a66ac005018d32ae05c9414862b3b6c18a4ae5826a3aaa555c6e509161aba539c0b3163d26e63018ae4924b180c6c047d782fa1f5a098c6a9026219422eec96d14e50c5655582d91372177418a81d9000a24943298caa924b0c540ec8cd5124a29aa66ac00519550c5619082d30d9e00146f4831503ae32ac3298924995716042c1870b0a3622ba2eec2d9155626e466a8def0bb9008e01183f68bbb0b6455589b919aa1e243678005195617726f7c789124b0894367892499e3057cabc4cd5a73a27564ea86031a8d2756301938a93731b3c0a589b913a932e600f8cb8997b01741744cb984220ba402a8eee995f0d1c5884aab85a62aac09692f4995716b46554925924a00145e14ba98e161be42c3867895572aac5d487890d9e177c2ed8225000a32ae2d58bc2975b16b45d64c5585e205a25d6c6a90b5604ac25b4a8b8c062a2a5d4c60d0c0633242778cbc974f0d240c64b358e161be42c6867895572aac367800512592aae3068f6a83831c2c1ad82a503812476385902b08e224742ca495d89e62572550c6f90dee19ea549cd0b097529ae32985de940b076406349d58a123c849aa934b0922176c81b893a939303f40c945b388aa031a16cc6030da616cc4e482d893a305346f749c986fe26e600293550aea15cc063846d00ea545a16cc6d305b2557a42dc63704f10b6630482d90b6630ec6b9912915de1b4c002837f0e1e146c4578d8d0ace0d1450242d98da60dfc3048c9b1ae644a457785b3000a26e416c8d8d0ace216c61d49b995de354427785531cea212c3f989b9132f043c9604965855a4bca457c5570b3616542b8846c90b70d2450242d98dca146c245905711ba0b641cc812a9083154c2a58ada907708949ed478d83163ec23c4c63f26051d2e0a2816c8e670d3406345e98c620ac4ab845b585a64b04190883b05c516ce3048d9e8b630d24875454593d24eba250c493185111262da8f9c84a72ab41a58b36823f29ac2aa8b2c82170dfc09b8bb10216094c08f8ce6866b18fc4e3411f99de301c19a8ab3089233744e48b3d0c6a122c372855d068a38a4aa18cf90496558c3d483771002047c13b44498a9e05f4224942d19a1112627c953d13a10cd65598cc5066a33742ab86e50aa60d1438682cd089238a498d9543289a32dc59e8cf904961684ab183370f5218fc1bb87e304ea4e442194335868a0b3435986c302fa120c95f87a71026168467c4253826e339c085837f06560cd2085c13719ce04dc677837f0e16112462e8c0706821acc5d886c304a613ac0858ab31f7e33742ab82f90aa61282085c70b180e31741a08bb10d86157c17c8fa90216331217cd4f52511094e09b8cef0892317460383410d662ec44cb899b04a62acc7df82f919ba12867a08cc4889318cc65b42f98aa60d0435986c31f7e3eec8c695750e9a4a240ee81df053a11243fa942f289a4c72129c37f0e1604dc62e8c07176233e40858cef0c4e0d0416686b3198a3ebc66e86e51dee2cf465b8551245d067e2b28178826f067c198813682f315740bc421b89f227420bcc4f90b2904de250837f033e04dc0bc825310b60be466f84cf059a1af435885450f3a21ac17a85e90dfe086c670863f0bbd151671d944a85f3094c42d860305f1141e37285571c510be61a286b1197a154c2778cc905f24afc65787ad0dda18dc4ea8b3484a713ac3588aa315562a140838aa9059a2a842da86330bd22ab47ca89d5115d05e625086bd033e04dc1bf865f1cea212c42487a50f36141c42d82cd1cf60d14981901705ea4afcab181790a8a337c12984cf8b6632ea129c1f10892073435e86b112ca3f743138253002a1e242cf92690e66133c09e45459cea212c3d283452ac64afc0be8173059a21243cd86bd05ea086c73d93030892405c0e685650d6215142d885570a8211fc34f86a90e6617842cf85a119e116c61a286bd0d621bf465c89651fba16c431382530ada1f4c3c64545868a32f47b390eb0dca155c3118e288a0f39d44258aab150a4c0c31f89c7154622bc53585b5274912860cf813717560cc453d8ba30aa61ae45c384a114f62e8c6558b870d6213bc2a28ba71742120c0be87d71759067e09b837f033e3dac3a586bd0a0e1ac454984eb108213ac301855d0e162aac2ca85650a72281466a848b276521062ae870b0a0e2ffc54285950aca21045fb4a9390ce099e2b2826693d71574aa6474b8a0e2eac53d8ba90e9613ac35c86b10e1615742ca8ba10aca2106319855525111d2e43385651752099e288870b0aba16520cfc13706fe067c7d38f6b09d6141c1338603059a32f462a84ef19920be495f87a70f4a1e7c7a242f982e6536c7b342678a0e2ffc5fc8be9150a154c7e481c98e161ac43ae918d250e21ac15285651d76165431f86f90cf5067e09b850713d61af43a591cf1096212442987a50fe61e6c3dc8867260611245fe82cd257e558c80b82f905ea01f40e480f703e20a7c1338a931cda21041ad8199033e3a4c4dc8cba95271af48e7884b0d622a4c54b8c4d12ca4e942d88f2525ca3a023a5c9eb0d7a141c73a88672606212c424885308921e943cd87b91fc60b3495f9563202e0be417a81c903e20a7c1338fe91cda21041ad81df033e1d2c4b293a526263c927f4c1730d622a4c626817d0aa631442d894db189d099e73a88530f72)) (q (ReplayFast.packedGroup 6 0x44a430686fd1986095466745dd922a0c84282814b16ee242a2dcccc3199e31a465a43258df21bd419285b580d60d9c2ca898d0b350b169f282c507d6163e9a686f90dea38d42cb42c5a69a1be437a8e350b29006600c80c3058912ee31e9492860b0e7c17e820f042e25b4a9842fd800a170c4a685a705f90b16304824f8bee368a04fc60d0da63f6c2fb8cf280330b6400c809f0736080600283051229027e16c809f0b4a170c3678e6c813f12ec1fb80188047008c2e1401985b2531c16c86cf01861b4c00280190de2245404f824f017630fc107821706420c1476c896d25d234dc2908201061605ba100c321224505063048c5a813f0b6400c89150de2080200cc2d90b4a1b3c0618005269a16fc02f801901760b1461f82d322520c141be809f06f22c7c0bb401985b24d342d285bf01861b4c0a091290031050600281410cb23c520a0c05f138a0ea45218141206a3a1a25dc2d9089e030c23c8ec72051113e227902881db3b1c7ac40c385b2001406180ed198e00cc2da40ed85b218e4061858f01da058c66c84bb2521163e16c86391cf6030a272c50107f512ee16c863901862504a928a29041e046c173414f8b461862061c0ed05b218e400280c30aba53f40b6814f29d604ac4dd44a7825654321afc55d08aa165a0a7c0ed0e160b6431c814f0cf218fc061855d0b2e166c2b284eb0b1d098e2b8859682db00741d282631545053e07686d305b200a481c84590c72030ca7e855d000a05b40a783850b7e1aa42d4812b0975053e358814e863b17dc6584263a9fa00142df86a90d461a74549416d88d218e4a7e80050d9e4ec49cf85a500be47ec2f09029044a19cc4b685dd163e269a061c0c305b2084c06182d90c7205162e385c1293e1aac02e8ed481870b640b685a7265600d401086d30052029c076870b028a08a40618e4d23f618342fb85b9166e32c40478aac81870b640b685a726560e1431c80ed0e161b4c01481450d62030c2ea91632a1611640a7c60d0bee2cdc65891331559030e36982d90052030c07681450c7205b4010949f040e0a9413185a726560e1418e870b029e1c2c16c86390d6200141a69525130e043c234928d0fe63b9425386e9161a1c420b6c2d9181a05b4a8785bb104105b616c80ed0da600a40a28c0d02da001430b8d3e863b183422442c188e211a46e842638da61ac469d860d020e17dc59b8cb10c5609e20b6c6390e1616a4114869d0d5605b418e82c104c63932160c70b06be053e160916308e2542a0a2c0050d9e4ec49cf805f1d3e00cc1bd837920324ba481489cf0612194c0bb8b1f24964c841a689bc8187052c16c80ed028a053c38586392a1615cc061414f8da218e475b84e50b123b120a2c6d10e1618e400293b1273e169471d81450d063a7c787849311fe053c27482d31d7a261ca794e9f8b4a30320a2c5a50da238ec31c800508e23adc0a780c682430484ab240ed9d3e0b640a280ec85cf00147a041458c72001419082e7042e083c0a2932b07362332173c3210b820b9c0a24f41935229942df4f31873e4f1a40ec81d0aa217dc68d4ee58fe61d742538b54963b0e7c28a8b1c9d97207427785f71ad120762fb8d48828b001440e814514c93a7e16c80ed0c7239ee95e839b273e00141824e6d86124ba2711cc7709de31b2563d369158d139631c8eb709c9303631c932b181a1702076c0ed1b0b18349594c97a6fa0a4a5bbc30902dd2c76a7e80050b7e1aa42d48d84903b1aac40e4aab86621482551c0050b8e17041d28a6493eb001453288df265524ee07d82e8903b1a740b647118c1a2a8a30bc14512f112be08d8978884b47ec38a84ae860b083c5e1416d82da0c6217ec5a9025505b6513822881db1b4c16c80290c724ec49cf80ed0033017c2d286cf000a0064a7e85e1138a08942ee803712da04ac42e8e228033017c2d286cf000a4f7c1d48eb70a4234dc97483090dae3b5c8cf801905fa05b2076c6cf029603b424484ff09c903b60a586d305b203b431c8eb72506523ca79893a8403169400289f48283052c3678e9f11fe0c72076d3b1273e017c2d286cf0b9218e4176800504020c14a7e85e1138a08941848aab0bba00dc2bc8b4b25f2559c32580ed0e220c2c30b814108490c169d8939f00be1b3c31c80051d6e46dc2908d3725d20c2436b89ce84034ec49cf805f0d9e18e40028325163a0894184820129fa564c01b4201a73e0c9436780052762017c58e83090b4a38ec386863907523adc76583051c9a256c15f8201034a467a182d4111cf615fc1828ee488530d1c1a48a7087fb4064a7f83fc862b00145bb42d985b23cc418a8eef0a3611ac214863f103a1ae430185f7192e30dc1a086ff10e61ee40e04b778c761e1c3414429862a3bbc40e82d91e6211ac0b1867d0c4618ec90f82a50d624c843018d230bee325c61b8dad16ee4bcc1a0918d04961ecc8808791085209d25d3c6b11e4a180c2fb8c972ae230da584c5f7192d06360c68ba7068a0d2c58445478a8e10441718ba9806a008410c481d903a0d3479882d9062a3bbc18f846b28b639b4700845517513cc618a8d9d8c06367240ec2d90e1a2072691c5f71a453c9630193a69b3b17dc6ce425d806a0972777c6030c1a3cc2755c16b02de013c9ae4e7b88ea03a41b14e6d8e1a00144c3836a9c77194c2ed4def857e) (q (ReplayFast.packedGroup 6 0x2c92034c107031a23ac083801906a20634916809f00d204b428a8ea102ba48c44774069a45a458c152809f00d2205c4ea919d1cea214c3dc835b164e323a4aec63f12af1ac435c924291d7027c9ce856516f24a1a46cc60317dd01a6002867300d2177a40bc00511d6545a3a5c0190c062f4a083c32b020d165e9d68a74820f0cc4386836b020e23642cb809f020e20545bc874a8b2f1ba400c8107000a165c9028a6b130e375c09b881711b32a2c1a1860314e1205e083881516f2236240ac0190c0629fa3c6c60316dd041e198810706960d1418ec6031625041e5bc8107013e1ac43ae884b063a1d2c66c86f9288a3b023a5c46b0d621d74425870d003200141958597240a29ac4c3836703b251142cc431d863a1ba6195870d06d50c7608386bd00320cac2cb9205000a29ac4c38dd71c7e04de27589d50d9a4d2c2f041078662041c18e86e9069604dc00c86b10e96349444a824b17191d2e103832b0b2d1ba600c86031769165e00c84f389520b8a1fec6cd25d10c7600c8603160509e69b684a907e60df41d742538952051c614415da0720ff209bc0190c062ef2083c0190c062f6204fc107013e041c369815d0bee1834083859709e61c8c09b8f4d063a13cc59b82530aaa1ac43ae87b304f25254a6e42798d6213cc7a6831d166e1c2c31c832b06d622fc152820704f1165e0838d8489e70014777821329d6530469f86ab0b4e3b5402e811b006d137601988cc894f18fc7374189828e4d2a0aec0291ddd050664b8290820f0064369860d020e531c08541078c1a041c00c86d3000a129c08586e9031205042b081330e8e205ca6b84eb13f20b744bc84f302ba1e3435e8511102a24dc71f41418c1a129c3a5860d094e062435886e909ba13cc3ad929b0282165ca89914b180925262ae8744913f083c4b64817800a275c9f248159e76334a3a3c5610266535c3a384b7091e25e23a5c609196a155455844a78c1a041c00c86d30d62001409b863900524ec49cf94fd074a081c391820f12da062426e874b094e1b4c01486b1091a3b7c3ad863f28cd1d2e57f8b9314f63cdc5d047238e462cb43148b388e4718ac31b8cb28e231bf455f854d15c11bf62aa854f1a290f461e88f7e8013002477a45b99fca3e447bb4545844e177a249cb2519321c645f741898662041e09b94c7020e06243068609198506260838137000a18342a2889f0dfa081c0c4871109d613bc3918609199e1b3424985b88e47157c1078979046206fc0dc9111020605a2388c1410dd200643048baf167632d42a891ac8313050400c85970e22062499f4711926e1ba435894f10eba1bb471f884b0f2e1af43a5881515fd1bf644f81070c1a1514374813700324f949a6838512ae205c49b86fd0e461c4237ec937129215446258b2d19662e8437e8bf6902f0e14374895d09d6049440b49578dd253c449b899f0312252244fc1070c1a151437484dd0282182459d8ab121d60ab4565474b975e4cfc8b447118d62544c0a045b99c6a4d222a2c6090032041c3068baf026e151435e8b3b0dd216e46728fa116761ba465a855112ae30122dcc019042e083c0028ab109e20d2c7788ccf06561d2c4664545820e183409b934d196a15449f293df0de20e1459d86e90b4a0064002889f1562267c388802109520ba42a285b8933f2cec374933f12920d0c602489f8aa233dc358834b113e25241ff840309de4cfc66d8df3199d25764ae85511a622d345db8c650dfa303a4aec94911ff23fc1a08347162d23fe594834317e51c8e2a8854909de13ac9a686f512ba408c65441898da606249a2948b16660ac45858722902f3e2ca578e108e230ea4a8780591c211ba63748cf70c562cea279c01909e51ba63128631167113ce3048bae89e3154c2a88abe820f04dca638107026e4e7c10393b1070a1b4c01480190d6213cc37488df0e2251a45aa84f1165e3cdc65344f18d6213c45a883e3158644cc67e46e9826e041c27986d300521ae48e788530f7223fc3068c4d27ba2cba279c107026e006436988df102e34eca348d3709e613bc37448ff8c1a137246fd39f041e4ec400285a50d9a12a471d83512ace1abc24a88de8dd32cc431586e8884b48142ef4107826e4e7c9d8863900321ac4386860d11fe041c5d18425165e33045fc8259059a092c91784d31cb523fea638136820f183409b939f0da600a400c86b1041e089c40b84ef11fe041c69d85df174a2cc45fd85530c7e18acaba48ff803204dc9cf820f044e4ec402f80051e1e208619588cc902f006409b87f3a73e083c11387890bbd0cf6166833c8e97481478746e989d613bc5d28b310dd232a237ec24b133d1ba61a38551039104de00c86d30c1a04da30cc5f71aa9185e02b805b037d149e15685268bbb18242fb8c9e85b317dc16c8db90c5234b2192c63d1c510b66312862f1a55095668d85511a91030e9f98d4c80333b6c0618255013e006416c8005122a44a428d821329c2177431183250c1217dc6aa88171aee284c69645dd84aa0b6448a8217041e030c04f800505ce00cc5e145978c12183467b8c0504962cea12ac2d90d9e006406182550dea1be48148e350cb2113c2cb425585b2245410b820f06421b3c00c82550a360b9c736811b0e95095630482d9018600642ee85a50b7e0e143678915041e0b4c00282170932) (ReplayFast.packedGroup 6 0x37608380b1013e001413c8211041625b44f2809f0162041c13c820b0422001406e896d119a0e64a9840dd803202c406e8005013e041c101865304f204dc31d951f0ce24cdc3c382bd0422082c4b682e105ba1f540ae95311e4a0e6401b8143021a05cc492942d1acd04de08380b1013e037413c8211000a082c4b6863b0d061bdc09b4279803212a409842038c76006400292f70cf21bdc10181350262076e105896d026d04c609682e881bb041c058809f000a03742b08131026601b432883a107321a7c35286ad091e272c0ce85e081bb02c404f846f0c7600640ed867325ee080c65c80a101ba177a101c6ad0d424b3c7c141db88de18ec0a082031972028491f41378a2a12dc28a84b50255041e08380b10c76027c09b81db12b604846ce8ef702c609469b5949683b7027c23581370162061e0908d9c82db180c69186290bee36b209bc107003204dc329842504a2504a09bc107013e281c08380b1298e061c4ad81db041618ec002816d0f0e2fc409b812506061e2433c416d8162061c04f94c70c761a0c33e86ef02d9061e05894c7020e027c00c831d0162041c00c81db0416061c3398544830f027c2378005018e027c08380b1298e076c105801906a211ac0c381378032089c27589d5026e1b340eb896709bd061e00c8107030e12a496a41878162082c108809f08d6041c00282e11dc6302c13c8143030e1cec2bc42798032001463e803712ce0e0c8fd83eb2419076e00c84a92825061e0c3814303b5070618485de820f027c083846f01620af472080bb01720c54377867d0cba04840b6c78909d600644ea86cd04f1041e058809f020e048600288de820f0064058863b013e041c09080c508ce00140b684eb1b3a1c2c4be859882db02c404f810700320484233895b09ba1ae48e788530f7205b415292f30fe505b67208d9c824318ec535822710ee0372083c0b1013e001446f88830d7202c404f8005102e0484720851b0f0e4e742b88565020e027c058863b02c618fc72082a508d61bfc435886d10e6201c96e87b91cea070471284ef02d907060e092f3115104866ce88830162205c4ea8019016218ec09082a5260618fc2ef9515028104864dc8121068a0d2446c48a986922a2a40bc32b135d04864ea86b9239e214c3dc812106b622a440b48838162027c002888311bf331c109884b02360ba2441c09f016218ec00c815d103a36720aec5090c760014366886702ba031a433c4a90d52259c2f0820b2a2a0ba41718cf105292076235870b2a15165e79286b10dda1cac3f98a19046e2e9a270c46f057e24020c6c46f1bdd05b64418c7082430d6c54b40b1813e06342cb80b10c7200142b08983073e05b4354812114c902c62cb818d0c7202c404f84e108d61c2c0b18cd92a161154a8e929089c3165c0c686390162027c0028125103a212c9fe940705d2083c173886716e63b2c24a814709c217dc6488341185d138676584eb250e15942704867831a165c04f800510964ff431c812505d2083c17380331aca02c42fb88df10ce051c2b290ae91bf219c95d8d8290971aac16a82d7109326a499547f38c0617dc61b45978162063404f8a071b390636058818d013e1c2c235945b0df23804635816289bb180c584418d831a027c2cb8983073e1aa4a98418d89ba02c40c686b126fe2dcc3ae87b30bee3244a4a8b7089bb027c2cb832b0c72001445f8217041e1374173459781623672249cfab03a2072643c82e48163027c0348a07003201a405891d70ac2072427581331d5e124ca7f80b9183a05a2249c4bd24323aba214c34317d907260588069013e04cc35c8429239e214c3dc884922ea212c3d295210dfe1fcc31f81c906b60a944ab449187420e644ee40b180d2027c50380b1273e027c9d8839b00d2124c0028d051aca25e2058c069013e281c2cb84930a9201a400c800513aa1b342548d050dca124435785ab0b5a02c4530861705d1165e04f8069140e165a3c6cbb30aa22eea2cbc5971cea212c42987a50f721fcca4a878c8fe7006446c878d17361c64649474b9bae0d9c0ec84e8892701a42498a07013d1d0e17182eb025e2772118c23105d1149e11889dd05c9124e214801909262dcc3a588df1c461d0c1a385268e97205c0e488d906862c8a249c429092600643f9449396f21d2c35e91cf1c7e212c0e487a50c06124a475c1d903aa139a214c069013e006400284290b2e39ac9d8939f19aa0e6c90c820f12f208c4a4c48158b5a17822cbc01900d20c7404f4429817202ec1ab8a2c863b1c34a03832b1fc23e4c1b38509020907261a38341063905763668e1e80d301a404f815d2a420ec479241078da6180c083415d80d2152404f945b26fd041e0838d030aaa2b22083c5530aa22ae2034c107031a01a408381c90032001446f809f1cd65484214863f02ba031c385930309d624744578582885301a400c8425273d072600c88df013e18e49cf820f2a4248b41138cd90bbe18fc0aed3030e86388c5b98526820f01a404f939f27620e8c1cd832b041e00144664069820e01a42cb8815153205748ce84eb039226e20aec603085101a604f806902ba336437c945a82bb01a4083815d013e23ac0968b7912ba255e28a8005154212dc5d6869f0bb523ae0ae8b79102f255c8ce92870c7e13ac4ea85651b8905761a583490c06)))) (q (q (ReplayFast.packedGroup 6 0x153455b46b19a96154468e468d834610ca14ac08701060a5233ed1111e8507266fe81c889fb084c27e46718716231a214c429068232ba32bc2211b1505a60928e1103723a9c0b49576826b04b409a46198aba04b4a3086188ca33dd47be86151ea919362a88b4483bb084c80a92fd05c60e6c1d189dc826b077480a8213026a3b54a6b83a513b905a6092855f037e146c0b446198abe144425e93d318a904ee7168107041604ea30bc55f037e02746f38511258a12f20b4c1690c2e53fa214c4291645185e80a821311463b5435582d5135222422eec213073e04d22e9c6e50aae278a281c2490a0514b62d28656849309246ed839d030d140ea4e81331512092227ed0150c7a170435584f1a7fa29420edd0151146331a09ad2b103b622443558134859f032c16742638aae098a26fceef19d913762818fb2897313e479944b5819639fa127c0db049d129e0698a1c825f04bc237cddb0ca110263878dd286f7376c3a3431d8abe250a183c37b1e4d0bf603e8fca85e71ac47244105860e0412174c6cd12590b7603d8df885b31b2427e42cf808e3732162c1cb10210a3e0e3828e857b1534296424f887243c200bc081002d080e16984088287050c5ba41df8aa234920eed0151169076e80a89c2830f27e43a141439f462d4a097cddb13ad04ae31d895e820f0e841cc812b12da1f5204fc143025e027c06ec32b1161027e0978143020e037404f8609030e076a097c143020e037404f81dd0c7a0014a6382130bba171c1a483a3025e0af20eec10701ba182447f414381ba1b4caaf86030c120374083801918760d041a28c9b02862bba0edc1db151e0d0c53b41db868a0d2c58b41078c12041a0aecb1d0a2a04b437c8ec8825f53ac45189a91385041e097810703b5050e2549406825f050c08380dd013e006400281dd025e030c254815d282645ac90283fc83bb14543a34187824a0caca038ed111620b5416b821705ce1bd437c836b27aa06fa0a1c10703b6041c17e84df025f03741278107820e0374101810701ba027c00c8143058a061a083c2dd12920b7406e80190da60c74083855f025e557c36682e90952504c30b82191c422052097c0dd020e0b742af8019013e146c162812f05b218640928e110abe1ae400286b10972154494482f90aca1bd42cc8a510426211a083c31d05ba12fc06e86d3020e557c08380dd05b218642ee82bd0aa61ac427886ed0f721d6c3cd91751f760d6c75d81df03ba08dc15386490c9a2134179825b059e174a18ec09f0a360374369870f0baa0cac529836b020e557c06e801911622a9a16ec09f0a36037400c80050da6061c16e81250abe38440dc8ea72a5205a4aaf80730952504c18e93c713ca25b41059218863b061c06e84b5094e137216ec187013e037436986b1063a557c083812d115615748188e2d2a1a1bf43ad880508de159434f86d301ba557c04f851b003216542cc86f507da219c16e446f81ba180c6d9418780321ae404f851b000a0b640c381250abe1d1c0dc8e11025e3a9c9e9846f298e028a237c0dd08de186450984b8830f037435882d905fa041c0c382bd0c32473c2a98d6a8ca304cc4539565042e227a2cbc1d906ad13be52b8e8f147d129e06e9031142613ba0aec2d9298e38fc06e80190d621a3435e815d17c62c145c784a727d115c61438e8a825f0e8c30b812f129912e62fb8d2c85fb037404f839f05fa083c10b800512da392c68f8019097213ec0ae84eb05b238fa25cc39f09723a142d3812a89e303742fb8db885b3037416c94c715d913be3018d26896b180c6b9446d890a159c6f0416d89f636ba083c6090032027c06e84df02da0b1423694c70d72041c57686b10dda38fc3d684b4858b1b341fe822703ea0b1225ac4b509de35645df8c7316ae164c60a44b5979635ec63f8b5f0b26307a0b6c60902d90ba617484b482db006404f80dd09be11b40b6831d0aa61372236c51b000a0cac2ea84f102de04dc0a4846d09c913c625492e70612177c8288e0d1c0104de0b78137123505b606e84df0da61ac47db816d20621bb43dc84f1096a180ca4a8b7a896b006404f84a90a36001425a82e305ca01cc10581530e7513c604f80dd0a360ba416e81592696276c32c936e85bb037404f86b107f60fe422c83850c060b72174c019013e12a428d8005096a01cc0ac815f0e76082c17444b58032027c25486cd07f20d44713837d075e084465e416d81ba1ae425a816d1c7d137e304809f09be531c2a280dd15da4dfc00c86b1000a13c436683fd0952089c018820f144e4f943788385135a0ba423f810f0e9a1fd42528d4c8a8b085c4a344f1803203740ae916b09be531c576937f1c7d137e30481db81ba076a26ec6031aa112d606e9030857b182415e446f8bee35da212c70f0b350c763018aee820f13c408343159c1a4fa216ecd2715de44cc5bd42bd8bee2bd20a1c019028509e61a28fbe840700643018bda82db180c0b641db8c06367a0c3c5f71f6a35520b6cd5109de35ca0aec6bb0d7a2f2a0a1c5f717bd04de0b880fb02dd041e68385551599037604f80050162041c06e81218ac204cc03683a10732076c4e540dd81ba041c058863b013e048409b870b02c60d7c40e4137813e02c406e81868243041c1988019013e02c406e846b0d72048426e816d0fe60d04301859717a5) (ReplayFast.packedGroup 6 0x48c19581c9070742b47b1420388e616e20e4c32b06fe4fbc45f4123865601a408d812909e60b7c0918087016a044c9f78140824731f405881f51ec500b603491cd0e1a0cac03486e905760afc0e48a292a4a250416986d10246377401686d114522d1c52588f9103900b601682192762080a091c6d105a6122409181fb10ee086405f86390a5a11d4a8541c98e1a0cac1b392990dd20aec08982bf0656031c6eb81c9133a0baa0e4c6e9057e0aec08980c706620724386832b00d237540ec81d10706567c2b192a50013042c1d3800887070cac034870d0576044c15f80c721c21d2c35082e300b61a740ec81d10236110c94a932b0a8d072637482bf065601a4a08838308ea528422583310ac60724acf43b5883e393a1d6ced504261aaca6043ab8d660b521c1cdc108e50cf61a5808f29750c367cc8f7b227502c696684a1006d01a6058832b07920cac0588069061a01ac38a9490861b01a45558125065602c4a9282eb05ca1c5416b8363123605aa185ca2906ad02c6034830b0e1202c2185c30b00d22aac38780b086170c2c03442dd85ba0e9c1d588690266223479c84b686170cac52c42dd8ac20e9a058c125016101a6198806885ab082442d410182023d0a15cd21106d50a8e34f8382829f178c15c4137826e17342e79134826f43142e590ce820343141e790c881db002408540b3865a565c47b406981da0cac034881506561c3493a4069865601a451482e305aa2132034c0ed00d21c34058c32b099e0d9a034c2df0236016c19580ed0e1a26bcaad836700d20c6c0b78137016202cc69b81011c0e197422a859882030c6c69b81010e1a562421241019a6e001416040b3861e0c6c36b84df041e27d2058c30b057e02c42ef86530ce637442128fa50aae219a058c30b05ba177c3298dd11f4a2612034c0ed0e1a556c1958367135e04041518069067a18fc336830d26d603b41da832b135e02cc71487230aae02c46038cf519f233445598cb7029e3372186c0ed0e1a556c1958367135e0404151830d0b710cf6076870d2ab6040419589af06ce0a8c1868069076a19e431c84de861b19d477f86e5181602ca034c0ed065626bc386955b06ce040415183b50bbe194c3369203061a38a4224855710ce261c1a680691762301c67c8cd115662cf465b8cdd068a0cf2186c0ed0e1a556c1958367135e0a8c2dc82dd8ce6177a151c2bf05be016c90291ff1c420c341a693b11bba543c97c802f1cc104060ab80ed0e1a0cac1b3955b24220afc4d7825900b60d64290890323fe220c4c28ce30ca204044cc865d08a63c4c21a8e4705460b747968f0d1eaa3bac0e2829f0f110b767a48f0711da3d3a151c239218a422c81e90cd219213542534101a71e0eb444782dd05463ddc7b98f2d1efa3c347aa8f7101b6173c1b781c502010b767958f491e8e3d447738f071e7e3d2c1b7843d0b960a840e282dc911f08e4862908b219e430c86480d3087a172c70746518ce6539c55d82390ca1220e076870d0656240c1938367135e016c1ab92990cba5044004938f075921de02d81fb0d5e342c2d3821890cf264c4bb89171196223c4ca89808f13033477042a3853e0a8c7b04269a1323fb413490b081db03b43c48853813e36fc3058cf8909b089c30843ada87e0eb23c4c0ed0f1111b61a2846c90830cac165481d86565494169942102ae0c62276d54706ad03b604f80ec826f04dc2768362902b3764408c2eb009e1fee03b80b901ca0d5c7de44ed82de375c827444388860de410783ac87931c2493a83c8899f0b94249c10502cd003601e803b001911f606981e886cb2c7c1b243c994ce0584175434f9aea159c6c742cb94d220549a38f7685730f2489640ed81da0ed426782b919a22acc67d8cc50d82154c31286b50fbe21aca258c0685731754195806b0ff60ed415282cb069e204423e84ed15ae190424981292b16343c80582b9011e2d82408c32b05961fec408434f903a0d3c276884085971754195806b076a2bf46bf8d5d0926120427682ca8ff741447068598899f03b41da85d5065601ac27584cf109a33445598cc50c821b0424084930aa61fec37f484d81da182c267447d8c4a34f468486410d82116c23e434f903a0d3c2fe8af0869f124c2a9810f109a17f42518d750fe219041a7484d890221062fe8d74903b17f46a947f784962d623cdc5530a962b8a267c4eb076a1754195806b19f62bf46bf8d5d09261204165c553021e128c3fb87f10fde0ddc94d86c1059636dc195806b054a0ae45c284cf1452081c78d8c48899f2e145f3871918910ae619592fd0c7a084c15c8e1727be538a165c38d099e23cc1658a4e876b0cac035870f2a36147440587150f3503b619583b519ce36ac2908d370c8244f40769161226d2046320913c899f16847af43b58656468c38492010656240c1da8aa915ce17c457443b58656240c526865506564bac7599299226a2f141da86251022133caba8bfc90231c24195836b10223e340b09139079e3df21dacda31ada0ed46724815a6460f0c7b848118e122934249836a8fe744d42e790ce8fab36d42ff8dbe8f370cac09b85d489270bac2499211110d1e2619591a30a3a369c3058ce287933de41e491308e8f0dac55383668dfb15342aa8ad88d7b2af410d4617824e185a35dc8411a82153c56446b98a9e)) (q (ReplayFast.packedGroup 6 0x3cbc66793f9260a52524c2c01919a1260666689811307027c66849818012313c1919425199e0ad4320910b058617fca638cc892ef027c66886c7298e3324797896d8bfe333a1e7c6ad23b100361e7800c92cf0ab45b5400d801a01c24afcac715d5257631c884892af255c12082371e91255e7b482392175251e9b893cb277912f60338081087e49c2247c34727110f762b08ea122f612f424783dc9287180c68c44338d6a288a04dc633071e3e7c103895b138e2d2404d84590c7e090c045941d1d1210ca49ec6b5272d24d61a08758925b05f471e492586a205da146d569051a464248dc437083220d248bc3c31481184e92a923b09aa11143098efc921b0104038951901a6423a484c93d03f524167c3890c920302e41644271855a09c247fd0c5088a4332408d43d010e25c44738811019f033c52f40239c1a008a47cccb7156623dc59e481d98ea2b3c6848b59103a0ab442d8dff264237da47bc2ad10b5209e1098dd88b8b3f1c61e42db8b8a209c725429f85b626a20f8c1f1053e2c02476c39f297d237e31e94e2804b1aa435185a70da22714012803685b708a416d45c58c7a16a410685c4904f1aa4907896c85b71b4416d4583a45a458c2c1422587fa08941f9936d13a226a239dc5551a51168e2d189048dfb1594413414b801225040a58a4a8d03147c004431985a60c6216dc2db2a0d105634084148c3f187c454464d8c9a2d4a0c3c1871b551ae637e86b91a21052e0a58f210e76089473e4319a3fe0c6246cc0c50cb9234e1a988d2919715446364619a3ae1862463c70f05ad21663dd8858917f0a94035484d909a538a45ac56710ed22a61c784a4914f023c93242d5855e0b522bbc1490aed227e16984a8829b1c2c0a6489b8c72226a131c70f04c5144e5ad851291231ab46f6458fa73e163a392c3411e510f1e1e38724911f036c49a488386f639c243bc485057901ae195806a90cf0aec72045778aee42ba204c46b0811053623585572b0d049e0938e2e804b0534012484d80aa213242ac5550861213612f821084631aac2d385a904611026280840890931c2c1f348418aae150240ecd09011e2d6220ec32b0012175420e85978b2e4e7240ad58f1811204615690f68ff735d46c78db51e3234a23fbc31902ae4b023cdca6509311e2631c8cd88e9713fc75a46759cb2329472c86748dd334a46c784031b6909c61a382710daf50e4a4a46a5823604a401b461b8bfe366a1b3d21b0eba1ad43438d5b0706186a02bc0a32432015a16bd407024a0cac76882d706d60d9c61c8efa80af015c453469f868247ba04bd377012d19d61578b2a8cdb08846134653989217fc61e46518ca22b8c2a68ac08ca315542a78d1689770aec31d80090426395c25d8e170b8d178e11590ad2a09176e10785b994ca21222b8c2af10b50c2e1f983f908960c2a1eec1bf07ba06e2276c4ed153e0d145fa4547a74612920d5c54f035514b657b85551a5d06b60d689088a4f1acc42a4423884636d2276c34906822a421eec05907b9134e2a88c12899f18cc37642ff8c0e344a034c069165601a417f44a199f232dc2018cdc88cb156c084444986821d7437687b30f5a4de21c6c555011e43b21c4c38d0711110ea56904e884730f41258b7c87bb06fc05180b923e90e361a1834717e90e2658c834116550e0e6ad87f7182d0d962e685cb21a10a8e2d582a30bb50d8e37292fe8617039c23c42bf805a0afc6db42ff869229e20c0c3dd03023f12160c6411ab90afe31686331a690846ac68290835b06b41088d5285131e6c6a2854f159d08461c4838d1a5106b61c5838d1a11033e06788e6830f458467340ed8a2e12dc37b86de80d30d2c1a38a9e805b18bc3168d2880130cac0048069005a28a4184890a805b002401680510ff500b64088009801244a40164009805a0cac03480090a0a294a004c02d065603b44d7800904265242004c069239a0cc4239800882471d0c10582110a4d03b6016832b01da0d8c1b586f7024a2a941ab40ed822600b419580ed030e0084092949102ce15c47c740ed81da00b41958069024a059c1b1814906ad03b60169407035a03b45d48113005a0cac38682df13ba015c091929906cd048e386898705fe0d9a076c02d280e06b409182df1c561a84076420386862a348d740ed865623dc07641ad8ef200b61958069005a06b414486a705c60b0415f832b051200b403481ad04050afe19582890d4e0b8c034802d035a0afc160c213135e0dfa15fc32b05121a9c171869b0d4a00b4387806905720d941b3874b06ad0a26144802d065601a42828b46851300b4195806b05120aec08982bf005a1c3c195806906ce14140b782c11ba215cc2cc4289805a0cac035832b00d200b40d6830b0846084c387828913de0e9c1b3810b09da0b2a185c02d00d20e0c28288eb0615108e195802d083b1c3c3a343838baa00b619581a50059080e35382e304b2134c37782b908461074232819b00322bec53c824b1521072637294e882474f447c6402d805a28a403494e100d200b416989412a4a28a4a1b890b023607d40028036805b01a48e68123005a0cac101948282470cac0e48123005a01a41c185a50792016c16f820f0426493c05843c9865613ca1c1c33102160e9c01684731081048e195812305d60e0c1958123039312a41724123805a) (q (ReplayFast.packedGroup 6 0x95e21e8986808b4334862857d1fda422c03d806701d2432421d83cd0192071c022888f24e219947a180e50cce42e2022c59301d2432421d83cd0c9a3d0c07290b9053242c429687eb0fd249b4704928b008a431c1b9841f28e2095c20284d520be148c779903c808b03a48648647008a48f484c4647884e191a326c59301d2432421d83cd019219943f5845f083e109c8638647a1860de48954593a19e164c85c80e51e86422c03383cd01d24324326864710661fac332c3cd120919367a1908b00f603a486483cd051e1cbc788459380f6019c07490c9079a0a74332888f211515f607080df1ec515c603087eb0fce4a84147800100e114b61e680e911a243221f1c3e32195141e80f84d386be431a1e6c0e921920f3486244bba61a0714234c15b20790ece6f28161203d0e06a3790b886bf065c0cd905f01fa25ca12ac87920bd085647090c0841b14f477940e981ce3d0c07482412171062e359862d0eb5030e1979106813b027404f94d4813b0274061818b055a1bac10a820715061e341ad87b30f4a083210ac09d0186062c15686b109a63c6c1bb87b725e50836061818b013a1ac42c984d2818708540618609041908561068d050dca15243948942841b53549bf870905ad06f61968902813b027432685491a0a1b940de8709263e3464aca8468813b027432681bda9aa4dfc30184fd1a3102763268d0506be02720c5c8cb18c5027606184691a3218f404e92bd0be6095204ec09d0f1a11a468c94eb0a9249f4061818b1352182ca78418b8d864dfc37592c90aca12ea04ec4691a3215249bf927d05a61b2ca7581bd0316083404e879a841b083410a879a837b1b2c1d9820d037a0e0424c43b38a0e53ac1d98e828a0f007c04ec09d11bd134e2698c08897751f437386eb18c610cc63644698bfe030a1afc64d26fe1524aca833f8d4e292219ac6c70db509d610994c084a305dc5399257034901b62b0813300d9005600a8c428463100c4374015866a328452a8251040e005457b827516fe08246d8812f0462355c91486b51b7a0cfc123427586be005427e8af6802b065c29684bb0f6609d45bf80151b7a11a47ae8db084eb12ec3d987911a5e0cd46508341055a18dc0478275049636ea25dc33519420d044b28bc916fe36f400ac0151b4911a619a8ca1068236f45e487b3026a355c40990ea84a30cd4650834104a2369400a8dbd056a11a440681351aae51cc697446984a20d7e6d280152abd094619a8ca116fe259415687b30f223c6c6dd401584a218ec385833523e60052128c70b04a22bdc1af8d570aba310c2e9931b0ae236521afc49d06be18ec2348db1028b084c0a244699c2a0d7e1288af706be355c2a984ba86bf11ac234870b0c760d7c2ae85d3083912ee25d8db104a2141c57b457190ba24b2283c6b3066a32841a4863b19b20a948c686331a5d12ee1288af71136355c2a986b50f120a9419a8ca1069234bc19a8ca1231a18a46dd425188d20cd41288ef688d31c2c31d8015802a19ea1b5ce9d2ae10056385863b002a11a433c40158ba61c2c31d801515ee157c20e8a550f0e07641b5401598860cd465082a50ba6365432f8261002a34ba20ed4e90df50dae19a8ca118860a94385863b0cbe098497d8d2f07ce365400a8af70abe3a5c96181bb266a4c3c92c846b222215f440c4015a5e61ec48ba87b3100e1e941a0817d0fc23ba434586970d2207ccac8931122fa005219ac3351885076e00481db09750cd620e83350dfe0dac25d8dbc86d7107419a865f101a18f437f8af70a0e0d141b58be10ae2204e3178d2e901b1ad409a8d568dff107427e83348a5323b4014433f8aa234ba19ad55f066a0cc46ab8dbb1b620dac5f082cd083a1c3431d880d0f4e21b43618813068a1c0437f8af70c2a0d8c19f85291b29204e1b58be10d8620c4ab143358662355c6d88dbb083a26b46de880d10520cd4a2f480d883a18ec38685a10d660dac5f082cd101a1b0c40984831b2a0d8c697852d013526b632f955e85ab1acc16a441d883a36922b8c6c318be490a20ec41d06d744a4514836b0426557c1b5831f135d0dae51482072a4a0c7c6978af716fe55b40478dfb0ae236f4386885b054a0daa283c54f1b4a141c6ca49a7a24a44742629122920b4a8478848c5920a23124cfc4c5078a3c2c3e5878b09ed02de0d080f100fa019c223829d15e61d9c05b8184933b1134502499580fe36424c9c999010628224c3c66108c113363b992450eea49a407b8e81030a12fc162c5230af1089e29482c4839300840e481a50042072401a8227099a261c58a8e26930f00840e482370a490f3e0048350839301dc05d9207039102c601784a9016103b609683cf01d9261638391709307260404f8cfa9303339428e8977865e46e2370c6c90a161b82183c307199625b42f68cc892db25dc0048307199625b441385e3174a08841a890c092db0024627830719962cc41a382ad12da2e946e48bfa92db0c1c66585f3199e50944b64977860e332c197896d8bee3342183c307199225dc668896d12ff1b1c79749779e460c1e4bf89770012313ca638b31055a2614107c2d30d9e1694a1283230586376474d86dd041e085c76b86f5093216fc183940092ef531c5d289770d86333431f8b3117f6474c38c49778012313c4c08ba512ee2cc44c186c7199a) (ReplayFast.packedGroup 6 0x20ca01dc1c72192036c05b90c300820f0400381531e86018407b88330cbe385c7f6807b00763c44022872f06b2037c14740f7838e036c3f587ed0ae24a843bb8f112ab211f47f682a72132484485c40b7830e432c8648041078202dc866843b211603dc81e81531e8654644fb8737032e1f1407c883481ef071c06d843b098e06d42b685230352417c07b8fad10ca1d7c0cb87c501f2117a0d4c0fd0352063c0f0c1d1218106a60cb81b103523fb20dac0db0f2a1f4c3f6877b08be06d450740b7a1160e140c38041016e40f40a983f4816f432406d80410782078407c842b20be03f40e98e37016e063a215c1e108561e0c253cfed094b001c6af442ba192061c865877524da0beea3f90c483c3071486481972a6a1dcc9458adf1fda06c4266905e830f061c86241b5832e03e20c3d08b02ae40f40e281611e86018486480db008214241e0812d013a39dc21c84a709aa1344866818700ba00140da905f00fa0fdc39e8765060242e417d8fed0076066c415809308560784aa987af068e461a180c0070602128e86784739332430217dc16105f50fde7a192a11e223fb47b182fb987218420dacf4300c201041e088d503a6431c0da92a11e223fb47b18611036248420dac0050872001c3f584bd018e11548678257132a0a7420f90b1217248247f6418782c20fdc020412981b6184c3b88a0e81f3001c2138d5f1fd90106845812902c23d0c25290c3008203e41f08cac81f3129486180071abe3fb421380f92191010609481611e8612948618197008243240c38dcf1fd9061e0cb81b120be070c0b080db1e862114a8c40df85560b2485c404181be04a40038e7902c23d0c0698187008206d4239896b1cc9010625290c3025205847a18041032e3fb407c80930e7a4a847e68f10830f1294861812902c23d0c020819703623fb407c80930e7a050e950931881f3001c210941116d2431a06fc129094a430c096852102c2422c7a180f90cbe037c09481610285037e02080d3097e001c038872f0e6e48ec3e280df2192528486288ff1845037e06f8833219903e625290c3025204b40b08f430082422c0698157207a148425f84eb013a043c0a180710e5e1cc492a877d1e3a209400980f906fe16bc1cb84a308e61fe4864885122d2061a0a1c4a51f9904a686582fb094a430c3328f4307be04a4085812d05f6432c4858d36825304b425282fb0cca430c8658f4307be027473b81290236002497e948b02864304123808d1306299499542fb894a430c00384c105f61da486486950af2148c7a195190e5e1eec72190c708a252b42c042fb89821b4c86584a52186001c25f92490e0a466c86483d70cca3d0c17d95188983433436990cb094a430c4cf90c4894b001c02e90c50dd61d9c86584a5219a131432644a58ece04b437590cb218a0e1404e810f0aca1da486483cb060e13242608cbb094a1fc48ba87008ed3533c0eb8eaa8ecf05847a1812d0dd6422c0ab903d0a4243141d387672192040425384d5219a1da44c0866120a2433a3b4c639271e1c1422a84d72a151d9e00394a1219a1ca626a83d5060d1bae862812d000e12fc37581611e86543c1d38379218e142c0ab908b207a129c86484730052357c7f683d509a51bae25f90cb0dd63d0c86283d3025a001ca878379218e15f4a388fed0f96385c0d887772116065c82f93a903864334a9a86ffa9424322375c05d000e01da358d24d28e1193618383d30c991a9e178816e8ccb001c34a41a782a63d0a0bdcf110e6a1cdc3bb87c502f61314866908b0f06093c82f841f034d05ee0bd878b09e9193603b8f428afb0f4c26945079d02417a269cd631e211016068878101250f3621387c28727107c22f41a9884e50cc56f4105838a4304082903c834f229486340e99c0a40f206fc57d21890116767883c800f101484580071e8600ec02283cd01d2432441e87310e6a1cdc94587770f8a1e0c82f80df2186069c20f8392834f0f3407490c9019202e46f2809308be407c21b84d281bf001c7a1803b079a20f439b87c50e624a2c07490c9008a02e42138adf1236379428340b7a18e148c21b88591c85001e86280df1fda01ec84580e5217202dc865804501d2432406481a72186001c20f90c706f2553c452852320be066c0e181a91e0a061480f81e781ee164a0d4c43900ce1da43b381910f8a2bcc3b8887b0556079a003c0e9219210e484580df1fda02dc8658045079a093c3f587e924da38249458de5203e06a400383b70c8f132c2c9c153207906a606f8fed2116379480f80c90172024c0d481970767066c29183819366417a0d3d08b01be3fb407490c9084e093c3f5926d0f7e51fc81f903d02a6407a05bd0c507023fb40d380b7218603a48648427076502de0d3908b01ca42e41c08fed01d243248628045019202ec02983ef0b26107c8638379114a0ea482f84b10386407c05b8647219d164e0d383811fda43141d9d08b01d2432421c83cd0192117c3f4928b0765069e02290c50702422c7f68f4301d2432421c84eb079a0324332873d0eea1fac0d390c308be1e0c20f8461a0be0e4eaa890c68353032405c8de501263c5c28341a79e221cc43be872f247600ec21c84271b9e37ac4908de508c20e4c0d381a90c6222e21c0c0df01c20e022bec4bf09b6129c81e452d897e51c2202c57d1fd9))))) (q (q (q (ReplayFast.packedGroup 6 0x11c3f587e72542357c7f68f111e86054c81e908b0996071405b4047a18a011c02a804108b2028c1fd950e8147431402090cb079610e422c800302a640f4212908b0b36132c17781c501b621ec38580b70ee2415415580de80ab0104865803b000e0de486380550fd6422c70b8129049d011606b80450252117a02ac04121960f2c01d926d254251c43238f431e22129a023d0c50082432c1e584390076001c02a803306f2431c70b8fed01a2107c023845f1e861fac051926d0a59015624e90c500aa028c7a1804121960f2c022817b1fd9028e24e90c50082432c1e5843908b2000c323830709ea1ff43ff923b0fd62344a3883bd2172431c09b872128da17aa02ac49d218a010486583cb08b2000c25f84f50ffa48eca3890c70b3215bca9640478082432c1f28f110e6e1f1439a8777019600ec22f843b086e43348638e37008e417a025c1e113650116003803b1abd01060b08f43218a011402590c9020210e402090c30962010486180d70076001c70b950f1fda0de478890c70e6e107c494404b808a431400181611e86162486681570a0a1ca481e40458a36000a020c03b01f2546499388348077065c01d8fed0362422c82f81c30082430c02290c901b6078c3ba92a12a323d0c02581612195012e01d8fed0082430c02290c9211606c482f81c3032e036c0f18775254254647a1926d218a191c49040458082430c01d8fed211606c482f81c3032e01147a180d301f6078a022d0c50082430c1b781612196019c01d8fed211606c482f81c300fa01540cb8003000e39e4051804505160a1c9049191213242c4866804b03de3c2c3e381e70e2d011673c90b901b2078c3ba926d1e16433414690a4808300ec7f6908b0362417c0e18055032e000c020804501ab47ec7a14045a18a39e406981e30eea1ddc95080452132556411d83d32172432c1458efe808b52bc73c888b05020a3485c90b111fe0352020c03b1fda422c0d8905f038601f40cb90c901b6078c3ba877b25421f148628067087248ac0208f430202556423182a9213230e485c4041a192431421c908b032e036c0b090cb0796069a01dc1970076430c0208f43211604f4864810101963c440228735219a1ddc2fd413d827a417c84580411e8600ec86180031cf206a486584b107d63bfc1d385bd0c2106a60428197000e43141e98f110e621cd4945877727524334860844d188a263485884b5217104f604580030abe4d6a020d08b027a432402081612196065c86283cb0872069e2c98187838a283c26580b70ee104f601d90c3000e05841f681530d4d00ee01d8041819a422a01dc03b2196010481e8161032e3d0c8458a0f01f7050c3ba4041836a00ee01d903d0082069c037d05f07be3c4439a8777008f1e0c8454041807640f407d8197039e422c86283c50082108486381531e8627dc7e990cc8083011c01a81a6807704f402087cb00764312020c1970eee283c845403b86de0f141dd83b728e2172422390c726d6433a01acf110196372a001c125000e357c01d8003030e430c0378f4302c200d484c85b7008234fc18d809f1b410106225800708f100d6003803b0006112c23c803b00de3d0c86281612196054c81e84cb008242e433b8673006a070409b84e71ad101060378f4302a640f484581c51fda0334020803b218a0584865807b030e430c1e081a9006a19bc867829d078d06a60e290c50996433447f861304661dc415381e8806b01bc7a1803b0082013c0018e790112302c9b88537006a00cc98d85b9175101be02083c11fda3c44397923b00de00ec001844b000e3d8c23c8187218600ec33990cf10fe4312001c003035206d60ab90ca8353000c0a9818709d60fe40204003a07a431c0d48003219506a602083c102c23d0c86281b509a651c47f687cb1ec618448d881a9242106d601d90c5087e05847a18187218612fc26a90cd211605be86280d31c1e085409b4003a07a000c09ec4cb2189000e81e90c7030e430c02083c102de4314a3887c70f964a2c8d88e8120be000c0cb81b121163fb402380cd15f1000e02083c1218a51c43e591b1030e430c84581c5027a000c0da84211b863fb20dac041078251c43e5878b0f8e1df40c390c306e20e5430184f682df13ac0b74187807601041f583ed030e05ba0d4c1b10a0d061e01d93cb008200ec84590c507da3d0c1f590cb0782431c0d481cf036a065c0d881871fda4334269844d268106d60e780e31fda134c25f84c5299e43320d4d0c7025a010401d908b218a0fb47a183eb21960f0482f81a901c63fb4269819b097e13144af90cd12c2110a0d4c007008200ec002908b218a431c1f68f4307d6432c1e08197030e433422681d7018d061e26286b1275104a620f8fec8077061c86590c900820f0484580db0076054c862903d099610e40e280b70ee21f9c82a887b11a20d6432f80dfa01e42e205bd23b24aa0edc009813c8077432484580db0076433405b90c3030e01041e08f43024a12947f68f11008a05bc39b81d70f8a0d7c86384370725011606d8f110e621cd494587770f5e1e0c230403ba19201041e0803b032e011481e81531e86035c84593a90eea4a8478895591fda426461c8f62808b00ec0cb90c900820f048628129211500ee84590c9030e010401d90cb207a131c1e090c50c261ff427b87e70c12) (ReplayFast.packedGroup 6 0x12fc26d90c5207a10e41e18c2301bf46cc15b4047816e010c00180471e86370c074858501be06e2074c0471e86370c05b800311aa06e42ad857b01af07648604047809a432404990c32a321cd43bb80b72116036c0448007008e031a05bd08b009a432406d80932186000c80f90cd038e02b40f181970332370c82f8f4307b6546439780e9218902b6862809321861dd495095191e8649b4866804b1241028e051804281533bf426a875f0f9e308a049c003203e048c7f6804d001a068c845404d81fa010e06b8fed0086013400380a10152433486590c50006407c049905f01e2035c7f6819700de048c86140a98006407c05490c308a2024c82f80d71fda432c0568021009a38747a1852307be3c7c84540ad8152430c06b8fed000e02840cb908b0006407c865809320be03c40e189f3016e4322054c0d702463fb2049c093219a14f40e980a9032e48c2054c0eb2192432c04990cd08a214f496b90c30006407c054903d01de21843a7923b05f502a6049820d2199024e07590c921960ffc07d908b038e02b406d81e30ee21dec3e28093106602a420840fb81ae03ec7f640eb81ae3fb407580fb832e370c02140eb81be433422590cb21161044056c003203e0db41bc90c3218a127c1e284c50159037e29e81d3114a00cc8fa40d7a116035c8668003203e068c00690cb016f02dc0eb80de81af010c001901f219603340e381a3001a078c06b8775218649b4068cf0b218902a691d90c708a6431486784c50c863f02021c00302e100d66b180708027003406a800d1e2220ac397873524761ddc00990b904c200d486793cb218e43141b980ea806b001c33982c706b202a4845401384c2099412c90b0801b000c80f800d01de40f4078905f01163e3c702400da192000c80f8043001a432c04980131e861d447884013a192004c00690cb006a024c001901f0086431406881170e9e1d5c0c887c901f6433426284f481f70de4001901f114a04a2068d0c500260034865803506f2034426293ed2199034686480fb006a004c1bc8053093a0ea4001808b01a2198433390cf217217ac390900f0aee098c9708ad281a343248628439001a432c04980d10006407c021948c81270f2c8624035801a432c00990c90006407c0218007218e107c01a8f4301260f0417840938006407c02190c9218e107c06880930e821f1448f403587ca00d2006c13d1e8643240688003203e010c04590c50ea2003209ec01321920344001901f00a60fbc845815b207a04f4863837900863be49e7413d81a2010c20f92170125004e8648003203e010c8618dcf15be3d0c39e875300260f5c09e4013a192430c56f873d0ea6373c7a18003203e010c009813da1960454001901f01de11a2009cadf0e7a1d4c068849f10c2004c1e640fba1920344001901f008604f486580fb21860f5c24f8adf079a1cf4009876281f704f4865865f2192000c80f8043218a0f2c21c8405083e431c1bc908b0872000c80f80430796101420f90c701a221ec3f6877703c61e0c0e380fa827b431432f90c90006407c0218439027a430c21383c3080904f609e800707de0bc209ec65f219203447a181011e221cdc3e290c50872118a094d54f20be148c782908a8247001c70b808906f2048c90c40fd8146422a07dd05f114a433207cd03d019640f4001816b218a28c447d40cb8006407c07781a30086218c15b40a38196028a074c61301d1032e00381e116d1028e8628003203e417c07881990386028c7a1803d01a603e43ba877325424914038818501963f3207cd0c501463d0c0698003203e417c0e1885e8147417c2258003000e0fc45188475219a16340518fed009a06e405040df800e2da206bc37900a60fb436c40cb8a46103a05bc00309d605aa051c003203e010c03d844500ce03c40e581a1211603343c1873f24561dcc1309245030a060c291824513fa0974858406f9e16500c4304055a07a03bc77e404b898a135423490ca808f000c80f81d703a640f4845905f0332283a022d519264e246a020c09f159d00ee35089848007431402090cb0006430c1e2803b000e357c7f68045218e1084023903d02a63d0c1678f110afa1cbc26287bb219a3c5c84581d70765011e02290c7087e001c01d8d5f1fda000c86184210082432c1e284cb1846393c3e5852323623a040254045800e00ec6af8fed0082432c023903d0996011447f908b00aa55cc82f40559e6a1e0a023c0412196000c86183c50076054c7a18f110e5e48ec78590cd25e201ba022c03b0082432c00190c3078a132c61187cb23621e54740905f01fa38dc86681cd0ada148c0c940038082000c0238557218a015402290c7081e05fc2cc4055a18a010486583cb07a6035486440458076001c0238e171fda000c2ab8041219610fc0228f4302a640f484580cd030e066c025c04b20bd011621f803b000e011c70b8fed0082432c0018f110afa1cdc26287c5219a01142c390c8808f0104865803b218a011c86480e31fda015486380a3016e3d0c788857d0e6a13142658777219a40f40eb908b0f06095205bc0a3218a0154863843f0076011c86480e31fda0104865800307da054c81e908b099603340c38307033637cc27385750701028e86280472192010486583d301a9015602393cb2191011e8628041219600ec00384390796)) (q (ReplayFast.packedGroup 6 0x5c023840b083e08dc7fa404980a200f6195803c808f43bc2e79158808b17343f94043806600ac01880511042004c1f7839f07da125418483fd09b20f040a3807523c642bca9386a10d6e15940a385bd092a00ac1848207097e4f5c02182e1021a084c0e9921912fa0c0c1a88f5b008a3fbc86990d10a460ed486a4045813e01a49e48015044220742198bb88027004c021c051007b00cc0158031119900d635282e4802f17cc69a40138a120c241fe84d902be051ca93934b0d424cac76a865506560b0c04f80150cea317c2054011813e317a006c0f10342089a003c7c10eaa0462001d08b0006407c0038011038e004c864800d01b63fb400b90c31c2e065c0f1877524d2431402a80132192431401a81010796021a01ac043218e0dcc950926d0026432406d8003203e030402594bd1e85005e00b8013001a3fb48648043218e011433e4017a18a0f04009800d1fda004486481c70086431c0038373006a430c00b90cb098a03043e58777009a54d201ac043218e0dcc00880132192036c2208419008a117c7a187eb009649b406040178782004c0068fed0022432406d81c7000e0fbc1fb8775009a078a009c011038e010c8638003203e00f48618049002e00d400983c107e23d0c86280d300e24a8425e4013802e00f48618043218e004422081c70102004c7f6804700b23d0c030814324e1011e069867c802700d400b803d2186010c86380110882071c0408003203e033421080470025016601a91111fda056c07c4035a19600d43fe8003203e004401e90c3093e016427a83c52189016626290c4806b00f486180112476034200bc017006a3d0c862804b8096004201ac03d21860f8401e90c300224314001901f009202ac038872f0086431c2208e0f0c26172481e80632172381c09b40178156000c80f803d2186012402190c7002e3d0c8628fcd0069005e02190c7007a430c1b880110006407c00b83c107e2431450090ca802f016481e803d218600442b280430006407c00b80f120be3bcc70290c529560c1c1e28086802f016481e806321721c5484c80af015600f48618011038e010c8638003203e001c03390b1054207bc86090cf002e300c3bb808501064a140f1406780b240f403190b9007a430c0088003203e4314033806f010f056c86540678006407c0cb81a324f63fb2031c00705320a7486090b1219e021c6014059807a430c001901f00220adc02c8f4301963fb48888003203e03bc02190c708820f0405490c480b346c439a80ab007a4c64861403d807a47ec7a183d5218900f602c8011038e000c80f80d5007a20f4951903280b3000c80f81970346038c7f640118086431c008843f2189004600890c0809b065c70b4013aafe4c32008c04d000605c4001901f009a432c00890c3093e433402190c7000e004c867826d13323fb4042842106c203c482f40138006407c00890c3009243340ec800700b2113494990b10086431c1508013131a0214041905f036e221c7f68875084220fa009d0b921620a8402190c70c2a430c33190c510fe172c3de401180b2035402690cb07d2034c001901f007a43340ec800700b21134949883d0e624a2c0088fed03460244009826880231cc4910872f0f0a000c80f803d03b2001c22692932162010c8638083295e038c4cc8261032e433c3d180110229016602690cb2192001c866800d1fda020c4cc90cf07c6431402190c706e61984754926d0fd621ea026d0cd009a0164033800d00c60402033d0cd009a001c50f4063a2223fb202cd0cd009a001c50f8003203e43340518f43007a034c03892a100c643140068fed00b2019c81e81c501ae02b2033d0cd00c600347f68059010601340498307218a010c863843f06e6000c80f80a31e8600f406980710e5e48ec1dc86c52542019c2758081000e39dc73c81d7015a070c082905f2182040c7538999061e433c1be85d1006e07b438980f301ea213c24340ad8106010c863843f00ce02040038301018e42e422a90cf132a482485840a380c6013400382f0801b000c80f81a30019018e0038063089a0134056847480c7010c86390c5087e0dcc0268093218602b403187e90e62028c1dc80670102432448680db0f263d0c25d865f0b92191421690ce815b430c02190c7218a10fc001901f0b12432406d8419008a117c7a187e90fda4a2c3bb8de51fda370c0cb815b141e40f2051c093009a010c86390c5087e1f1c93687eb00c6162486480db0832117a031c043218e001c37f8e0900c5024e8628043218e000c051901e809b431402190c70006407c1e080930a360134051c4bf09b651c406f903c81270f0402190c7218a0dcc21f8003203e001c1f583ef21923d0c06d803d00e20014397923b077211cc09b404d8086431c862843f218601341f8816f1e85018e1628e42809b430c02190c72192106406d83c1218a013482f81d300c6245c3f587e924da382411a8e43026e148ca064063800a001c33085b3219d01360028043218e432420c80db0006407c003804d04ae128a026c19901e20124a42404380863fb48458003203e068c051800c808f018c030903d02b63d0a021d08b0126430c02690c901b6010c21a845108a6431486680ad219e0f0c0e381e3032e370c7a18e0f01ee24c2021c04d2192422c04990c30086000c80f80b7008e) (q (ReplayFast.packedGroup 6 0x30e2f9898281830064a8d8cee817f0d4406140bda8f62f5a057c685262102a60be83330fc1028e3149232812718e4294409187364af2044d495068e43743d940838112020c5f681bd185e0cb41938b8b0093178c02440838126024461680a3186a17b40418c2e81471b4c0444091811202f458880a3055a0d6421480a9015e024205ec63d016f084c27e80b1a9d621341d640af8a260094056c6b5231902a6048809d1e622052049c093003230d2051c6371811024e048832301264efc61683230d96249c61985e7185d024e04883230d96249c61982b506b2248c0ee84d9041e17cc61740918146024c0548091185e509404240ab8e121a0451040a99866182c5fe40a7865e5242051cc350c1a2ff2049cc2d0c0a2ff2048c5f917f9022604f8c34810f0cbc07640858c7214aa041c6c701063cbc61940839716100428f8bfd010617f461640838802145c012850b1832147c5fe809d065e135c37a92bd070a46ec3f8917527f230c2038c01b08ed01be2d0852680a70ad4ab84051aa2a481414840479f0a08e486b401b8c72212400d402f99f232dc25094a88037006c288851d0a0a01c431c802f0d3a17042df8053008e027ca278457070a081c2758029028a01a49e480a700dd011e0388008805f0144912801b0a2201c431c80470b7e46dc0288053075200bc2e093df1d4605dc09c40518c72011c00d851100e23a8c2e08eb70a0a014404181770d5e0b7c0b386390b7e46dc385814505a609346eb8150810718e402385bf00361444038805307523a8c2e08eb70a0a147402881450052029c12886af233e124a023c07100361a8c00485110c7216943858145049a1bec9488b34803718e400d804680a7521c2e0401b8042006c00f82170d4a414c2e0404792ee027c31c80530b7e0e1438580470b2a1574038855f0b3211640a28083198a2acc65b8b3d0d6a44ca041c0710c721c2c02385950aba01442cc891d0abe527c02985bf001246dc0508947010602141708351032601ca042c35100c1020e31c870b008e16542ae807100a616fc37983a9005e46dc75b89cf00eb17e400a407391de016457d8ae3228e2b02029c07100a21c2c02385950aba18e4a4f869d0b521b6c2d285bb061a4ce44b6859d0b32251c114809f002a337467c8cb70806437c31f8e0710ee282c262895680a301c402386390e1601442e08d3f0d461aac34e805313d63772028c0710c721c2c38a80510d0611c403b4071808e4e72037d1671039011e02380050c721c2c039806f0c721c2c062807500e2531ca854071882607640bb806f0fb201c203ac06f0c721c2c33d94c711b101be023945300de160c00286390e1619ec34184551332161c20e406f80de011c002945313321c2c9684073a8a638e44be40478c721c2c2098005008e15cca85863900e61a8c8c8407388e200140398a6d08d600a405284130c72170461f82512321011e2ba89a30d9a4ec42d2939f0aea18e4385897d0d060384072804709ca01d481294fd095901d602f85a507523adc9ef91c5016101ce2b985750c721c2c3c3807308e21a0a039c5730aea031a038c5870e164c7c916406f801218e40b14067849609c2031c69d1e010186891911d07a63dba02cc3e907a10156004855d0a1a47e471440498442000a023d39f0d3639b41284043811a2042015c6cb27ed00960238025284a35340218b53004a011c19188270bfe351a012cbbb0092193c0158025008d01362f180028093011c0de802b809a3534023897f1a9201546a3804316a60124015405580862d4c109804d1a9a011c914869d1e5d01360218b5300aa351c31e8213269a013202ac09d18da0ad431686b32ae2304a026c5f31a9101260238bbb215a193c19780028087010c6368047064e2eec0de864f004b08b40124047813e353a021c2ad00862eec609872d0496352a022c09d2319010e6098043008a3534158835904c2027419182c31d3217a2022d425008700646a7403f8c821b04988402b98da02746098341005635340c59175241500ae01585f71a9d00ae5418c6d177618ec359809d00561124609402b8c663402012c32d0005005e315824b059a0cda009c01700260c54a8b4017802e136400840178026005c32a8024802f005c00982c327a2196c01f8542804b0094120823d1e7900967b6823f214d005e00994eb25da530431e83a30b4a08a400b802509fa0842012c27d0445005e31e81f6802700140098017004a0e8c1cd815f12a10096009801702be253200bc4d9013e00941fe80150006005c32a8044804b004c0398509004a0fb4015822509e500ae0098073004a07fc14f822a804b170c9f285a9004a08aa00bc0131a7e48a41d183ef0d564d2c002893b14c9004e18483fd00561f3400b801300a2176a015c017002601442ed80170a1218e40b1802b0cf247ec99586a92696478c393402b8a1202fc05e8089010a1bbc37b819509ce4d5439340178612136401580170736004c4bc401789b2005c184802b8426242c4838351013e204200bc5090026014453285bf0dea1be400b897929ca0c2c8118c0a802f14241f9401389b20c241fe80130086012402583ef07da051c03a90af2a4e1a84015865521be195404f830904260b0c90c80168057051c019802b0062114496b88a5008d012e04f8014808f1a947d8401798be) (ReplayFast.packedGroup 6 0x37c531801b24ca2912082c021126626fc02a802112de035c072929b068204144fd802f13be1ad42a8875b1eca18cc08b8a62820b0154010896f01ca1eac4018105142a1e9c3fa929b068201e403e807f0d824bbc2b292c9022a277c35a855127d61d6c4cd8633198e291208ac02101ae03943d58803020a536450a410581ae008402a807d010238644ef802f0a6a27ea072c05512de01f403f87e081af28cc010c0550042039408281b101ae5004197835100fe43e2082c0d700f601fc7fd812306a1035e06b921e81cb035c90f80e500fe01f483b8a250c8241c4515942506a1039606b863f00fa020403f89530106235c51287e10c5648dc30e40d781ae039403d808105fa4bec80640e5820a035c781807b00fe37d408a811d06a203943658414823b035c08e4105822a04a41a9810501ae01f403d8fd8825304549a9412380f601fc1948ff8823b01ec03f8ffa822b1b942ad9595022a254c04e807d00fe26ac0418025145618bc1a087e10d6a2a3208ac48b283d035e08a863b2a5e035c2f287051bbe046603e808100fe254c4ff8083004a1a4c3f040d781ae1c1408ac07d010201fc4a98a25145639a441787ad0fc2020a086c92b0fc2258a084c7e11231035e0d881b301ae2a6ca44402180fa020403f87070abe008406b8ed302122a6c142810d20ea06c4a44410d81ae1c1c2af9595022a104c60585910a32043208ac0d71da60a142af959500fa01fc718853d20e601fc03e810d28aa096c32a85cb20ed0436ac0831c8213035c2af85ef021a3c0c72381091c8e3e24383807b00fe104c5a58c0b1ffa400c2c883c30a3226244ba410d821a020403d80d71da60a0c7f3827f200a08bc9848ff2821b035c769828304fe01f403d810d1faa3f3c984822f1fa1043608281098a7a38c2082d3531881035e2f294c504be17943cc808100fe386c748877f1cc63a52010c707010201ec03f80210bca4b1c6fa8e9124b2398c961402180aa008428e8ed30c46220c06b8105021253fc1864109824a3842082c105074d0086092855f037e14642af953900f2211cab48021065e1d0a082c7070b7a0cbcacb86dc81af01ec03f8939119225ec4ba8347055a1b8c49e4055820a015406b8a3681c721742f24055820a020403f8a5d01c60424522801b14c601544ef810d105a39a202ac10502122914071805482132974747882f0f5a0452071c6f90de2188c52e810911760414040807b00fe038c522832500362394531834b1cd20abca2b40e38c46297408488bb1d1e20bc3cb811911ca18ec071411980f601fc1a58e44822f006c52241159266042445d807d00fe0d1419d410d820a1c3c03e8081100638641f38a148213043408481050abe1c3c040807b0662277c4df8a5d022a154431487dd085e10c422c838f258629140ec8325114647dc2f2410d820a020403d807f11ca2974315833113be04543c78837022e298c157864124be09cc086921d0cd21adc1038a4504b611642c74117820a281c004411580fa020403f88050fb638647348e8f142a298c4ae8a44821304147dc8e8d054a0c7c487810911ca2974361808100fe0434522801b24be298a086c62b00f601fc1048e8f1d4a09ca084c33113be020403d807f0fb2298c4df8a5d2a12154473485f3105a096c3f294c708620e3c5224105815628ca071c5ff14c501ce18c815723d101861a0808280b304cc28a83dc808f0b4c514831f284247b2017c4f900e616640398edb09f2003401b86bd013e006c81284890972011c0aa882300b20054030802e80e7003476d84f9043600dc35e8b4b124a006c31e91d70aca464404f86512a1201642768073020a038c76141058eba4a2443586c30e0604145f240e39d7e0f2c75c4073980e32dc66e8983156633e40be887080b323ac1aa400d825a0032023c15301ce276c23b400d89fe01cc27380371d6a54fc8eb8ea11db6038c81280730212063c0069363013e23bc575400d806e3ad42448edb00e600340ac886910460d44085822b00b2011a006ceb51d424b5c0718073021200dc75a953f23ae3a840c78edb097e0d5c83d9125223e409c8038441001904260a484e680e73a8475a9025006e46d403981d718a901ce01b90251d4246d424484b71d6a05fc37c88692a7e038c8eb8edb031e15fc9b1809f0216538c61f807281c704b48eb8dc3006e3b6c27f874b01c63e9408541058c82477c5f34037891254c43a280370732122472986f909660a544e54037820a00141cc84891ca604240fd8037028e2682084d1d709f604240a3811d2a0214e48574109800a0e642448e530e91041627d8edb0de643943728b4b02ee23ac1ab41038e1a377a080cd750b8a363a07ec4a1180e09ac66e40fb9d32463207cc983055e502a07bc341108503d6359846c80db376c03640f384160a5a033c62b00cd038689480e081e3143409d40ef873e0b6a052c5511151015e02b80a481bf0d1c06f40eda2521862075c5ad107503a62a594f681cb074408440e18abe05a206fc6311cbd036e10b85da81af146400440d58e0a377c197850281a71b940e494ec81a30cbc12440cb865e202a060cbff018233bc00c810a818303044bf80cb175633a48de872b10e647f43248cea8197546c66f40c18196030466f40cb99be042c4c180c50d8e17cc67440c58e0e3c0201fc2b5007d)))) (q (q (ReplayFast.packedGroup 6 0x17c637942500fe2e5202fc97f013e31d202ec71507b2171a000c0012455016e0008e92807f000438d40359a662d3c1258c10804700d401f85a52656008c814403f8d9e4ba201ac39b000a0e8c4e286cf0b4a03ac6ec8e6d034a16f417380ff05c900ae1a0803e801f0b4c19082e3006a00ac1039129001e002476d801918ba331435a88f9001e44a400c8ab31db633140048c5d0692081c10980c119f2077c65b403580e250941908009001e01740398309034a07d402f912905a60b9409f805b0236055c18b808d006a021c4e78891003203f4559407180ba01c4039c32105a61fda038c3210612069402f81f500ba0b4c00482e5027e046c0ab8317011a1a940ce82a300121e8432c405f80ba0c84039405d80ba0c8416982e50d9e1b2c3688321001205840968f630a42017c161821303f9017e36786cb00bd017600786d10d9e1b2c190830906220174290948300bf006c26f405d825a059a007c32100ba003c02f814f059637649608157025a016c0048071011a2a744ce835308f65094a4785211cfa07d44f440718626384c8ff405da582003c02f814f0596546c0d28dd900b63bfc02e801b0c7619ac71085df09bd0176a8d8dd900b6046c007805f029e055c03a82cb00ba0dfc227807080eb017c0d28009016a02e402e88d3139d017e00780e723d205840c0400f922a01d4190800f05a6017c56881a5258204b45e786cb0d9e137a03ac00f06420b4c1ba832105a6069408b820100ea0df208bc2d30d9e0df4100407180e211d2007c00f0d9e01d6365805d803201d2007cde906420b4c0048a9d001e059c0d2812d00ba3772073c0e7001d00d635585ab0069043645882c2821302e496a846529a5037e9b18de281af1acc35a8bbc810f07d402d8498807b021c09689b4803b007401e40cf92ce322a065d4551b0102a615782b51641020636391e480ff088403ec32f009901ee19681bd009901e604b801b2a11015609680f0807717747988305210e239c45e8a171382033c4c740218d6a2e72007cc3f0935002e3158a3c800f18943ae4001813e003c02a802111d20004461807d000e1dac94d91af1225001e00580550002003c461834b00fa01ec4a98007021e04b40d785531289001e00380d68043015400780d72a36254a007c001001e035c1978e5d11ad003e0108207055a003c06b807f00f200ec39680828077035c0108207007501e647e803b8e0e1474065402180160ab41a4807b00fe1b5c137400f80160d2403d807f001e0ac406f83770f6e0d6a007c0d7001e546c515400b80aa0084444800110fa01ec03f82ad00161b9c044400fa84a035a005c02100aa2224000887d0016224c35a82ad068e463431588ac8017002c28b80d68017035c010800b11661c1402a8889000221f415683470e3a479c12d88811b922212005c02100aa2224000887d055a01ec03f86310111001e197803b23b100060008007001e002c01289ff0a9e01544a980d700fa020403f851701061f84054942d0f4e11fc347869713ce1e7c97786c91db61594271923511f9002e02a849d0231000606b8707001e001c03e808100fe002c4168803023a000403c854f1c3214d40848349040a476c31489b08213035c3838055128a045c4a54079800e0154040807f129e280c1a491db0aaa2692000c007001e035c383800b105a200c08e87e5105e1dbc4008055003601e44a78a110002269203cc01b000e003c06b8707001620b4401811d105e1eb43ed805500f201f4040854f1c3214d42998689021a157428780ef05b20cd418381090be2096a086c94513b20d24312875a8017035c383800700fa020403f800b023a39a4310810d04b6006c19a8a110a1e38644ec411d80fa0204506854f1c3214d429889d3033e27c2086c07d010201fc74786211406096c70c86c723822732005c0d7010201fc401800b021a39a431084ef12fe096a086c00700aa258c5068a3b0692153c35987610c6626da005c80f0f5a015403e807f021a020403f86210015003e01088a1001e035c38380070042227403e80811c3214d44498899022f157416c400f901e1eb400741158d66133a072c3411791038e38383be800f001c0718a570ba62892071c00700aa038c072810980fa01fc49787e112d1039603e807f01ca1f842e9895281cb174c04140e3800e020403f87a910023a3c310825b298e28fc2e98a1a8017531c12d4007810201fc0038e69105e20b4400876f0f5a1f94005800f0002038a007c02100aa01f403f88850fc22222005c00b00aa24fa005c08100fe39a441787ad00fa0422003c05501ae008403e807f115a24ac4b18a250fc21ea43d687e310e6482c12d9455132226dc040807b0aaa51da000c625001e002c000807d010201ec03f83490aaa215449e8e7323b606bc22d8007072d038e02a80211112155431480d701c6020403d807f1cd2190441689530fca1c1c2ab84dd1ce610c498f894b08b2116c4c489590d8216442d086fc81af035c531805512de008445d8349126603943d281058f662f2206bca3300aa25bc06b8a150036291403f85d311ca082431a827081af1c2c06b880f0f5a039449940d7804222ec2a7807d01023864298853313be1594242817913f5008606b878f25360154010896f00fa01fc3f0893281af008408288e501ae01544b7807b00fe) (q (ReplayFast.packedGroup 6 0x26c01e80c1019e026c056807b28aa004c06586b301422c84a0b80810152216c63040a1813a02fc5b1407b8182004c03d80e301aa2d9464286bb1a820ab435a80a12319035606a80e3019e039c2a985ed1a85039e06080bf0bda2d9a071c03d0135033e04d801315b62a540678a7d284a17fc57040cf818229bc156801315b618d4359809b015a01ec9f885ed231a159456e94550bae05b404e40c1813602b400980c1019e2f34065807f1b15033e06594251b1a17cc6c540c18182033c06bc5ff0bda364a06ac5ed190d033e04d80ad01aa033c19788f481ab0cb44d740cf813602b4067803d0ac5033e31d94251cca24946058b4b2601030604d80ad037a1b1ca2a80c1284a394431d85631cca249497c92948183026c05694550d723444056809b0d66515431980c115b232246c340c1837a17fc645409b8026027c03d8d8f0d66030464680d5229a345c31987590fde033c1988d450c36026c6cc40cf813e345c0098d8f0d662b8c5b68209019e225206ac09f0182323445f809f018232340098d8f015a0354433861a81ab027c0098d8f16da08243598ae310b6345a067cc2b04963662060c09f0026363c3598ae301822db410488f71a2d030604f80131b1e02b430d8d990c4e18ec359807b1b1233641d882a505124632056c045013e02b400986051b1d02c63028044815b0114302832f002639746c040a98152033a009c0130c7a084c0584013813e01ec06080d7015a285c5b68ae31b3600ec31882af0512351435a874d0be61fd400a85451a2e216c103801327ca0e141cd854713ba5022056c0d70a26030407193fb015a258406a40ad81ae02b42f984ab190d02b605480d70a26038c03d80e7168618c405640e78152035c03d862f015b144c05685f3004a51546a140e3956a33fc2aa8ac481af030406b80c30e21035e004800f008a030430580d585862dac64589671b2e123c068c3511d39030e30580448183027c02e80b38036362203dc8e301820d145f580b318560c9c03d81bd0cda2e22059c0c1068a02cc3018c248183238c0598a9515b603043018ae281830c9c03d81bd14fa088456e40b391c6030404f821301860d1454a80b315c5030e5f580b3185503060608a6f068a2c3a060c34306962a1a050c2ff0c0e18d45a1408d82022bc2043c5d30e1618ec74b81f90c95021601d800e80ab32540428971010e01545954087807632746338a9f05aa0ec4652408592e2048402c4045810a021c05080450e0e147419786df0d361b1c04680e319ad02360508085008a1c1c197851d0dbe1b1c01e8cbf011a2ab42a98a39060e3f1c60040b5841223da046c045010e021419f8ed2808b003c0048c53011a2aa41a48045016a03044c182b5272a338a060c97f0109023605a8085011a030406180d100a6020a068c0e70139030604286b30d6a03040688024808b03544c180c3016a03ac07982b5010a531c01e80d7008903ce1a08b8681d703544c18aff05620d1c0618359010a0b0c01e832f013a03ea06ac08512fe02d2061c723016a531c04286c7018218b47978982817f1acc31a848e816b3384050c0850bda030402e80c2811b25fc4c14087810e18f406080850de21be4aca85ff1305021e0508087016a03040048937010a02fc58d8c4b18b22fa4a128209011a092c5c988f311e2558a05fc087016a03043598009126e03ac5968b3901aa2cbc2a881df047a02fa06ac085284a2bfc36186f90de21bd431180d50a1e047c17c40eb8de2021405a80c10d66082415680eb196623dc05f8aaf0aa2035466040eb816a030410486f1010a1acc004893701c22fdc47b81df150a03545fc40e18412019a043c0a10de202d400480c10d6624dc31180e10eb202fc3f780e7010e03ac1568b2d167208f47cf40eb9636312c62c82091f3d039e01e808481c3021424680d5013902fe05a80c10d66002449b8623231a1bb458d8c59081a2fa2050c009014102d600486f90de202149e280a1858603e40078009017e0212046c00918b2168437c86f5010a0e1433882d90a1e0c1c38e88dd18ae22d46284087965e0ab402f4085813e002462e80850682301a042c0851306002462e800f17620ad49ca8cf8810b003c085801b19cd01c612185a280c753ac10983ad0b82169c352405d815650940388063168218e4042922d06aa0174116832f0c0101d6462801900730d9401c40718e0a18e433d9201010a006c1978b3f2999018e382806304e9007e0a0825f003e02840794019803235c4038809f002a0cbc4584019803218cc68640198bfe35dc00c85ff1aee027c00a808d10d635a403a92df010d023604f8015178e477c2b28d69011a38c456a408d8bfe35dc038863b178e35a44248d610d6609e460d408780e201d463d8ef702562b542d88d3880330064a12801480e301c46b880870bfe35da043c08716ba01c46b886350d6601d463d8347284a2f1c1569315231a159430283071a1a15446b488571a71021e6bc807180ea31ec5ae83471ad2006c6bb82b10c6201c4161851d00ea31ec197803d01c23a6469c8ad50aa6463203ac0ab002a01d43018d7080eb35a400d8d7700e3182400a405f80e2313402f860b18e501ce383832f09ad01c6039807118e901ce02f860918e501c628f8071080231ba038c05f0be631ca02fc07118ea017c2fb8c6e80e3) (ReplayFast.packedGroup 6 0x28c6ad86b5014209e45f240a3813e00546d4809b005a2bec0048c47009a004c52f803701de35f407a802a8143027c00a8da90136311c0268013005a2bec0be83450012297c35a853b08da15946be850114522504a92820b13d24ae204dc09f2a12027c0ed8096809b005440b809f0dca0054046870f0aae4c7c3ea402d813e44a4195940717ca227c0164015813e002404d809f002a0284198832b0012297c51489412a4a0134367814b0432055c0a981a5121236a438788ae802b027c050802b0bda0052050c09f003a0cac0048a5f0142005401685f317ca36fc06d8a288143027c19580090046026e0448da8811b027c6d4408b8916004a019c03301b62ea2044c70f065617542cb8746810f0c7c011407f922a0ba4a70407d82e6567c009406b8986040a024c207145100be29f8012805700ac64e8a47005e0cac0a58da100121424195870f0baa23ac95b402f805632740248bdd2a4a043c18f802f069e35d40098c3d148e0cc48948d5315e2272435d817d210205d42bc9453101217540358d5f0fea0d344c58d291fae151c213907e809300bc1a78d75002600ac64e8c3d0662354c2a581eb15e20b5c09286f7037205cca16402f805632741958da1005632740048a470e1e155c28d85b4805b0bb40248014805736840168af1005e004c1ac8c3d068200ac6db8bc90f7201fc8df807d1aa6152c15f86ec80ff30f41ac8da1005a2bc40158db7056a00bc6ba834f1be100b66d0819706b200bc03f802d187901fe5be802f0026153c61e810112ca25243d982f31f02548a02dc7ad0da900be61e802f1aea36840438af10112016c5be87b3055a37c42b2807f0916354c7c085b080ff016c3d987a50f72021c5788349108205cc774868b0e763e04376402f987a022c5be8da129b605cc02d87b3005e1e940a691af00fd022e61e8da10113174c04440879b42021c61e8c9d00560226017805a810f231c6d0407b8e1a01ea018c0311c0501fe0078bdc80fb46fc17940278266009c446917b07ba0b742488ae480b74bcc15a89651b6e174c5be402f9b6e36d43d891750f66486c3ef8eed0d820ffc6f98d74805732741a0870b1b6a00ac009807b16fa3e0469482ad292a019c58587b9040e2f7401082d31cce354a015c55f0e1632741a08523005e05cc02d863b1dee34a403c86e900561ecc1ad82a503f2021c0dc815f1d5900ae2a68db5193a0d0490d875d0d0a1a1c01580a280b72df42118f81055a022404581ba805f148c6da8c9d068200bc0158d2900f21ba42a68204805f157c1a086910d861b0419c8bdd1aea1e943d9800f28b201f2016c013148e2bc42a78101005a1b0c35f82e917b900b60098af10a9e04040178d53090605f40168565285500b60098af10a9e040464e802f1aa6016c0be82f300fe36dc0168c8880ff4e7400781ad074e0d4484189c92059016e0be854f1f8e0d04087811125822f7436182cd260e07ac34f87a70f4a15a43cf87b303ca0bdc02d835a80fb2f246db402b80561534694402b9b42148c2118c9d005601fc04d85230846090c64e83410c7601f46ba834f011a4d946f88ef7054a0a4c888841a81374ddc6da407d8e16108c31d83e7002600bc6a9854b05e6090c6da8c9d0682003c5ee835100fa0a9414991111c4e3bdc578807904f101f6988860f231900ae6da83411b6e0afc0158641056a2f246ba93110f661a1403e800680ff291c03f86c30d821afc5ee82e91ae901fe385801300fe0d3c380886b100e1fea03fcdb5193a0d0401785011aa60bcc241854b1a5201e43eb82f90abe2bc203ed5230a962bc48df8d5280f718ec1b1407380f601cc63f807f00e631fc03d807d12fe006203ec2210b920bb403e807a80ff50945cb407380e617fc63c407380f6017463f85f3003201cc63b407b813e320203ac35100e90136169894114520c7c7109392802f2774357401380fe005c03d801300ba322c02680c280ff01ec009807f0136322a03fc07b0026321403d8013002e179c64386c7018a320a03dc009009b005c02694550026146451b8c870e0e479c03f8b98809b004c64193fb002d004e00b804d095601140508013009a005c305897f1b19013603d80a1002e0cbc02680130cae2f32009c017065e004c1ac807b06a2029c02e810d042602a488340a1813617fc30280d7008a005c36387d11b0d026e009801701361a84524409b9e5e005e04f801680db0e2c1d88044802f004c03680172776513c040c1330a220f7200bc06d16da30ac1a180171b1e082468b86330d661d643f783771b32092c8ed88f3084209da036c0170026026c0508d4500da225c4348080814330ac04d8d17002e363c31986b3002615440508d9b00a61de464640a180f62f4404d8c2b0026345c00b8d8f0c661acc31d87790892323204dc0132252005c6c78d17013635141c7944f040e30ac31986b300262f4436182cd1b12028440d87ef22ea24d464680091b3216843ef871f1b3610249d140a1802e363c4798d988137082c009806d0103004c50b8d89020e049a00bc01309fa005c5b68c2b1b32092c0598d9b0c820d0c2fa8d17055e0204a2783671d9a43b441c93e281032db46158d99049617d4009803b025e002410382711919005e0598d9b1b3219045b68c2b06861ad43438d45002e02145e8407ba252004e056809b27f6))) (q (ReplayFast.packedGroup 6 0x19c01582f3015a02d408f80e7071e082401b40b580ce0bcc0148069007603c43ae87b3016a04444b280a0816b03c401480690076019c179875d0f6600ac05680b50252036c7ab80c481b703c41c78036816b1bb43cb875d0f6625940809264815b04dc079805f016a0102033c01b004a00a40788067003604ea033c01b00d21ad4075803b0eba1ecc4b28082805303c4030816300ce02b431c801b008600a404e884b09e2036c2ec8173004a1ad47ef8082815b00ac07082f301e2019c3618163022a1d74376879d0f661eb40569495231a031411b8a18815b04f407387190019019e05686b505e6052407980b300be03d431c82d309e200341038066815b058c091802b01c2045405640e181e602cc070805e8247058c00d809d0159045604e8551003604a408f80cb00560386070800c815b02b489480be815b03c43ae87b3015a259408a40f181e20552090c01b01d503c631180b7012d018e021806280df084c9bc8915015100f62b38018806f01bc0064005806e00f40028017816200aa002c121000a04b43a585bb073a0e9446086f3006e00f424480f100961b3400b4121825a230437c84ff0b820624551403782ba04b424484fb006e4a0c76d8727024100de01e84fb23ba00dc091833100d1048e0918207000a14bc2488130824713ec8ee803d0056012c2cf803702b2122409183852a61048e01d8526824313ec75886f31d6a0e8476d848904a64a0a08ad12901f1043e09b811d0d6a014a063c11b004a1ad4241810e80c301842af85610a9204ec08d8083004a1ad408a848f01d613f4063802a822b18cc31b802b09fa03aa030c55f00c103de27e802a80c3018409d40c7818e120c319855f032e1acc2a481150f72043c000c56b0ad2053409d80f725e60a9c1598000821f4624006410d8bda012a085c15f231902b689480ac820f047415a811e820702a48de80c08203031404780ca817b002408795250a361754195835703aa05aa017c0bd005d03fe04580bd096d03f61e0845c81f70f040a3404587aa0112078c5f90089038e2fe8044819f148c8fa40138a82004a063c55b002502f62ac8012813f155c00940938dca004a046ce010011009e1bd802680f7153411840799bb60482035ca290791017602e80928087405402140518aa2187a01dc17702b622ac0a8401f8012030c06b800f0c72052c06a813b0232018c361834901d6525415687b30f6a1e443cf815102361d7419e868b040e0bd49cf80bc802b002400689c70e1a18ec15d80150d06119c32e401583b600ac2d0928f05761c3431d801510ce256c4e3818d0c7e007c035807b06d2300c4c9803b0d9a13a435480510bc100ee009816f02e20af408d401f8e1a18ec0c682bb003d0056386863b031a4a3c4ad8467018e0aec1a68738801b01e4006813500750036091801500f200ec00680fb005618cc35980e30206027c086808d0076174c009846d019d038e03c803b005603fc071810d011a04cc078861681c7005408582b50c661acc1a48555231900ee01d810d0246038c08080fd10a500ee07e81030186041c015803b00f1041e07e8103002a042c07182b1068e0d6c3dc812300f20454046854d002617f4022850d2a5503f604f810d01c6048c07e808c820301e400a810b007600ac15683aa81fb155400a810b068e006c01581150f2e229a04fc0791f86023203cc07902aa01e431180ff00c6025a03cc07901c6041c35a809f019e005408583470eba1ecc4b2409f813e041a03cc10700f2027e2a8812280f3041c00a810b019e01e400986b500a6040c2e9808c80f3023403c809f02b2006c0ab409f802a042c03c80e3068e041c2a586b50eba1ecc4b280ce80f3033c083854b0d6a00540858341013e04342af80fd020201e49b280fb001e5164029810281fb098400a810b01fa01e406cc2cd0d860d043ae875b251255c407b879d253615ac2b480d905ea07c48a5409f84c2041c03c817d002a042c1a0854b0d6a03f439285b10eb615ac2b487b325361f8419c81f3231a3d4c9b9402b813e00aa042c09f0109015604f805480f3027c03c4035813e00d201dc09f007502f604f80bc8087027c0214097813e025a0bdc09f1cb105e604f865282ef027c3284175813e13b2034c09f00d105c604f845682df027c9db416d813e0afa0b4c09f0705059e04f82c082c7027c1c4415f813e19d20adc09f1f35056604f8f8082af027c5c04155813e4f220a8c09f2755053e04f88b6829b027c517414b813e28d20a4c09f13c1051e04f84f6828b027c69e4143813e35fa0a0c09f184104fe04f8d6e827b027c5fa413b813e325209cc09f194904de04f8d088257027c5dc4129813e2d3a093c09f1a1d048e04f8d32823f027c633411d813e34d208dc09f1a41046604f8aea822f027c57e4111813e29e2086c09f15f5042e04f8ca2820f027c6ad4103813e36fa080c09f17c903fe04f8a5e81fb027c52d40fb813e35f207cc09f173d03d604f8bc081e7027c5ac40ef813e2e12075c09f16e9039e04f8b2a81c7027c5c140d7813e36aa06ac09f17ad033e04f8c468197027c60840c5813e2c62060c09f189102fe04f8b908167027c60b40ad813e2c1a054c09f17cd028e04f8a9e8143027c548409b813e2d82026c09f150100b604f8d5c802b027c00a804d0026311c0168afb0136) (q (ReplayFast.packedGroup 6 0x1e72e8000800b00140009111000e029c0928c3f021206da003c001001e002472e86e1000e00343508f2f05d60c2461f80b9017632ac6fe80010d421b7437b86ad1e121964005400da3b20002005c351002600e401e9124800f00043708e5d0012003c0a9804f02c201dc18d91a11956236c2f18074800b0cbc000c001000a04d40068001000a001c00d800b02ba046c31b801e801b001409080078022055c003800b00d200ec3ae800d0f6604e4a4a80ee8023001400080070586057c04280d0801b0004002815d0185002e000800502ba001c021856100ba0dec281812f08de057c16180ed02ca16f42928416800b0014005800d000b025c00e801700561acc0038001000a008401d817500224d9409383b1002900860008079002d007600b80010a2a04b407f400b803a00042818005010204cc6ed8561004e39540df8057017232ac04c94ef006238cc0678869103e002a00ec059000100560008005027e1454096942901fd0046008800702ea05b401d801500561acc000800526ca050c0298140802b05e4000808b02da00ac359803b2a22014c06b4011800e00ac000813900aa038a006c00d002205640038069007600ac3598001000a1d643f1801500e6028c08f86c126ca023c944813b0aca01b400583ff10a9005601d815900561acc247401182b2001c034803b00561acc000800501361b04944826701d500360ac800700d200ec01586b3001a042c073400d8d6600ec3ac8377000e003408e8139114e045a006c03b0d66001c12380a305aa047a005c08b005d001e198800180160004004831f000e008c006804a8017002c003c021000d002e006804b0002002c003865f0012044c254832b003a0b8c4bc80910dea1d1a006c5f3000d002e003800b298e0082005c04b001600ac2f38006801703740004007800e002c006800100120054514811305c6212c01584a902190036003800b002200040048015004a044c019809d01aa03ac00e897905e6020c166922f0019009600080090e1a0054a92814b006644a425782b9005650846ea84e10e6629ac08640118002002400380150036004402380888023001c0008009002a02240008007002a006c5148ba912823e5ca9291cb001a002ca10800300ca07b4004846b011a0124008802b075e009404d8141024e092c1c790fa804b0034003801b0056000405e848100a21204003801b005600342d082f300020024235800b002a0ebc9f68129006a032c87d90fd0d8243fc1c88387086e03f43f5803f05a2016c34c401180020024235801b002a052400880f5145225040198f97011a05a487f8137075e4fb487d841921f90046000801500120bb40444007800e004408b83450181004600088c701ad002e1958000800f0474006802d000e00ac0ef8207000201acaaf8007805a1ad4078811d0aa20004005801101de001c1c69183022e081c3bc401181e200b435a811d0aa21bb43958001298e084c0258a290205002e152800d01e200b435a811d0aa21d6440086ed0f5a0004004801101de002c0608719010e02a2003c0070019002e077800b0019004600680f10c7a531c109804b002201c4148400b8096002c003c24b018100060788001004a00ec003802d0272045c35a8349005203042d886ed0f661eb48c6811d001a00dc015863d00dd00de11e81de805303c400080250076001c016811702720d2435a817b231900862ff802a800f0084003811e8043001c0658025007603c4000810e800f0034003800102ce017c0128041069200ec07880b3056a02bc0294007801a008435a802502ea00ec0038104804304f400680f1004a1ad401d8175000e008449e886b0f5a200401486410fbe3bb403d87030d221b041ff8565067201f40394029804a00ec0788052804b44a400080f1004a00a405980c10d6a0ad401b8163231a154406540378002009401b80c0805304f4012c061000203c4012813900be03e435a8029006e039c1018173024a06e201bc5ff01ed00a602f8551023d009600080f1004a02a407a86b500a615440954025804a02741a08001024a125c0b993070f4a1ecc1ad81070aa20394016402586a2000403080f1004a0494078802909fa0bca014c34127ce3f7a012c15f05860daa000c02900c600ac1798001016604f4012803b02ea028401b838f019500de07887610ff21d643f1875d10d61ecc059804d017e265c07480370105013631d918d06ba3aec04182a50c7e1c2c01b867f01d2116434680ca804b00a400080832252024a000c00122520004007802900c60bcc31d80f1007605d43ae87b3004a028c97982a519b20462012c02900c60bcc033800102ea03c401d846d009a0524012807f02890136236817d0ec21fe43b6800f00c600ac1308483132e06ac07480a5035e382c0668391012a1cf43ff80fa800300a40318067000205d417980f10056098404f804d01ea09e4020404d890602b402684070aca4e7405840ad80760b3413c86c30146053c8c285a101b1027e06a827902310006014806700c60bcc049813b013a03c40cb83410eba1ecc00080c681270d4477b8a0701a5019e014803700ce0092031c63b00c5019e0338029006e046a033c00d005200dc09d802900ce00ac078834100421ee47ab81de80cf18ec05b403781261c2c04f931a805303c4014803b00d2) (ReplayFast.packedGroup 3 0x419780010012002c00080050006147c4aa40038002001459f8001001e0034008822d00060194002800717aa087410f93fb000e368c64882b5220e4c948f889011dba0b24161827b2242449c2c080c92126098487c843d25d6371c8924011800a233c000400f80024efc002c3cf223a0f3c00280451edd003600683cf0b9208b48aa400d8002233c00085c9001a004451b831b001e196c9b18455134d003e0068011000228dc2e4822d0006001c4f6858b01be003a006c0010b92001c008831b0019004628f8000801f000c14d913f098e2442006c0190be635b2005c35101560002004c961001d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37829 : (runProg 6 (evenMask 217) (s37829,get4 s37829 0) p37829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h31 h48 h52 h63 h64 h76 h80 h84 h87 h90 h93 h94 h99 h102 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37829 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,Z6976,(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R Z4624 u48 48),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1876,(R Z5527 u93 93),Z1876,Z1876⟩,⟨(R u52 Z2680 52),(R Z6068 u31 31),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4063,(R Z7359 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,Z4964,Z1108,Z1108⟩,⟨(R u57 Z2086 57),Z5623,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2929 u116 116),Z6432,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4348,(R Z7655 u31 31),(R u65 Z422 65)⟩,⟨Z1373,(R Z5211 u102 102),Z1373,Z1373⟩,⟨Z2273,(R (R Z5710 u48 48) u102 102),Z2273,Z2273⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z6745,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z618,Z4484,Z618,Z618⟩,⟨(R u65 Z1704 65),(R Z5307 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2452 u127 127),(R Z5817 u48 48),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3505,(R Z6850 u31 31),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3780,(R Z7100 u99 99),(R u65 Z23 65)⟩,⟨(R u20 Z926 20),(R Z4655 u48 48),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1931,(R Z5557 u93 93),Z1931,Z1931⟩,⟨(R Z2745 u61 61),(R Z6200 u31 31),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4095 u48 48),Z7501,(R Z295 u102 102)⟩,⟨(R u7 Z1145 7),(R Z4991 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2157,Z5645,Z2157,Z2157⟩,⟨(R u121 Z2957 121),(R Z6508 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z473,(R Z4392 u93 93),(R (R Z7736 u28 28) u31 31),Z473⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5239,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2289,(R (R Z5736 u48 48) u102 102),Z2289,Z2289⟩,⟨Z3324,Z6767,Z3324,Z3324⟩⟩,⟨⟨Z657,(R Z4516 u102 102),Z657,Z657⟩,⟨Z1753,(R Z5443 u102 102),Z1753,Z1753⟩,⟨(R u57 Z2512 57),(R Z5841 u48 48),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3579,Z6870,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,Z7244,(R u1 Z39 1)⟩,⟨(R u52 (R u20 Z989 20) 52),Z4684,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u7 Z1992 7),(R Z5578 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2827 63),(R Z6268 u99 99),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4200 u93 93),(R (R Z7588 u28 28) u31 31),(R u71 Z327 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5010 u102 102),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2191,(R Z5668 u117 117),Z2191,Z2191⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6584 u31 31),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z519,(R Z4428 u102 102),(R (R Z7778 u31 31) u99 99),Z519⟩,⟨(R u62 Z1504 62),(R Z5259 u102 102),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2344,Z5762,Z2344,Z2344⟩,⟨Z3380,Z6807,Z3380,Z3380⟩⟩,⟨⟨Z705,(R Z4548 u102 102),Z705,Z705⟩,⟨Z1818,Z5471,Z1818,Z1818⟩,⟨(R (R Z2608 u116 116) u122 122),Z5874,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3637,(R Z6894 u99 99),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,(R Z7323 u31 31),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,Z4722,Z1076,Z1076⟩,⟨Z2053,(R Z5600 u102 102),Z2053,Z2053⟩,⟨(R u52 Z2884 52),(R Z6348 u80 80),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4240 u117 117),(R Z7613 u99 99),(R u71 Z363 71)⟩,⟨(R u90 Z1328 90),Z5033,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2237 u99 99),(R Z5688 u48 48),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R Z3121 u116 116) u122 122),Z6708,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z587 76),Z4452,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1650,Z5283,Z1650,Z1650⟩,⟨(R u126 Z2393 126),Z5791,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3441,Z6828,Z3441,Z3441⟩⟩,⟨⟨(R Z779 u12 12),Z4584,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u52 Z1834 52),Z5501,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6016,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3674,(R (R Z6936 u28 28) u80 80),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3737,(R Z6993 u28 28),(R u1 Z11 1)⟩,⟨(R u20 Z877 20),Z4632,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1895,(R (R (R Z5535 u48 48) u93 93) u102 102),Z1895,Z1895⟩,⟨(R u52 (R u20 Z2684 20) 52),Z6092,(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4071,(R Z7412 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1115,(R (R Z4972 u48 48) u93 93),Z1115,Z1115⟩,⟨(R u121 Z2112 121),(R Z5628 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2936 57),(R Z6456 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4358,(R Z7693 u28 28),(R u65 Z430 65)⟩,⟨Z1381,(R Z5222 u93 93),Z1381,Z1381⟩,⟨(R u76 Z2277 76),(R Z5715 u102 102),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u126 Z3303 126),Z6752,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z629,Z4491,Z629,Z629⟩,⟨Z1723,(R Z5423 u93 93),Z1723,Z1723⟩,⟨Z2485,(R Z5821 u48 48),Z2485,Z2485⟩,⟨Z3521,(R Z6855 u31 31),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3805,(R (R Z7130 u28 28) u99 99),(R u65 Z27 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z4662 u48 48),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1939,(R (R Z5562 u93 93) u117 117),Z1939,Z1939⟩,⟨(R u62 Z2780 62),Z6216,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4103,Z7542,(R u7 Z304 7)⟩,⟨(R u20 Z1189 20),(R Z4995 u48 48),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2164,(R Z5654 u102 102),Z2164,Z2164⟩,⟨(R u121 Z2961 121),(R (R Z6536 u28 28) u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4404 u93 93),(R (R Z7741 u28 28) u99 99),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u76 Z1430 76),Z5244,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2310,(R Z5741 u102 102),Z2310,Z2310⟩,⟨Z3337,Z6778,Z3337,Z3337⟩⟩,⟨⟨Z667,(R (R Z4526 u48 48) u102 102),Z667,Z667⟩,⟨(R Z1760 u102 102),(R Z5447 u48 48),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2542 121),(R (R Z5848 u48 48) u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,Z6878,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R Z7259 u31 31),(R u1 Z44 1)⟩,⟨Z1028,(R Z4695 u117 117),Z1028,Z1028⟩,⟨(R u7 Z1997 7),(R Z5584 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2836 63),Z6284,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z334,Z4207,(R Z7592 u28 28),Z334⟩,⟨(R (R Z1233 u84 84) u87 87),Z5015,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2197,Z5674,Z2197,Z2197⟩,⟨(R u121 Z3047 121),(R Z6600 u31 31),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z526 76),Z4434,(R Z7791 u31 31),(R u76 Z526 76)⟩,⟨(R u62 Z1516 62),(R Z5263 u102 102),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2348,(R Z5769 u48 48),Z2348,Z2348⟩,⟨Z3386,(R Z6811 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R Z4564 u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,(R Z5477 u117 117),Z1822,Z1822⟩,⟨Z2613,Z5964,Z2613,Z2613⟩,⟨Z3645,Z6898,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,Z7327,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,Z4924,Z1082,Z1082⟩,⟨Z2064,Z5608,Z2064,Z2064⟩,⟨(R Z2902 u64 64),(R Z6364 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4319,Z7619,(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5039 u48 48),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2241 u99 99),Z5693,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u62 Z3192 62),Z6720,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4459,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5288 u117 117),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u63 Z2415 63),(R Z5797 u48 48),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3449,(R Z6832 u99 99),Z3449,Z3449⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z4596 u48 48),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u52 Z1838 52),(R Z5509 u93 93),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2668 52),Z6036,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3690,Z6959,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3752,Z7024,(R u1 Z15 1)⟩,⟨(R u90 Z907 90),Z4639,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5540 u93 93) u102 102),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z2726,(R Z6136 u31 31),Z2726,Z2726⟩⟩,⟨⟨Z268,(R Z4080 u102 102),(R (R Z7424 u28 28) u80 80),Z268⟩,⟨(R Z1124 u94 94),(R Z4977 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2121 121),(R Z5633 u48 48),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2941 57),Z6472,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z447,Z4364,(R Z7713 u99 99),Z447⟩,⟨Z1387,(R (R Z5228 u48 48) u93 93),Z1387,Z1387⟩,⟨(R u76 Z2281 76),(R (R Z5725 u48 48) u102 102),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3315 u127 127),Z6756,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4499 u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1732,(R Z5429 u93 93),Z1732,Z1732⟩,⟨Z2501,(R Z5828 u117 117),Z2501,Z2501⟩,⟨Z3528,Z6859,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,Z7148,(R u65 Z31 65)⟩,⟨(R u20 Z973 20),(R Z4666 u48 48),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1949,(R (R (R Z5568 u48 48) u93 93) u117 117),Z1949,Z1949⟩,⟨(R u62 Z2787 62),(R Z6236 u80 80),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4110,(R Z7568 u28 28),(R u7 Z315 7)⟩,⟨Z1197,Z4999,Z1197,Z1197⟩,⟨Z2177,(R Z5658 u102 102),Z2177,Z2177⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6560 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z484,(R Z4412 u93 93),(R (R Z7750 u28 28) u99 99),Z484⟩,⟨(R u76 Z1439 76),Z5249,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2319 u61 61),(R (R Z5747 u102 102) u117 117),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3352,(R (R Z6786 u80 80) u99 99),Z3352,Z3352⟩⟩,⟨⟨Z683,(R Z4531 u102 102),Z683,Z683⟩,⟨(R Z1764 u102 102),Z5452,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u52 Z2561 52),Z5855,(R u52 Z2561 52),(R u52 Z2561 52)⟩,⟨Z3614,(R Z6886 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R (R Z7297 u28 28) u80 80),(R u65 Z64 65)⟩,⟨Z1044,Z4702,Z1044,Z1044⟩,⟨(R u71 Z2018 71),Z5590,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2848,(R Z6304 u80 80),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z338 7),Z4216,(R (R Z7598 u31 31) u99 99),(R u7 Z338 7)⟩,⟨(R u57 Z1254 57),Z5021,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2204,Z5678,Z2204,Z2204⟩,⟨(R u121 Z3060 121),(R Z6636 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z545,Z4440,Z7808,Z545⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5268,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u62 Z2365 62),Z5776,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3413,Z6817,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z745 71),Z4571,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u52 Z1826 52),Z5486,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2625,Z5980,Z2625,Z2625⟩,⟨Z3661,Z6919,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3885,(R Z7334 u31 31),(R Z163 u12 12)⟩,⟨Z1098,Z4931,Z1098,Z1098⟩,⟨Z2076,(R Z5613 u117 117),Z2076,Z2076⟩,⟨Z2913,Z6392,Z2913,Z2913⟩⟩,⟨⟨(R u1 Z392 1),(R Z4328 u102 102),Z7627,(R u1 Z392 1)⟩,⟨Z1361,Z5045,Z1361,Z1361⟩,⟨Z2250,(R Z5698 u117 117),Z2250,Z2250⟩,⟨(R u126 Z3197 126),(R Z6724 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4464,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u1 Z1666 1),(R Z5293 u48 48),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2431,Z5802,Z2431,Z2431⟩,⟨Z3469,(R Z6840 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z823 1),(R Z4607 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1862,(R (R Z5517 u93 93) u117 117),Z1862,Z1862⟩,⟨(R u52 Z2672 52),Z6049,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3707,(R Z6964 u99 99),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R (R Z7072 u28 28) u80 80),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R Z4650 u48 48),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1925,(R (R Z5552 u48 48) u93 93),Z1925,Z1925⟩,⟨(R Z2740 u61 61),Z6184,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z284,Z4087,(R Z7491 u28 28),Z284⟩,⟨(R u7 Z1132 7),Z4985,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),(R Z5639 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6493 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4379 u93 93) u102 102),Z7723,(R (R Z464 u12 12) u26 26)⟩,⟨Z1391,(R Z5233 u93 93),Z1391,Z1391⟩,⟨Z2285,(R (R Z5732 u48 48) u102 102),Z2285,Z2285⟩,⟨Z3320,Z6760,Z3320,Z3320⟩⟩,⟨⟨Z653,Z4506,Z653,Z653⟩,⟨Z1740,Z5435,Z1740,Z1740⟩,⟨(R Z2505 u80 80),(R Z5833 u117 117),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3550,(R Z6865 u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3827,Z7163,Z35⟩,⟨(R u52 (R u20 Z980 20) 52),Z4676,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u7 Z1984 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2809 126),Z6252,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4114,(R Z7578 u28 28),(R u71 Z320 71)⟩,⟨Z1222,(R Z5006 u102 102),Z1222,Z1222⟩,⟨(R Z2186 u122 122),Z5664,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6573 u31 31) u99 99),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z506,Z4423,(R Z7762 u28 28),Z506⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5254 u117 117),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2325,Z5756,Z2325,Z2325⟩,⟨Z3372,(R Z6796 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4540 u102 102) u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1788,(R Z5462 u102 102),Z1788,Z1788⟩,⟨Z2585,(R Z5863 u117 117),Z2585,Z2585⟩,⟨Z3619,Z6890,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,Z7307,(R u65 Z68 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z4712 u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2030,(R Z5594 u117 117),Z2030,Z2030⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R Z6324 u80 80) u99 99),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4228 u48 48),(R Z7602 u31 31),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R Z5029 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,(R Z5683 u117 117),Z2212,Z2212⟩,⟨Z3107,Z6660,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z580 76),Z4447,(R Z7826 u99 99),(R u76 Z580 76)⟩,⟨Z1606,Z5275,Z1606,Z1606⟩,⟨(R u126 Z2380 126),(R Z5783 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3422,Z6821,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z751 71),Z4579,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u52 Z1830 52),(R Z5495 u117 117),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2657,(R Z5996 u31 31),Z2657,Z2657⟩,⟨Z3668,(R Z6923 u31 31),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z194,Z3955,Z7349,Z194⟩,⟨Z1102,Z4935,Z1102,Z1102⟩,⟨(R Z2080 u102 102),Z5619,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z2925 u116 116),(R Z6412 u28 28),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u1 Z402 1),Z4340,(R (R Z7643 u28 28) u31 31),(R u1 Z402 1)⟩,⟨(R Z1365 u28 28),(R Z5051 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2269,(R Z5703 u117 117),Z2269,Z2269⟩,⟨(R u126 Z3207 126),Z6740,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z605,Z4474,Z605,Z605⟩,⟨(R u65 Z1692 65),(R Z5299 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2448 u127 127),Z5809,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3473,(R Z6844 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u65 Z845 65),Z4614,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5522 u93 93),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u52 (R u20 Z2676 20) 52),Z6060,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,⟨Z3713,(R Z6972 u28 28),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,Z6977,(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z4627,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R (R Z5528 u93 93) u117 117),Z1879,Z1879⟩,⟨(R u52 (R u20 Z2681 20) 52),(R Z6076 u99 99),(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4064,(R Z7362 u31 31),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1109,(R Z4966 u93 93),Z1109,Z1109⟩,⟨(R u57 Z2089 57),(R Z5625 u48 48),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2930 u116 116),Z6436,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4352,(R Z7659 u31 31),(R u65 Z424 65)⟩,⟨Z1375,Z5216,Z1375,Z1375⟩,⟨Z2274,(R Z5711 u102 102),Z2274,Z2274⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z6748,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z620,(R Z4486 u48 48),Z620,Z620⟩,⟨(R Z1706 u99 99),(R Z5308 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2453 u127 127),(R Z5818 u48 48),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3506,(R Z6851 u31 31),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3782,Z7101,(R u65 Z24 65)⟩,⟨Z943,(R Z4656 u48 48),Z943,Z943⟩,⟨Z1933,(R (R Z5559 u48 48) u93 93),Z1933,Z1933⟩,⟨Z2772,Z6204,Z2772,Z2772⟩⟩,⟨⟨(R Z296 u102 102),(R Z4096 u48 48),(R Z7502 u28 28),(R Z296 u102 102)⟩,⟨(R u7 Z1148 7),Z4992,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2159,(R Z5648 u117 117),Z2159,Z2159⟩,⟨(R u121 Z2958 121),Z6512,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4396 u48 48) u93 93),(R (R Z7737 u28 28) u31 31),(R u90 Z476 90)⟩,⟨(R u90 Z1424 90),(R Z5240 u48 48),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2295,(R Z5738 u102 102),Z2295,Z2295⟩,⟨Z3326,(R Z6770 u31 31),Z3326,Z3326⟩⟩,⟨⟨Z663,(R Z4518 u102 102),Z663,Z663⟩,⟨Z1754,Z5444,Z1754,Z1754⟩,⟨(R u57 Z2518 57),(R Z5844 u48 48),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,Z6871,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3840,(R (R Z7250 u28 28) u99 99),(R u1 Z40 1)⟩,⟨Z1023,Z4686,Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R Z5579 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2830 63),Z6272,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4203,(R Z7589 u28 28),(R u71 Z329 71)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5012,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2193,Z5669,Z2193,Z2193⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6585 u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z520 76),Z4430,(R (R Z7779 u31 31) u99 99),(R u76 Z520 76)⟩,⟨(R u62 Z1509 62),(R Z5260 u102 102),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2345,Z5763,Z2345,Z2345⟩,⟨Z3382,(R Z6808 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),Z4554,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1819,Z5473,Z1819,Z1819⟩,⟨(R (R Z2610 u116 116) u122 122),Z5886,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3641,Z6895,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,Z7324,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,Z4723,Z1077,Z1077⟩,⟨(R Z2055 u48 48),(R (R Z5601 u48 48) u102 102),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u52 Z2885 52),Z6352,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u71 Z364 71),Z4244,(R Z7614 u99 99),(R u71 Z364 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5034,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2238,(R (R Z5689 u48 48) u117 117),Z2238,Z2238⟩,⟨(R (R Z3123 u116 116) u122 122),Z6713,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4455 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5285 u48 48),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2396 u102 102),(R Z5792 u117 117),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3443,(R Z6829 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z4590,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u52 Z1835 52),(R Z5503 u117 117),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6020,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3675,(R (R Z6937 u31 31) u80 80),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R Z7000 u28 28),(R u1 Z12 1)⟩,⟨(R u90 Z895 90),(R Z4633 u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1897,(R (R Z5537 u93 93) u102 102),Z1897,Z1897⟩,⟨(R u52 (R u20 Z2685 20) 52),Z6108,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨Z247,Z4072,(R (R Z7413 u28 28) u80 80),Z247⟩,⟨Z1118,(R Z4973 u93 93),Z1118,Z1118⟩,⟨(R u121 Z2115 121),Z5629,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2937 57),(R Z6460 u31 31),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4360,(R Z7696 u28 28),(R u65 Z431 65)⟩,⟨Z1384,(R Z5223 u93 93),Z1384,Z1384⟩,⟨(R u76 Z2278 76),(R Z5717 u102 102),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3304 126),Z6753,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z632,Z4494,Z632,Z632⟩,⟨Z1724,(R (R Z5424 u48 48) u93 93),Z1724,Z1724⟩,⟨Z2488,Z5823,Z2488,Z2488⟩,⟨Z3524,(R Z6856 u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,(R Z7133 u28 28),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R Z4663 u48 48),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1940,(R Z5564 u93 93),Z1940,Z1940⟩,⟨(R u62 Z2781 62),Z6220,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4104,(R Z7547 u99 99),(R u7 Z305 7)⟩,⟨Z1191,Z4996,Z1191,Z1191⟩,⟨Z2169,(R Z5655 u102 102),Z2169,Z2169⟩,⟨(R u121 Z2962 121),(R (R Z6544 u28 28) u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4407 u93 93) u117 117),(R Z7743 u28 28),(R u76 Z481 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5245,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2313,(R (R Z5743 u102 102) u117 117),Z2313,Z2313⟩,⟨Z3339,(R Z6780 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z675,(R (R Z4527 u48 48) u102 102),Z675,Z675⟩,⟨(R Z1761 u102 102),Z5448,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2547 121),(R Z5850 u48 48),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,Z6882,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,(R Z7261 u31 31),(R u1 Z45 1)⟩,⟨Z1032,(R Z4696 u117 117),Z1032,Z1032⟩,⟨(R u71 Z2007 71),(R Z5587 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2837,Z6292,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z335 7),Z4208,(R Z7593 u28 28),(R u7 Z335 7)⟩,⟨Z1235,(R Z5017 u117 117),Z1235,Z1235⟩,⟨Z2198,Z5675,Z2198,Z2198⟩,⟨(R u121 Z3048 121),Z6612,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4435,(R Z7795 u31 31),(R u76 Z529 76)⟩,⟨(R u62 Z1520 62),(R (R Z5264 u102 102) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2354 62),(R (R Z5770 u48 48) u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,Z6813,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),Z4566,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1823,Z5478,Z1823,Z1823⟩,⟨(R u52 Z2619 52),Z5968,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3647,Z6900,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3882,Z7331,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1086,Z4925,Z1086,Z1086⟩,⟨Z2073,Z5609,Z2073,Z2073⟩,⟨Z2907,(R Z6368 u31 31),Z2907,Z2907⟩⟩,⟨⟨(R Z386 u80 80),Z4320,Z7622,(R Z386 u80 80)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5040 u48 48),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2242,(R Z5694 u117 117),Z2242,Z2242⟩,⟨(R u62 Z3193 62),(R Z6721 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4460,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5289,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u63 Z2417 63),(R (R Z5798 u48 48) u117 117),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3451,Z6835,Z3451,Z3451⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z4600,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1855,(R Z5513 u93 93),Z1855,Z1855⟩,⟨(R u52 Z2669 52),Z6040,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3691,Z6960,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R Z7058 u28 28),(R u1 Z16 1)⟩,⟨(R u90 Z908 90),Z4640,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R Z5544 u48 48) u93 93),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z2729,Z6172,Z2729,Z2729⟩⟩,⟨⟨Z269,Z4083,(R (R (R Z7444 u28 28) u31 31) u80 80),Z269⟩,⟨(R Z1126 u94 94),Z4979,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2123 121),(R (R Z5634 u48 48) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2945 57),Z6476,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z458,(R Z4371 u93 93),(R Z7714 u99 99),Z458⟩,⟨Z1388,(R Z5229 u93 93),Z1388,Z1388⟩,⟨Z2282,(R Z5726 u102 102),Z2282,Z2282⟩,⟨Z3317,(R Z6757 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R Z650 u93 93),(R Z4500 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1734,Z5431,Z1734,Z1734⟩,⟨(R Z2502 u80 80),Z5829,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3530,Z6860,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R Z7153 u99 99),(R u65 Z32 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z4667 u48 48),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1950,(R (R Z5569 u48 48) u93 93),Z1950,Z1950⟩,⟨(R u62 Z2789 62),Z6240,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4111,(R Z7569 u31 31),(R u7 Z317 7)⟩,⟨(R u20 Z1199 20),Z5000,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2180,(R (R Z5659 u102 102) u117 117),Z2180,Z2180⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6565 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4415 u93 93),(R (R Z7751 u28 28) u99 99),(R u90 Z485 90)⟩,⟨Z1455,(R Z5251 u48 48),Z1455,Z1455⟩,⟨(R Z2320 u61 61),(R (R Z5748 u102 102) u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3353,(R Z6788 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z687,(R Z4532 u102 102),Z687,Z687⟩,⟨Z1770,(R (R Z5457 u48 48) u102 102),Z1770,Z1770⟩,⟨(R u52 Z2563 52),(R Z5857 u117 117),(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3615,Z6887,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R (R Z7298 u31 31) u80 80),(R u65 Z65 65)⟩,⟨Z1046,Z4703,Z1046,Z1046⟩,⟨(R u71 Z2019 71),(R Z5591 u48 48),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2857,(R Z6308 u80 80),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z339 7),Z4220,(R Z7599 u31 31),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5022 u48 48),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2206,(R Z5680 u48 48),Z2206,Z2206⟩,⟨Z3071,(R Z6644 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z574 76),(R Z4443 u48 48),Z7812,(R u76 Z574 76)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5270 u48 48),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u62 Z2367 62),Z5777,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3415,Z6818,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z746 71),(R Z4575 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1827,(R Z5488 u48 48),Z1827,Z1827⟩,⟨Z2630,Z5984,Z2630,Z2630⟩,⟨Z3663,Z6920,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3886,(R Z7336 u99 99),(R u76 Z182 76)⟩,⟨Z1099,Z4932,Z1099,Z1099⟩,⟨(R Z2077 u102 102),Z5614,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2914,Z6404,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z395 1),Z4332,Z7629,(R u1 Z395 1)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5047 u117 117),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2256,Z5699,Z2256,Z2256⟩,⟨(R u126 Z3198 126),Z6731,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z599,(R Z4470 u102 102),Z599,Z599⟩,⟨(R u1 Z1672 1),(R (R Z5294 u48 48) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2432,Z5804,Z2432,Z2432⟩,⟨Z3470,(R (R Z6841 u28 28) u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z828 1),(R Z4608 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z5518 u93 93),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u52 (R u20 Z2673 20) 52),Z6052,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩,⟨Z3708,Z6965,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R (R Z7073 u31 31) u80 80),(R u65 Z20 65)⟩,⟨Z917,(R Z4651 u48 48),Z917,Z917⟩,⟨Z1926,(R Z5554 u93 93),Z1926,Z1926⟩,⟨(R Z2741 u61 61),Z6188,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z287,Z4088,(R Z7494 u99 99),Z287⟩,⟨(R u7 Z1135 7),(R Z4987 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2131,Z5640,Z2131,Z2131⟩,⟨(R u121 Z2954 121),(R Z6496 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z4380 u93 93) u102 102),Z7727,(R u90 (R u76 Z469 76) 90)⟩,⟨Z1392,Z5235,Z1392,Z1392⟩,⟨(R u76 Z2286 76),(R (R Z5733 u48 48) u102 102),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3321,Z6761,Z3321,Z3321⟩⟩,⟨⟨Z654,Z4507,Z654,Z654⟩,⟨Z1741,(R Z5436 u48 48),Z1741,Z1741⟩,⟨(R Z2506 u80 80),Z5835,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3572,(R Z6866 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,Z7216,(R u1 Z36 1)⟩,⟨(R u20 Z982 20),(R Z4679 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1986 7),(R Z5574 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2813 126),(R Z6256 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4115,(R Z7581 u99 99),(R u71 Z322 71)⟩,⟨Z1223,(R Z5007 u102 102),Z1223,Z1223⟩,⟨(R Z2187 u122 122),(R Z5665 u48 48),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3021 57),(R (R Z6576 u31 31) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4424,(R Z7763 u28 28),(R Z514 u12 12)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5255,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2334,(R Z5757 u117 117),Z2334,Z2334⟩,⟨Z3373,Z6802,Z3373,Z3373⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4544 u102 102),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1789,(R Z5466 u48 48),Z1789,Z1789⟩,⟨Z2596,(R Z5864 u117 117),Z2596,Z2596⟩,⟨Z3620,(R Z6891 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,Z7320,(R u65 Z69 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z4713 u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2042,Z5595,Z2042,Z2042⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6328 u80 80),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),Z4232,(R Z7604 u31 31),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),Z5030,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2222,Z5684,Z2222,Z2222⟩,⟨(R (R Z3118 u116 116) u122 122),Z6664,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z581 76),Z4448,(R Z7827 u99 99),(R u76 Z581 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5278 u48 48),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u126 Z2384 126),(R Z5784 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3425,(R Z6822 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R Z754 u80 80),Z4580,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1831,Z5496,Z1831,Z1831⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6004 u99 99),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3670,(R Z6925 u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3966,(R (R Z7353 u28 28) u31 31),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,Z4954,Z1103,Z1103⟩,⟨Z2081,Z5620,Z2081,Z2081⟩,⟨(R Z2926 u116 116),(R Z6416 u31 31),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4342 u48 48),(R Z7644 u28 28),(R u65 Z415 65)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5052 u117 117),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2270,Z5705,Z2270,Z2270⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6741 u99 99),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z606,Z4475,Z606,Z606⟩,⟨(R u65 Z1694 65),Z5300,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2449,(R Z5811 u117 117),Z2449,Z2449⟩,⟨Z3475,(R Z6845 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z847 65),Z4615,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z5523 u93 93),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u52 Z2677 52),(R Z6061 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3722,(R Z6973 u31 31),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,Z6986,(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z4628,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z5529 u93 93),Z1893,Z1893⟩,⟨(R u52 (R u20 Z2682 20) 52),Z6080,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4067 u93 93),(R Z7364 u31 31),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1112,(R Z4967 u93 93),Z1112,Z1112⟩,⟨(R u57 Z2095 57),Z5626,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2933 57),Z6440,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4355 u117 117),(R Z7672 u99 99),(R u65 Z427 65)⟩,⟨Z1378,Z5219,Z1378,Z1378⟩,⟨(R u76 Z2275 76),(R (R Z5713 u102 102) u117 117),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3301 126),(R Z6749 u80 80),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z621,(R Z4488 u48 48),Z621,Z621⟩,⟨Z1712,Z5310,Z1712,Z1712⟩,⟨Z2481,(R (R Z5819 u48 48) u117 117),Z2481,Z2481⟩,⟨Z3517,(R Z6852 u31 31),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,Z7107,(R u65 Z25 65)⟩,⟨Z958,(R (R Z4659 u48 48) u117 117),Z958,Z958⟩,⟨Z1934,(R Z5560 u93 93),Z1934,Z1934⟩,⟨(R u62 Z2774 62),(R Z6208 u99 99),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R Z297 u102 102),Z4100,(R Z7512 u28 28),(R Z297 u102 102)⟩,⟨Z1182,Z4993,Z1182,Z1182⟩,⟨Z2161,Z5650,Z2161,Z2161⟩,⟨(R u121 Z2959 121),Z6516,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4400 u93 93),(R (R Z7738 u28 28) u31 31),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u76 Z1426 76),Z5241,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2304,(R (R Z5739 u102 102) u117 117),Z2304,Z2304⟩,⟨Z3328,Z6771,Z3328,Z3328⟩⟩,⟨⟨Z664,(R Z4523 u102 102),Z664,Z664⟩,⟨Z1758,Z5445,Z1758,Z1758⟩,⟨(R u121 Z2535 121),(R Z5845 u48 48),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,Z6874,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3841,(R Z7254 u28 28),(R u1 Z41 1)⟩,⟨Z1025,Z4687,Z1025,Z1025⟩,⟨(R u7 Z1995 7),(R (R Z5581 u93 93) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2832,Z6276,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z331 71),Z4204,(R (R Z7590 u28 28) u99 99),(R u71 Z331 71)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5013,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2194,Z5670,Z2194,Z2194⟩,⟨(R u57 Z3032 57),(R Z6588 u31 31),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4431,(R (R Z7781 u31 31) u99 99),(R u76 Z522 76)⟩,⟨(R u62 Z1510 62),(R (R Z5261 u48 48) u102 102),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2346,Z5766,Z2346,Z2346⟩,⟨Z3384,(R Z6809 u31 31),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),Z4558,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1820,(R Z5474 u48 48),Z1820,Z1820⟩,⟨(R Z2611 u122 122),(R Z5918 u31 31),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3642,Z6896,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,(R Z7325 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z4724,Z1079,Z1079⟩,⟨Z2061,(R Z5605 u102 102),Z2061,Z2061⟩,⟨Z2888,Z6356,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z366 71),Z4247,(R Z7615 u99 99),(R u71 Z366 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5036 u48 48),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2239 u99 99),(R Z5690 u48 48),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6714,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4456 u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1654 u94 94),Z5286,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2401,Z5794,Z2401,Z2401⟩,⟨Z3445,(R Z6830 u31 31),Z3445,Z3445⟩⟩,⟨⟨(R (R Z781 u12 12) u48 48),(R Z4594 u48 48),(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨Z1836,(R Z5504 u117 117),Z1836,Z1836⟩,⟨(R Z2665 u99 99),Z6028,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3677,(R (R Z6939 u80 80) u99 99),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,(R Z7003 u31 31),(R u1 Z13 1)⟩,⟨Z897,(R Z4635 u117 117),Z897,Z897⟩,⟨(R (R Z1918 u102 102) u117 117),(R (R (R Z5538 u93 93) u102 102) u117 117),(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,⟨(R u52 (R u20 Z2686 20) 52),(R Z6112 u80 80),(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨Z265,Z4074,(R (R Z7416 u80 80) u99 99),Z265⟩,⟨Z1121,(R (R Z4975 u93 93) u117 117),Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z5630,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2939 57),Z6464,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z436,Z4362,(R Z7701 u31 31),Z436⟩,⟨Z1385,(R Z5225 u93 93),Z1385,Z1385⟩,⟨Z2279,(R Z5720 u102 102),Z2279,Z2279⟩,⟨(R u126 Z3305 126),(R Z6754 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z646 u93 93),Z4495,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1726,(R Z5425 u93 93),Z1726,Z1726⟩,⟨Z2491,Z5825,Z2491,Z2491⟩,⟨Z3525,Z6857,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3808,(R Z7137 u31 31),(R u65 Z29 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z4664 u48 48),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1947,(R (R Z5566 u48 48) u93 93),Z1947,Z1947⟩,⟨(R u62 Z2783 62),Z6224,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4107 u117 117),(R Z7548 u99 99),(R u7 Z306 7)⟩,⟨(R u20 Z1193 20),Z4997,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2171,(R (R Z5656 u48 48) u102 102),Z2171,Z2171⟩,⟨(R u121 Z2963 121),(R Z6548 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4408 u93 93) u117 117),(R Z7744 u28 28),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u90 Z1433 90),(R Z5247 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2316 u61 61),(R Z5744 u102 102),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3341,(R (R Z6783 u28 28) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z676,(R (R Z4528 u48 48) u102 102),Z676,Z676⟩,⟨Z1762,(R Z5450 u117 117),Z1762,Z1762⟩,⟨(R u121 Z2548 121),(R Z5853 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,Z6884,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R Z7262 u31 31),(R u65 Z62 65)⟩,⟨Z1038,Z4699,Z1038,Z1038⟩,⟨(R u71 Z2012 71),Z5588,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z2839 63),(R Z6296 u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4210 u102 102),(R Z7594 u28 28),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),Z5018,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2200,(R Z5676 u117 117),Z2200,Z2200⟩,⟨(R u121 Z3058 121),Z6620,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z535,Z4436,(R Z7798 u99 99),Z535⟩,⟨Z1585,(R Z5265 u102 102),Z1585,Z1585⟩,⟨(R u62 Z2356 62),(R Z5771 u48 48),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3390,Z6814,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),Z4567,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 Z1824 52),Z5482,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2620 52),(R Z5972 u80 80),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3649,Z6901,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3883,Z7332,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R Z4926 u102 102),Z1088,Z1088⟩,⟨Z2074,(R Z5610 u48 48),Z2074,Z2074⟩,⟨Z2908,(R Z6376 u99 99),Z2908,Z2908⟩⟩,⟨⟨Z387,Z4322,Z7623,Z387⟩,⟨Z1341,(R Z5043 u117 117),Z1341,Z1341⟩,⟨Z2244,Z5695,Z2244,Z2244⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6722 u31 31),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z596 76),Z4462,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1659,Z5290,Z1659,Z1659⟩,⟨(R Z2423 u48 48),(R Z5799 u48 48),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3456,Z6838,Z3456,Z3456⟩⟩,⟨⟨Z811,Z4602,Z811,Z811⟩,⟨Z1857,(R (R Z5514 u48 48) u93 93),Z1857,Z1857⟩,⟨(R u52 (R u20 Z2670 20) 52),(R Z6044 u80 80),(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,⟨Z3692,(R Z6961 u28 28),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R Z7059 u31 31),(R u1 Z17 1)⟩,⟨Z909,Z4643,Z909,Z909⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5548 u93 93),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2735,(R Z6176 u80 80),Z2735,Z2735⟩⟩,⟨⟨Z270,Z4084,Z7489,Z270⟩,⟨(R Z1127 u94 94),Z4983,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),(R Z5636 u48 48),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2946 57),Z6484,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4372 u93 93),(R Z7717 u99 99),(R (R Z461 u12 12) u26 26)⟩,⟨Z1389,(R (R Z5231 u93 93) u117 117),Z1389,Z1389⟩,⟨(R u76 Z2283 76),(R Z5729 u102 102),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3318,Z6758,Z3318,Z3318⟩⟩,⟨⟨(R Z651 u93 93),Z4504,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1735,Z5433,Z1735,Z1735⟩,⟨(R Z2503 u80 80),Z5830,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3531,(R Z6863 u99 99),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3825,(R Z7154 u99 99),(R u65 Z33 65)⟩,⟨(R u20 Z976 20),(R Z4668 u48 48),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1977,(R (R Z5570 u48 48) u93 93),Z1977,Z1977⟩,⟨(R u62 Z2790 62),Z6244,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4112,(R Z7571 u99 99),(R u71 Z318 71)⟩,⟨(R u20 Z1200 20),(R Z5004 u102 102),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2183 u122 122),(R Z5660 u102 102),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6568 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4416 u93 93),(R (R Z7753 u28 28) u99 99),(R u90 Z486 90)⟩,⟨Z1464,Z5252,Z1464,Z1464⟩,⟨(R Z2321 u61 61),(R Z5750 u102 102),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3355,Z6793,Z3355,Z3355⟩⟩,⟨⟨Z696,(R Z4535 u102 102),Z696,Z696⟩,⟨Z1773,(R Z5458 u102 102),Z1773,Z1773⟩,⟨(R u52 Z2572 52),(R Z5858 u117 117),(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3616,Z6888,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R (R Z7300 u80 80) u99 99),(R u65 Z66 65)⟩,⟨Z1047,Z4704,Z1047,Z1047⟩,⟨(R u71 Z2023 71),Z5592,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R Z6312 u28 28) u80 80),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4224,(R Z7600 u31 31),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5024,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2207,Z5681,Z2207,Z2207⟩,⟨(R u52 Z3079 52),(R Z6652 u99 99),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4444 u48 48),(R Z7822 u99 99),(R u76 Z575 76)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5273 u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u62 Z2368 62),Z5780,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3417,(R Z6819 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z748 71),(R Z4576 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u52 Z1828 52),(R Z5489 u48 48),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2632,Z5988,Z2632,Z2632⟩,⟨Z3665,Z6921,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3898,Z7337,(R u76 Z185 76)⟩,⟨Z1100,(R Z4933 u117 117),Z1100,Z1100⟩,⟨(R Z2078 u102 102),Z5615,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2920,Z6408,Z2920,Z2920⟩⟩,⟨⟨(R u1 Z396 1),Z4334,(R Z7633 u28 28),(R u1 Z396 1)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5048,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R Z2264 u12 12) u48 48),Z5700,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u126 Z3201 126),Z6735,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z602,(R Z4471 u102 102),Z602,Z602⟩,⟨(R u1 Z1677 1),(R Z5296 u48 48),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2434,Z5805,Z2434,Z2434⟩,⟨Z3471,(R Z6842 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z840 65),Z4610,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1866 u99 99),(R Z5519 u93 93),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u52 Z2674 52),Z6056,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3710,Z6970,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,Z7095,(R u65 Z21 65)⟩,⟨(R u20 Z919 20),(R Z4652 u48 48),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1927,(R (R Z5555 u93 93) u117 117),Z1927,Z1927⟩,⟨(R Z2743 u61 61),Z6192,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z290,Z4091,Z7495,Z290⟩,⟨(R u7 Z1139 7),Z4988,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z5641,Z2136,Z2136⟩,⟨(R u121 Z2955 121),(R Z6497 u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4384 u93 93),(R (R (R Z7734 u28 28) u31 31) u99 99),(R u76 Z470 76)⟩,⟨Z1393,(R Z5236 u102 102),Z1393,Z1393⟩,⟨(R u76 Z2287 76),(R (R (R Z5734 u48 48) u102 102) u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3322,Z6763,Z3322,Z3322⟩⟩,⟨⟨Z655,Z4508,Z655,Z655⟩,⟨Z1746,(R Z5439 u117 117),Z1746,Z1746⟩,⟨Z2507,(R Z5838 u48 48),Z2507,Z2507⟩,⟨Z3574,(R Z6868 u99 99),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R Z7217 u28 28),(R u1 Z37 1)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z4680 u117 117),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u7 Z1987 7),(R Z5575 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2816 126),(R Z6260 u31 31),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4116,Z7584,(R u71 Z324 71)⟩,⟨Z1224,(R (R Z5008 u102 102) u117 117),Z1224,Z1224⟩,⟨(R Z2188 u122 122),Z5666,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3022 57),(R Z6580 u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4426 u102 102),(R Z7765 u28 28),(R Z515 u12 12)⟩,⟨(R Z1472 u61 61),Z5256,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2336,Z5759,Z2336,Z2336⟩,⟨Z3375,Z6805,Z3375,Z3375⟩⟩,⟨⟨(R Z703 u94 94),(R Z4546 u102 102),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1790,Z5467,Z1790,Z1790⟩,⟨Z2605,Z5866,Z2605,Z2605⟩,⟨Z3633,(R Z6892 u31 31),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,Z7321,(R u65 Z70 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4715 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2051 u48 48),Z5596,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6332 u80 80),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4235,Z7608,(R u7 Z344 7)⟩,⟨(R u90 Z1316 90),Z5031,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2228,Z5685,Z2228,Z2228⟩,⟨(R (R Z3119 u116 116) u122 122),Z6672,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z582 76),Z4450,(R Z7829 u99 99),(R u76 Z582 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5280,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u126 Z2386 126),Z5786,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3427,Z6823,Z3427,Z3427⟩⟩,⟨⟨Z761,Z4582,Z761,Z761⟩,⟨(R u52 Z1832 52),Z5497,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R Z2661 u116 116),Z6008,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3671,Z6926,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4055,(R Z7356 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,Z4958,Z1105,Z1105⟩,⟨(R Z2082 u102 102),(R Z5621 u117 117),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R Z2927 u116 116),(R Z6424 u99 99),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4343 u48 48),(R Z7646 u28 28),(R u65 Z418 65)⟩,⟨Z1369,Z5054,Z1369,Z1369⟩,⟨Z2271,(R Z5708 u102 102),Z2271,Z2271⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6743,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z609,Z4478,Z609,Z609⟩,⟨(R u65 Z1695 65),Z5301,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2450 u127 127),(R Z5812 u117 117),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3501,(R Z6847 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z849 65),Z4616,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1870 u116 116),(R (R Z5525 u48 48) u93 93),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 Z2678 52),(R Z6064 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3725,Z6974,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R (R Z6992 u28 28) u31 31),(R u1 Z7 1)⟩,⟨Z864,Z4631,Z864,Z864⟩,⟨Z1894,(R Z5530 u93 93),Z1894,Z1894⟩,⟨(R u52 Z2683 52),Z6084,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4068 u93 93),(R Z7369 u31 31),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R Z4971 u93 93),Z1114,Z1114⟩,⟨(R u57 Z2099 57),Z5627,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2935 57),Z6452,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4356 u117 117),(R (R Z7688 u28 28) u31 31),(R u65 Z428 65)⟩,⟨Z1379,Z5220,Z1379,Z1379⟩,⟨Z2276,(R Z5714 u102 102),Z2276,Z2276⟩,⟨(R u126 Z3302 126),Z6751,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z626,Z4490,Z626,Z626⟩,⟨Z1720,(R Z5419 u93 93),Z1720,Z1720⟩,⟨Z2482,(R Z5820 u48 48),Z2482,Z2482⟩,⟨Z3519,(R Z6853 u31 31),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,(R (R Z7128 u28 28) u31 31),(R u65 Z26 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z4660 u48 48) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1937,(R Z5561 u93 93),Z1937,Z1937⟩,⟨(R u62 Z2777 62),Z6212,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z298 u102 102),Z4102,Z7521,(R Z298 u102 102)⟩,⟨(R u20 Z1187 20),Z4994,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2162,(R Z5653 u102 102),Z2162,Z2162⟩,⟨(R u121 Z2960 121),Z6524,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4403 u93 93),(R (R Z7740 u28 28) u31 31),(R u76 Z479 76)⟩,⟨Z1427,(R Z5243 u117 117),Z1427,Z1427⟩,⟨Z2308,(R Z5740 u102 102),Z2308,Z2308⟩,⟨Z3333,(R Z6772 u99 99),Z3333,Z3333⟩⟩,⟨⟨Z666,(R Z4524 u102 102),Z666,Z666⟩,⟨(R Z1759 u102 102),Z5446,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2541 121),(R (R Z5847 u48 48) u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,Z6875,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R (R Z7258 u31 31) u99 99),(R u1 Z42 1)⟩,⟨Z1027,Z4688,Z1027,Z1027⟩,⟨(R u7 Z1996 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2834 63),Z6280,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4206,(R Z7591 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1232 u87 87),(R Z5014 u48 48),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2196,(R Z5673 u48 48),Z2196,Z2196⟩,⟨(R u121 Z3046 121),(R Z6592 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4432,(R Z7783 u31 31),(R u76 Z523 76)⟩,⟨(R u62 Z1515 62),(R Z5262 u102 102),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2347,(R Z5768 u48 48),Z2347,Z2347⟩,⟨Z3385,Z6810,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),(R Z4562 u48 48),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u52 Z1821 52),Z5476,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R Z2612 u116 116) u122 122),Z5956,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3644,Z6897,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3880,Z7326,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1080,(R Z4923 u93 93),Z1080,Z1080⟩,⟨Z2062,(R Z5606 u102 102),Z2062,Z2062⟩,⟨(R u52 Z2897 52),Z6360,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u71 Z367 71),Z4248,(R Z7617 u99 99),(R u71 Z367 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5037 u48 48),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2240 u99 99),(R Z5691 u48 48),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u62 Z3191 62),Z6718,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4458,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5287,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u63 Z2413 63),(R Z5796 u48 48),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3446,Z6831,Z3446,Z3446⟩⟩,⟨⟨(R Z782 u48 48),(R Z4595 u48 48),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u52 Z1837 52),Z5506,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2667 52),Z6032,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3689,Z6953,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3741,(R Z7009 u99 99),(R u1 Z14 1)⟩,⟨(R u90 Z899 90),(R Z4636 u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1919 u102 102),(R (R Z5539 u93 93) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2723,Z6124,Z2723,Z2723⟩⟩,⟨⟨Z267,Z4076,(R Z7418 u80 80),Z267⟩,⟨(R Z1123 u94 94),(R Z4976 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),(R Z5632 u48 48),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2940 57),(R Z6468 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,Z4363,Z7708,Z440⟩,⟨Z1386,(R Z5227 u93 93),Z1386,Z1386⟩,⟨Z2280,(R Z5723 u102 102),Z2280,Z2280⟩,⟨(R u126 Z3306 126),(R Z6755 u31 31),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z647,Z4496,Z647,Z647⟩,⟨Z1729,(R Z5428 u93 93),Z1729,Z1729⟩,⟨Z2497,Z5826,Z2497,Z2497⟩,⟨Z3527,Z6858,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3809,(R Z7145 u99 99),(R u65 Z30 65)⟩,⟨(R u20 Z971 20),(R Z4665 u48 48),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1948,(R (R Z5567 u48 48) u93 93),Z1948,Z1948⟩,⟨(R u62 Z2786 62),Z6232,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4108 u117 117),Z7557,(R u7 Z312 7)⟩,⟨(R u20 Z1195 20),(R Z4998 u117 117),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2173,(R Z5657 u102 102),Z2173,Z2173⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6552 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4411 u93 93),(R (R Z7749 u28 28) u99 99),(R u90 Z483 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5248,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2318 u61 61),(R Z5745 u102 102),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3351,(R Z6785 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z677,(R Z4530 u102 102),Z677,Z677⟩,⟨(R Z1763 u102 102),Z5451,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2560,Z5854,Z2560,Z2560⟩,⟨Z3613,Z6885,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,Z7267,(R u65 Z63 65)⟩,⟨Z1041,Z4700,Z1041,Z1041⟩,⟨(R u71 Z2013 71),Z5589,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2840 63),(R Z6300 u80 80),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4212 u102 102),(R Z7596 u28 28),(R u7 Z337 7)⟩,⟨(R u57 Z1251 57),Z5019,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2202,Z5677,Z2202,Z2202⟩,⟨(R u121 Z3059 121),(R Z6632 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z538,Z4439,(R Z7799 u99 99),Z538⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5266 u102 102),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u62 Z2358 62),(R Z5772 u48 48),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3412,Z6815,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z742 71),Z4568,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,(R Z5484 u117 117),Z1825,Z1825⟩,⟨(R u52 Z2623 52),Z5976,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3651,Z6918,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z3884,(R Z7333 u28 28),Z141⟩,⟨Z1097,Z4929,Z1097,Z1097⟩,⟨Z2075,Z5612,Z2075,Z2075⟩,⟨Z2912,Z6380,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z389 1),Z4324,Z7626,(R u1 Z389 1)⟩,⟨Z1355,Z5044,Z1355,Z1355⟩,⟨Z2245,Z5696,Z2245,Z2245⟩,⟨(R u126 Z3195 126),Z6723,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4463,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u1 Z1663 1),(R Z5292 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2428,(R Z5800 u48 48),Z2428,Z2428⟩,⟨Z3458,(R (R Z6839 u28 28) u31 31),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z817 1),Z4603,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1859,(R Z5515 u93 93),Z1859,Z1859⟩,⟨(R u52 Z2671 52),Z6048,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3696,(R Z6962 u31 31),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3757,Z7064,(R u1 Z18 1)⟩,⟨(R u90 Z910 90),Z4644,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1923 u117 117),(R Z5549 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2738,Z6180,Z2738,Z2738⟩⟩,⟨⟨Z271,Z4086,Z7490,Z271⟩,⟨(R Z1128 u94 94),(R Z4984 u48 48),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2126 121),Z5638,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),Z6492,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4376 u93 93),Z7719,(R Z462 u12 12)⟩,⟨Z1390,(R Z5232 u93 93),Z1390,Z1390⟩,⟨(R u76 Z2284 76),(R Z5730 u102 102),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3319,Z6759,Z3319,Z3319⟩⟩,⟨⟨Z652,Z4505,Z652,Z652⟩,⟨Z1736,Z5434,Z1736,Z1736⟩,⟨(R Z2504 u80 80),(R Z5832 u117 117),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3534,(R Z6864 u99 99),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R Z7155 u99 99),(R u65 Z34 65)⟩,⟨(R u52 (R u20 Z977 20) 52),Z4675,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u7 Z1981 7),(R Z5572 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2792 62),Z6248,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4113,Z7577,(R u71 Z319 71)⟩,⟨Z1206,(R (R Z5005 u48 48) u102 102),Z1206,Z1206⟩,⟨(R Z2185 u122 122),(R Z5661 u102 102),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3018,(R Z6572 u31 31),Z3018,Z3018⟩⟩,⟨⟨Z493,Z4422,(R Z7759 u28 28),Z493⟩,⟨(R (R Z1469 u31 31) u61 61),Z5253,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2323,(R Z5754 u48 48),Z2323,Z2323⟩,⟨Z3359,Z6795,Z3359,Z3359⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4539 u102 102) u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1787,(R Z5461 u102 102),Z1787,Z1787⟩,⟨(R u52 Z2576 52),Z5860,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3617,Z6889,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R Z7303 u80 80),(R u65 Z67 65)⟩,⟨Z1049,(R Z4711 u117 117),Z1049,Z1049⟩,⟨(R Z2024 u99 99),Z5593,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R Z2874 u87 87) u117 117),(R (R Z6316 u31 31) u80 80),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4227 u48 48),(R Z7601 u31 31),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5027,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2210,Z5682,Z2210,Z2210⟩,⟨(R (R Z3094 u28 28) u64 64),Z6656,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),Z4446,(R Z7823 u99 99),(R u76 Z576 76)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5274,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2377 126),Z5781,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3420,(R Z6820 u31 31),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z749 71),Z4578,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1829,(R Z5492 u48 48),Z1829,Z1829⟩,⟨Z2652,(R Z5992 u28 28),Z2652,Z2652⟩,⟨Z3666,(R Z6922 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3914,Z7342,(R Z190 u84 84)⟩,⟨Z1101,Z4934,Z1101,Z1101⟩,⟨(R Z2079 u102 102),(R Z5618 u48 48),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2924,(R Z6409 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u1 Z398 1),Z4336,(R Z7634 u31 31),(R u1 Z398 1)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5049,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z5702 u117 117),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R u126 Z3202 126),(R Z6738 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z603,(R Z4472 u102 102),Z603,Z603⟩,⟨(R u1 Z1678 1),Z5298,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2440,Z5808,Z2440,Z2440⟩,⟨Z3472,(R Z6843 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z843 65),Z4612,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1867 u99 99) u116 116),(R (R Z5521 u93 93) u102 102),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u52 (R u20 Z2675 20) 52),Z6057,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,⟨Z3712,Z6971,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R Z7097 u28 28),(R u65 Z22 65)⟩,⟨(R u20 Z922 20),(R Z4654 u48 48),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1928,(R Z5556 u93 93),Z1928,Z1928⟩,⟨(R Z2744 u61 61),(R Z6196 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z294,Z4092,Z7500,Z294⟩,⟨(R u7 Z1141 7),Z4989,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,Z5644,Z2151,Z2151⟩,⟨(R u121 Z2956 121),(R Z6500 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4388 u93 93),(R (R Z7735 u28 28) u31 31),(R u90 Z472 90)⟩,⟨(R u90 Z1421 90),Z5238,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u76 Z2288 76),(R (R Z5735 u48 48) u102 102),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3323,Z6766,Z3323,Z3323⟩⟩,⟨⟨Z656,(R Z4514 u102 102),Z656,Z656⟩,⟨Z1752,Z5441,Z1752,Z1752⟩,⟨(R u57 Z2509 57),(R Z5840 u48 48),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3575,Z6869,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R Z7218 u31 31),(R u1 Z38 1)⟩,⟨(R u52 (R u20 Z986 20) 52),Z4683,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u7 Z1990 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z6264,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),Z4196,Z7587,(R u71 Z326 71)⟩,⟨Z1228,(R Z5009 u102 102),Z1228,Z1228⟩,⟨Z2189,Z5667,Z2189,Z2189⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6581 u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4427 u102 102),(R Z7767 u28 28),(R Z518 u12 12)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5258 u102 102),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2342,(R Z5761 u48 48),Z2342,Z2342⟩,⟨Z3376,Z6806,Z3376,Z3376⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4547 u102 102),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1791,Z5470,Z1791,Z1791⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z5869 u117 117),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3635,Z6893,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R Z7322 u28 28),(R u65 Z71 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z4716 u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R Z2052 u48 48),(R Z5598 u102 102),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2878,(R Z6340 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z361 71),Z4236,(R Z7612 u99 99),(R u71 Z361 71)⟩,⟨(R u90 Z1322 90),(R Z5032 u117 117),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2236 u99 99),(R Z5687 u48 48),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3120 u122 122),Z6680,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z586 76),Z4451,Z7843,(R u76 Z586 76)⟩,⟨Z1637,Z5282,Z1637,Z1637⟩,⟨(R u126 Z2390 126),(R Z5789 u48 48),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3430,Z6826,Z3430,Z3430⟩⟩,⟨⟨Z772,Z4583,Z772,Z772⟩,⟨Z1833,Z5500,Z1833,Z1833⟩,⟨(R (R Z2662 u99 99) u116 116),Z6012,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3672,Z6928,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4056,(R Z7357 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1106,Z4960,Z1106,Z1106⟩,⟨Z2083,Z5622,Z2083,Z2083⟩,⟨Z2928,Z6428,Z2928,Z2928⟩⟩,⟨⟨(R u65 Z421 65),(R Z4344 u48 48),(R Z7647 u28 28),(R u65 Z421 65)⟩,⟨Z1372,Z5210,Z1372,Z1372⟩,⟨(R u76 Z2272 76),(R Z5709 u102 102),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6744,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z615,Z4480,Z615,Z615⟩,⟨(R u65 Z1703 65),Z5305,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2451 u127 127),Z5814,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3503,(R (R Z6849 u31 31) u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z851 65),(R Z4623 u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5526 u93 93),Z1871,Z1871⟩,⟨(R u52 (R u20 Z2679 20) 52),(R Z6065 u31 31),(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩,⟨Z3727,(R Z6975 u99 99),Z3727,Z3727⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37829 ok37829)
