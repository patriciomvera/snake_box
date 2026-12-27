import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s19488 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1026920777310076982) (lf 286739) (lf 286739)) (node (lf 16174686381) (lf 7010456383720266088468) (lf 16174686381) (lf 16174686381)) (lf 15369789635) (lf 123154631229512)) (node (node (lf 10182981059645083369476) (lf 9150611983537613340730) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1532085) (lf 7231979450987862016036) (lf 1532085) (lf 1532085)) (lf 7584153648) (lf 810733701947621404)) (node (node (lf 2214846487) (lf 1117015860944044104) (lf 2214846487) (lf 2214846487)) (lf 48933166964805) (lf 3326231) (lf 819749695013699628)) (node (node (lf 1450151) (lf 15435907174) (lf 1450151) (lf 1450151)) (lf 48933972254741) (lf 94567328710700) (lf 105565196386356))) (node (node (node (lf 106507) (lf 123157516910646) (lf 106507) (lf 106507)) (node (lf 12550824083) (lf 891813891221798932) (lf 12550824083) (lf 12550824083)) (lf 15369535652) (lf 1117009263874179083)) (node (node (lf 100066162565266) (lf 116561118134336) (lf 100066162565266) (lf 100066162565266)) (node (lf 4228341815) (lf 7305766428382346068006) (lf 4228341815) (lf 4228341815)) (lf 135255098540210) (lf 8043645193033766928412)) (node (node (lf 1318945) (lf 123158993305676) (lf 1318945) (lf 1318945)) (lf 981896882577490058) (lf 3309867) (lf 11543314476)) (node (node (lf 783720904639398026) (lf 1026943867457142880) (lf 783720904639398026) (lf 783720904639398026)) (lf 66526963769417) (lf 12080734260) (lf 8486421107193269551156))) (node (node (node (lf 918828892453707914) (lf 1035927976967716918) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7010591510958326464662) (lf 828753601236353050) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 66527500755017) (lf 1026943869671735392)) (node (node (lf 85232590957989897410068490) (lf 9150566950839874437184) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 8781541985277836836906) (lf 5033730115) (lf 5033730115)) (lf 8121139288) (lf 8486457122796149047324)) (node (node (lf 12013838499) (lf 125358553464916) (lf 12013838499) (lf 12013838499)) (lf 6375989319) (lf 3227993) (lf 9150539918246993887276)) (node (node (lf 792728653582860428) (lf 7453151215494289850380) (lf 792728653582860428) (lf 792728653582860428)) (lf 122060489244826) (lf 1008906378532012043) (lf 9150566944242804670516))) (node (node (node (lf 1543675923) (lf 1116994970222919738) (lf 1543675923) (lf 1543675923)) (node (lf 1581241) (lf 101165808025632) (lf 1581241) (lf 1581241)) (lf 7449960495) (lf 7084324429206577840156)) (node (node (lf 18143888236557) (lf 116555346772040) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 108864000032838) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 3318163) (lf 8486511165991677591580)) (node (node (lf 15369347237) (lf 1080980466318524500) (lf 15369347237) (lf 15369347237)) (lf 16107815116) (lf 864776894657298443) (lf 9150620983040286703660)) (node (node (lf 11745452199) (lf 6494019602851450667020) (lf 11745452199) (lf 11745452199)) (lf 1843297) (lf 102263910383674) (lf 8043618185729653817398)))) (node (node (node (node (lf 1597579) (lf 1116992771199664182) (lf 1597579) (lf 1597579)) (node (lf 3691421747) (lf 828750302298767380) (lf 3691421747) (lf 3691421747)) (lf 1035953273856082082) (lf 131950724382792)) (node (node (lf 117108525670547) (lf 9150666026733141884986) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581229) (lf 8781415882289246978086) (lf 1581229) (lf 1581229)) (lf 974931) (lf 7822239228152575868956)) (node (node (lf 6375596059) (lf 1117018059967332424) (lf 6375596059) (lf 6375596059)) (lf 1663051) (lf 3277083) (lf 8486322023603420708908)) (node (node (lf 1515685) (lf 16643981418) (lf 1515685) (lf 1515685)) (lf 48384216432660) (lf 1008900880973791243) (lf 864790091615698996))) (node (node (node (lf 1155211) (lf 136351656640566) (lf 1155211) (lf 1155211)) (node (lf 3557179428) (lf 5903651740395191353366) (lf 3557179428) (lf 3557179428)) (lf 61029808136231) (lf 15033524320)) (node (node (lf 1777815) (lf 954868681233039424) (lf 1777815) (lf 1777815)) (node (lf 864796144299262110) (lf 828759099868315690) (lf 864796144299262110) (lf 864796144299262110)) (lf 8121147447) (lf 10469572636)) (node (node (lf 10805829789) (lf 9150566957436944203852) (lf 10805829789) (lf 10805829789)) (lf 5167988804) (lf 3309873) (lf 1035922479140896812)) (node (node (lf 1417261) (lf 1035953265735155812) (lf 1417261) (lf 1417261)) (lf 16711885013) (lf 1035926879670681652) (lf 8265096207105371308084))) (node (node (node (lf 81605370723245044590002182) (lf 864793387868880954) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651826838) (lf 855785094605422618) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 66528037642313) (lf 125353654567012)) (node (node (lf 120407060603027) (lf 1026926275271098432) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 909828291610361904) (lf 14161584323) (lf 14161584323)) (lf 16712122552) (lf 123155772080156)) (node (node (lf 15235113123) (lf 9150566961834990714964) (lf 15235113123) (lf 15235113123)) (lf 1695943) (lf 3318163) (lf 11543593004)) (node (node (lf 4228259887) (lf 6272586616372495335436) (lf 4228259887) (lf 4228259887)) (lf 1826911) (lf 1116992772475125814) (lf 9150593965840568942644))) (node (node (node (lf 10403094675) (lf 8412670162993851039802) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 7010510435711887654948) (lf 1531963) (lf 1531963)) (lf 132507192058063) (lf 8412490002516081475612)) (node (node (lf 17594132414476) (lf 15033172040) (lf 17594132414476) (lf 17594132414476)) (node (lf 125908377247941) (lf 999917876880851032) (lf 125908377247941) (lf 125908377247941)) (lf 3162383) (lf 1026906484061798428)) (node (node (lf 10847144907794593103878) (lf 126458467762266) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6107603027) (lf 981870490002604060) (lf 819754093060210740)) (node (node (lf 16040583343) (lf 8781415867995595816972) (lf 16040583343) (lf 16040583343)) (lf 6510329888) (lf 1116994971498381370) (lf 864791188845625398)))) (node (node (node (node (lf 106663500726410) (lf 116560447045686) (lf 106663500726410) (lf 106663500726410)) (node (lf 3959873587) (lf 828753600833699860) (lf 3959873587) (lf 3959873587)) (lf 57181383442468) (lf 1117004865827602443)) (node (node (lf 954862087519248530) (lf 1008911876090298432) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1417373) (lf 882806693175001126) (lf 1417373) (lf 1417373)) (lf 679987) (lf 8486322014807327686684)) (node (node (lf 12819112095) (lf 131948912394312) (lf 12819112095) (lf 12819112095)) (lf 99740291179273090748661770) (lf 3244321) (lf 7822257251347178405932)) (node (node (lf 25841543503907) (lf 9150593986731289870426) (lf 25841543503907) (lf 25841543503907)) (lf 118761551708308) (lf 1116987274916986924) (lf 12080185396))) (node (node (node (lf 42333143932933) (lf 8855419040162426601526) (lf 42333143932933) (lf 42333143932933)) (node (lf 12148170901) (lf 999900282413105174) (lf 12148170901) (lf 12148170901)) (lf 1071983720075411622) (lf 16643981323)) (node (node (lf 14564139157) (lf 123158187999296) (lf 14564139157) (lf 14564139157)) (node (lf 35738356162593) (lf 891813892698193962) (lf 35738356162593) (lf 35738356162593)) (lf 16712130791) (lf 85769021095964)) (node (node (lf 15100813469) (lf 8486529206778466173004) (lf 15100813469) (lf 15100813469)) (lf 13758980293) (lf 3211591) (lf 8486421102795223040044)) (node (node (lf 26941055082509) (lf 1117018059967381604) (lf 26941055082509) (lf 26941055082509)) (lf 52232909840411) (lf 1116991671687872523) (lf 9150539922645040398388))) (node (node (node (lf 1433759) (lf 8486367067296275890234) (lf 1433759) (lf 1433759)) (node (lf 12953526455) (lf 8191210137324945391642) (lf 12953526455) (lf 12953526455)) (lf 60480320782378) (lf 126453166194790)) (node (node (lf 120409073868947) (lf 9150666030031676768320) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235342531) (lf 891817192172601406) (lf 15235342531) (lf 15235342531)) (lf 7449862207) (lf 131951865233436)) (node (node (lf 55528357404707) (lf 8855446078252865290324) (lf 55528357404707) (lf 55528357404707)) (lf 14966972619) (lf 3187075) (lf 981879283881033772)) (node (node (lf 7449468971) (lf 6272613637970259607564) (lf 7449468971) (lf 7449468971)) (lf 123710025195727) (lf 918836587893719098) (lf 9150611980239078457396))) (node (node (node (lf 14161240211) (lf 119859250413626) (lf 14161240211) (lf 14161240211)) (node (lf 34088820228122) (lf 7010555471708161441828) (lf 34088820228122) (lf 34088820228122)) (lf 1080995317645164718) (lf 7084360458003596869660)) (node (node (lf 88521223397517) (lf 16107044936) (lf 88521223397517) (lf 88521223397517)) (node (lf 125358554316997) (lf 7305793463174249873470) (lf 125358554316997) (lf 125358554316997)) (lf 3293455) (lf 1116978477548781596)) (node (node (lf 12282355879) (lf 126458870415456) (lf 12282355879) (lf 12282355879)) (lf 14295916739) (lf 85769020735499) (lf 8412535051706494795828)) (node (node (lf 62126769446957) (lf 101164465848332) (lf 62126769446957) (lf 62126769446957)) (lf 15101321377) (lf 12886040640) (lf 8412580088802280210486)))) (node (node (node (node (lf 4630814725) (lf 954863183674900534) (lf 4630814725) (lf 4630814725)) (node (lf 12550856883) (lf 828759098391920660) (lf 12550856883) (lf 12550856883)) (lf 15369781444) (lf 1026937272601968724)) (node (node (lf 10671546515) (lf 1116998268757803072) (lf 10671546515) (lf 10671546515)) (node (lf 4362592315) (lf 999900283486847014) (lf 4362592315) (lf 4362592315)) (lf 2023603) (lf 9150422815860589019164)) (node (node (lf 14966579355) (lf 8412670172889455689804) (lf 14966579355) (lf 14966579355)) (lf 120410416439491) (lf 3260711) (lf 105564659515436)) (node (node (lf 90068884478223274941366282) (lf 9150621008329054142554) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1777753) (lf 864790088797028363) (lf 1080962874132201524))) (node (node (node (lf 112711552966797) (lf 8486529194683838267446) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307581975) (lf 828750302701420570) (lf 34638307581975) (lf 34638307581975)) (lf 66527500755045) (lf 119856096428122)) (node (node (lf 1269787) (lf 131954281152576) (lf 1269787) (lf 1269787)) (node (lf 12953575585) (lf 7231979454286396899370) (lf 12953575585) (lf 12953575585)) (lf 2039929) (lf 8486421093999130017820)) (node (node (lf 2885984291) (lf 1117004865827848268) (lf 2885984291) (lf 2885984291)) (lf 112713499443340) (lf 3342663) (lf 8412670155297269645356)) (node (node (lf 26391299260428) (lf 1117024657037197418) (lf 26391299260428) (lf 26391299260428)) (lf 122610245066955) (lf 100064886849590) (lf 126455917625396))) (node (node (node (lf 2214731789) (lf 1008908577555415098) (lf 2214731789) (lf 2214731789)) (node (lf 16711622839) (lf 828753601639006240) (lf 16711622839) (lf 16711622839)) (lf 7584211051) (lf 136348770959466)) (node (node (lf 8043618171440365453450) (lf 14227767368) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 46734412161093) (lf 104465953521726) (lf 46734412161093) (lf 46734412161093)) (lf 7382745150) (lf 981870487788011548)) (node (node (lf 12148056227) (lf 9150611997831264501844) (lf 12148056227) (lf 12148056227)) (lf 16174932173) (lf 810733704162213916) (lf 9150593961442522431532)) (node (node (lf 11879702699) (lf 7010501415318493364236) (lf 11879702699) (lf 11879702699)) (lf 123160269373598) (lf 1026922976333217803) (lf 9150666023434607001652))) (node (node (node (lf 46732801122323) (lf 136351925076026) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550758555) (lf 972878685588357156) (lf 12550758555) (lf 12550758555)) (lf 62129856913457) (lf 8043591149838238384156)) (node (node (lf 10805813389) (lf 1035947767908483144) (lf 10805813389) (lf 10805813389)) (node (lf 12027736542807803314182) (lf 8191327250706466537534) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 3162391) (lf 7822230229749414133804)) (node (node (lf 1035927981531652258) (lf 126459138850916) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 981901281160872082) (lf 1116978478823964700) (lf 837768491569725492)) (node (node (lf 11216124835161333678096) (lf 5682272796012252938260) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 6913040483) (lf 1116998270033264704) (lf 954863182198407222))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1035927976699035702) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174817457) (lf 7453178241490100633620) (lf 16174817457) (lf 16174817457)) (lf 15369789603) (lf 125353654517832)) (node (node (lf 10537312403) (lf 8855473085556978401338) (lf 10537312403) (lf 10537312403)) (node (lf 1532077) (lf 7305766427282834440228) (lf 1532077) (lf 1532077)) (lf 16175194289) (lf 9150395794262824747036)) (node (node (lf 4228128799) (lf 1035953265466703944) (lf 4228128799) (lf 4228128799)) (lf 57729259987013) (lf 3162395) (lf 7822239236948668891180)) (node (node (lf 1515687) (lf 131956831289446) (lf 1515687) (lf 1515687)) (lf 48384216547396) (lf 954857688331354156) (lf 8043645206227906461748))) (node (node (node (lf 221195) (lf 125356540198966) (lf 221195) (lf 221195)) (node (lf 6863008549520194945170) (lf 909828289731313684) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 61029942616135) (lf 1117009265149542484)) (node (node (lf 1237141) (lf 8265096213702441074752) (lf 1237141) (lf 1237141)) (node (lf 7084410014100092207262) (lf 855775195645329446) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 2023543) (lf 8412580074508629049372)) (node (node (lf 53330676293661) (lf 125358016593996) (lf 53330676293661) (lf 53330676293661)) (lf 981897982089117834) (lf 3178801) (lf 981879282807144492)) (node (node (lf 837765199746654346) (lf 9150612004428334268512) (lf 837765199746654346) (lf 837765199746654346)) (lf 1549291054346960968) (lf 981883684142137396) (lf 918833287144243252))) (node (node (node (lf 385041) (lf 9150620988537844842550) (lf 385041) (lf 385041)) (node (lf 9076653869361651925158) (lf 828755800259641370) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 66528037642341) (lf 1035951068926492768)) (node (node (lf 87421711769747) (lf 8486511185782886891584) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033746499) (lf 8191327239711350259754) (lf 5033746499) (lf 5033746499)) (lf 8121024600) (lf 954848890023739420)) (node (node (lf 15235063971) (lf 14227947604) (lf 15235063971) (lf 15235063971)) (lf 7449731143) (lf 3277145) (lf 123156845821996)) (node (node (lf 1433647) (lf 8781316788803793485836) (lf 1433647) (lf 1433647)) (lf 122060489179290) (lf 1026920779927552054) (lf 8412724202890844700724))) (node (node (node (lf 1812111379) (lf 9150503897146556252218) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 7231979448788838760480) (lf 16711688377) (lf 16711688377)) (lf 7449927759) (lf 774704902646890524)) (node (node (lf 15944730714125) (lf 1080980466318344264) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289283) (lf 1071965575314260038) (lf 117111747289283) (lf 117111747289283)) (lf 3195149) (lf 1008892085552283676)) (node (node (lf 15369412773) (lf 1117009263874359380) (lf 15369412773) (lf 15369412773)) (lf 16107962574) (lf 85771235688476) (lf 1116987273641803820)) (node (node (lf 12819226795) (lf 828755799320117260) (lf 12819226795) (lf 12819226795)) (lf 53332690018337) (lf 1080966172666970123) (lf 8412553067204515938358)))) (node (node (node (node (lf 1335443) (lf 7822338321638029361206) (lf 1335443) (lf 1335443)) (node (lf 3959857203) (lf 7010483405318030360596) (lf 3959857203) (lf 3959857203)) (lf 1876069) (lf 136348770959432)) (node (node (lf 117110136283283) (lf 954868679756546112) (lf 117110136283283) (lf 117110136283283)) (node (lf 1581213) (lf 828759099599880230) (lf 1581213) (lf 1581213)) (lf 974899) (lf 100066027552796)) (node (node (lf 4228112407) (lf 126450951569480) (lf 4228112407) (lf 4228112407)) (lf 58829979623499) (lf 3326235) (lf 819749697295401004)) (node (node (lf 1515697) (lf 136355548954736) (lf 1515697) (lf 1515697)) (lf 117112149942421) (lf 1035922481624170540) (lf 9150449850652492824628))) (node (node (node (lf 1269899) (lf 8265123229802647207990) (lf 1269899) (lf 1269899)) (node (lf 3557179412) (lf 828747003898052630) (lf 3557179412) (lf 3557179412)) (lf 135805726941351) (lf 15301959780)) (node (node (lf 1319061) (lf 8855392024062220468288) (lf 1319061) (lf 1319061)) (node (lf 864796144030826654) (lf 7010555475006696325162) (lf 864796144030826654) (lf 864796144030826654)) (lf 974951) (lf 1008892084880998428)) (node (node (lf 12953329823) (lf 8486511192379956658252) (lf 12953329823) (lf 12953329823)) (lf 5167988748) (lf 3350935) (lf 1080958476085690412)) (node (node (lf 26941055131685) (lf 8855473108646722584676) (lf 26941055131685) (lf 26941055131685)) (lf 16711950553) (lf 98965375500340) (lf 8412670159695316156468))) (node (node (node (lf 1302667) (lf 7822284280641524072506) (lf 1302667) (lf 1302667)) (node (lf 12416639157) (lf 972878684917268506) (lf 12416639157) (lf 12416639157)) (lf 61030076604459) (lf 1080989264223535204)) (node (node (lf 120409073885339) (lf 9150611986836148224064) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235326147) (lf 101166881767472) (lf 15235326147) (lf 15235326147)) (lf 136905708208312) (lf 125354795368476)) (node (node (lf 8338730055520019054755) (lf 8412724220483030745172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1827023) (lf 3285391) (lf 131952938975276)) (node (node (lf 7449485359) (lf 828747003226963980) (lf 7449485359) (lf 7449485359)) (lf 6510338139) (lf 864793387331960843) (lf 8486529193584326639668))) (node (node (node (lf 14161191059) (lf 8486457139288823463994) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 828755800930730020) (lf 34638576050203) (lf 34638576050203)) (lf 132507192058031) (lf 8486276978811053899804)) (node (node (lf 15944663597068) (lf 15301640264) (lf 15944663597068) (lf 15944663597068)) (node (lf 116561924366530) (lf 1071975470918910040) (lf 116561924366530) (lf 116561924366530)) (lf 3211535) (lf 9150611967044938924060)) (node (node (lf 10847144912193109417990) (lf 131956025983066) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 5704933443) (lf 1026906483658555403) (lf 7822239241346715402292)) (node (node (lf 1450033) (lf 7010555458514021908492) (lf 1450033) (lf 1450033)) (lf 6510280736) (lf 105562444988480) (lf 7822284278442500816950)))) (node (node (node (node (lf 1409392645) (lf 8043735279319965663286) (lf 1409392645) (lf 1409392645)) (node (lf 12282405043) (lf 6494019607249497178132) (lf 12282405043) (lf 12282405043)) (lf 55531914428452) (lf 1117004867103031372)) (node (node (lf 10256632915856606773254) (lf 1026926274868215872) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864793395117523100) (lf 891813892429758502) (lf 864793395117523100) (lf 864793395117523100)) (lf 64877763379250) (lf 819740901202378780)) (node (node (lf 14966595743) (lf 136347495776328) (lf 14966595743) (lf 14966595743)) (lf 99740291233317385855918090) (lf 3277089) (lf 9150422824656682041388)) (node (node (lf 32438747504683) (lf 8486529214475047567450) (lf 32438747504683) (lf 32438747504683)) (lf 972894631594852500) (lf 819754097556504628) (lf 981883680853655604))) (node (node (node (lf 42334217805837) (lf 9150566945342316298294) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148056213) (lf 8191327228716233981974) (lf 12148056213) (lf 12148056213)) (lf 1108012517094375590) (lf 16644137080)) (node (node (lf 1777825) (lf 125357211287616) (lf 1777825) (lf 1777825)) (node (lf 4362584112) (lf 909828291207708714) (lf 4362584112) (lf 4362584112)) (lf 16712130743) (lf 1080949679992668188)) (node (node (lf 15101075617) (lf 1026932872340865100) (lf 15101075617) (lf 15101075617)) (lf 13758980237) (lf 3227975) (lf 9150503889449974857772)) (node (node (lf 26391299309604) (lf 9150666049822886068324) (lf 26391299309604) (lf 26391299309604)) (lf 50033349713947) (lf 1116991672963498036) (lf 119858847760436))) (node (node (node (lf 1695903) (lf 9150449853951027707962) (lf 1695903) (lf 1695903)) (node (lf 12953526455) (lf 8191327230915257237530) (lf 12953526455) (lf 12953526455)) (lf 58830449360938) (lf 1080990363735162982)) (node (node (lf 6862900449933387776138) (lf 1026932871938015304) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161633475) (lf 909831590682116158) (lf 14161633475) (lf 14161633475)) (lf 7919747166) (lf 136349911810076)) (node (node (lf 55528894341157) (lf 9150593983432754987092) (lf 55528894341157) (lf 55528894341157)) (lf 14966972615) (lf 3219847) (lf 9150566939844758159404)) (node (node (lf 4228243495) (lf 828750301761896460) (lf 4228243495) (lf 4228243495)) (lf 123710025195679) (lf 12482723851) (lf 8855473082258443518004))) (node (node (node (lf 7748434236364146507923) (lf 123157785346106) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32438948806682) (lf 8781442902787499622436) (lf 32438948806682) (lf 32438948806682)) (lf 131957436039342) (lf 810733699665920028)) (node (node (lf 10805813403) (lf 16643981384) (lf 10805813403) (lf 10805813403)) (node (lf 1630279) (lf 7969876249829001691198) (lf 1630279) (lf 1630279)) (lf 3178773) (lf 9150666010240467468316)) (node (node (lf 15503581351) (lf 15033253984) (lf 15503581351) (lf 15503581351)) (lf 14295916691) (lf 85771235967004) (lf 8486322028001467220020)) (node (node (lf 62126769446929) (lf 7231979437793722482700) (lf 62126769446929) (lf 62126769446929)) (lf 15101272225) (lf 1035933476740448320) (lf 8486367065097252634678)))) (node (node (node (node (lf 188423) (lf 8855392018564662329398) (lf 188423) (lf 188423)) (node (lf 12282388643) (lf 7453277320681902964756) (lf 12282388643) (lf 12282388643)) (lf 15369781412) (lf 1035944471856726100)) (node (node (lf 12282159251) (lf 112163071557696) (lf 12282159251) (lf 12282159251)) (node (lf 35738356211759) (lf 101166210678822) (lf 35738356211759) (lf 35738356211759)) (lf 1859795) (lf 864776895194464284)) (node (node (lf 12819095703) (lf 8486457149184428113996) (lf 12819095703) (lf 12819095703)) (lf 8043708269824413548682) (lf 3309863) (lf 864785693569187884)) (node (node (lf 102815948431523) (lf 1117012562409242714) (lf 102815948431523) (lf 102815948431523)) (lf 53332287332425) (lf 864790093830291508) (lf 1116991671688036404))) (node (node (node (lf 94568470126730) (lf 1026920777712959542) (lf 94568470126730) (lf 94568470126730)) (node (lf 531458844581576742) (lf 7010483408616565243930) (lf 531458844581576742) (lf 531458844581576742)) (lf 57731273498697) (lf 1080983766665396314)) (node (node (lf 50031738724379) (lf 136352327729216) (lf 50031738724379) (lf 50031738724379)) (node (lf 869299194036617376) (lf 7969849217236121141290) (lf 869299194036617376) (lf 869299194036617376)) (lf 66528440295513) (lf 9150503880653881835548)) (node (node (lf 2886000675) (lf 9150666036628746534988) (lf 2886000675) (lf 2886000675)) (lf 5302214727) (lf 3195211) (lf 8486457131592242069548)) (node (node (lf 97318390292621) (lf 6272559594774731063308) (lf 97318390292621) (lf 97318390292621)) (lf 122610245066907) (lf 954863185889493046) (lf 12080463924))) (node (node (node (lf 3288473613) (lf 1026922976333332538) (lf 3288473613) (lf 3288473613)) (node (lf 16711622839) (lf 828755800662294560) (lf 16711622839) (lf 16711622839)) (lf 7584211047) (lf 1117024658312331376)) (node (node (lf 8043618172539877081226) (lf 1008922871206674504) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55530505183301) (lf 1071961177267748926) (lf 55530505183301) (lf 55530505183301)) (lf 3195139) (lf 8855419025868775440412)) (node (node (lf 15369281699) (lf 1035944469642133588) (lf 15369281699) (lf 15369281699)) (lf 16175079631) (lf 819740897712504843) (lf 8486529189186280128556)) (node (node (lf 11879702695) (lf 7231862344203410636812) (lf 11879702695) (lf 11879702695)) (lf 1008928926708908190) (lf 1026922978950807610) (lf 837769591081353270))) (node (node (node (lf 46732801187861) (lf 9150566947541339553850) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 999900283352629284) (lf 105015911211163) (lf 105015911211163)) (lf 7584202856) (lf 8264952078723155656732)) (node (node (lf 10537312397) (lf 1026943867054456904) (lf 10537312397) (lf 10537312397)) (node (lf 13826056386) (lf 8781623061066245931070) (lf 13826056386) (lf 13826056386)) (lf 3211543) (lf 8412526040109193527340)) (node (node (lf 11879637157) (lf 15301689444) (lf 11879637157) (lf 11879637157)) (lf 1744981) (lf 810742500255236140) (lf 9150422829054728552500)) (node (node (lf 16174686383) (lf 6125012668180596998164) (lf 16174686383) (lf 16174686383)) (lf 7181475939) (lf 116553870278663) (lf 12214403126))))) (node (node (node (node (node (lf 1204363) (lf 100062672257078) (lf 1204363) (lf 1204363)) (node (lf 1080969475564880044) (lf 8781343814799604269076) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 15504007363) (lf 126453166161992)) (node (node (lf 12147925139) (lf 9150620990736868098106) (lf 12147925139) (lf 12147925139)) (node (lf 1532061) (lf 828755801064947750) (lf 1532061) (lf 1532061)) (lf 16175186096) (lf 6863008536317934354460)) (node (node (lf 6375612447) (lf 125351439925320) (lf 6375612447) (lf 6375612447)) (lf 57730333745223) (lf 3195163) (lf 100067101294636)) (node (node (lf 12416589989) (lf 136354877866086) (lf 12416589989) (lf 12416589989)) (lf 48384216547348) (lf 11543863340) (lf 8412580087702768582708))) (node (node (node (lf 352267) (lf 126456051843126) (lf 352267) (lf 352267)) (node (lf 1482805) (lf 101165002719252) (lf 1482805) (lf 1482805)) (lf 61029942616103) (lf 14630469643)) (node (node (lf 1319063) (lf 8412670166292385923136) (lf 1319063) (lf 1319063)) (node (lf 864796144299327662) (lf 8781505954281794551846) (lf 864796144299327662) (lf 864796144299327662)) (lf 991351) (lf 9150449837458353291292)) (node (node (lf 10625612834976808796176) (lf 131955086458956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1679437) (lf 3211569) (lf 1008900880974020652)) (node (node (lf 837764100167843978) (lf 9150621011627589025888) (lf 837764100167843978) (lf 837764100167843978)) (lf 136904298930389) (lf 1026919677798285323) (lf 9150503893848021368884))) (node (node (node (lf 647185) (lf 1116992771199942710) (lf 647185) (lf 647185)) (node (lf 9076653869361651925142) (lf 7010528444612839030810) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 62129454227529) (lf 1117015862219309152)) (node (node (lf 120407194837147) (lf 1008911876761583680) (lf 120407194837147) (lf 120407194837147)) (node (lf 13356277955) (lf 1071950177185366058) (lf 13356277955) (lf 13356277955)) (lf 136905775325369) (lf 9150539909450900865052)) (node (node (lf 11476983971) (lf 131955623329876) (lf 11476983971) (lf 11476983971)) (lf 7449862223) (lf 3211615) (lf 125355869110316)) (node (node (lf 3288719403) (lf 5682272791614206427148) (lf 3288719403) (lf 3288719403)) (lf 120410617757850) (lf 1035927979182309430) (lf 8486511179185817124916))) (node (node (node (lf 5570207763) (lf 116560715481146) (lf 5570207763) (lf 5570207763)) (node (lf 16711688377) (lf 8191210140623480274976) (lf 16711688377) (lf 16711688377)) (lf 7449927727) (lf 7527046286976412385308)) (node (node (lf 18143888187405) (lf 1117009263874179144) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311491) (lf 972888582535184458) (lf 125907840311491) (lf 125907840311491)) (lf 3244301) (lf 9150593952646429409308)) (node (node (lf 1026919682631049378) (lf 9150666041026793046100) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 16107962572) (lf 954848892238331932) (lf 9150666019036560490540)) (node (node (lf 16040452267) (lf 7010528436916257636364) (lf 16040452267) (lf 16040452267)) (lf 6510329944) (lf 1080966174479351866) (lf 8486340043499488362550)))) (node (node (node (node (lf 1597587) (lf 8486421108292781178934) (lf 1597587) (lf 1597587)) (node (lf 3557187619) (lf 7453205263087864905748) (lf 3557187619) (lf 3557187619)) (lf 57731139018789) (lf 13691347020)) (node (node (lf 14295474325) (lf 12885491776) (lf 14295474325) (lf 14295474325)) (node (lf 1482925) (lf 8781442903887011250214) (lf 1482925) (lf 1482925)) (lf 811091) (lf 8043600157037493141532)) (node (node (lf 6375596055) (lf 1080990361923141704) (lf 6375596055) (lf 6375596055)) (lf 58829979607107) (lf 3178785) (lf 9150404810258172526636)) (node (node (lf 101166882275492) (lf 8412724223781565628506) (lf 101166882275492) (lf 101166882275492)) (lf 119311307415701) (lf 94567328989228) (lf 918833285130944564))) (node (node (node (lf 1400971) (lf 8412697182392592056374) (lf 1400971) (lf 1400971)) (node (lf 29140413874196) (lf 828753600967917590) (lf 29140413874196) (lf 29140413874196)) (lf 1108016365720846534) (lf 15435874315)) (node (node (lf 1515669) (lf 9150539929242110165056) (lf 1515669) (lf 1515669)) (node (lf 860289795624386718) (lf 8781442906086034505770) (lf 860289795624386718) (lf 860289795624386718)) (lf 974903) (lf 1026906483658915868)) (node (node (lf 15100813471) (lf 1008918473831350348) (lf 15100813471) (lf 15100813471)) (lf 42336164282380) (lf 3227973) (lf 1116987273641525292)) (node (node (lf 26941055131661) (lf 9150621013826612281444) (lf 26941055131661) (lf 26941055131661)) (lf 136354476007636) (lf 1080962875944468532) (lf 8486457135990288580660))) (node (node (node (lf 1433739) (lf 105565599039546) (lf 1433739) (lf 1433739)) (node (lf 12416639157) (lf 999900282681540634) (lf 12416639157) (lf 12416639157)) (lf 60480320979018) (lf 1117018059967332363)) (node (node (lf 120407194820755) (lf 9150620994035402981440) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624729795) (lf 8781541988576371720240) (lf 13624729795) (lf 13624729795)) (lf 136905708208312) (lf 126454307012636)) (node (node (lf 1351717) (lf 8486511196778003169364) (lf 1351717) (lf 1351717)) (lf 1958095) (lf 3309935) (lf 136350985551916)) (node (node (lf 3154468903) (lf 7010456379322219577356) (lf 3154468903) (lf 3154468903)) (lf 6510338127) (lf 864793392365174842) (lf 1026919678201331764))) (node (node (node (lf 10403111059) (lf 8855392020763685584954) (lf 10403111059) (lf 10403111059)) (node (lf 34088820293674) (lf 7010528450110397169700) (lf 34088820293674) (lf 34088820293674)) (lf 131957436235982) (lf 774704904928591900)) (node (node (lf 17594132365324) (lf 15435874376) (lf 17594132365324) (lf 17594132365324)) (node (lf 125358017388738) (lf 122058139566174) (lf 125358017388738) (lf 125358017388738)) (lf 3244303) (lf 1035913683316555804)) (node (node (lf 12282290339) (lf 136354072559706) (lf 12282290339) (lf 12282290339)) (lf 5704933395) (lf 1026906486276390940) (lf 8043600170231632674868)) (node (node (lf 35737416622125) (lf 8781442889593360089100) (lf 35737416622125) (lf 35737416622125)) (lf 15101321433) (lf 954868679756480523) (lf 105565330604086)))) (node (node (node (node (lf 2483200005) (lf 8265096208204882935862) (lf 2483200005) (lf 2483200005)) (node (lf 12148170915) (lf 828755799856988180) (lf 12148170915) (lf 12148170915)) (lf 57181383196708) (lf 14227767307)) (node (node (lf 1252017190627065862) (lf 1035933474257174592) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1564735) (lf 909828290939273254) (lf 1564735) (lf 1564735)) (lf 2023651) (lf 9150404801462079504412)) (node (node (lf 10671579287) (lf 1117024657037197384) (lf 10671579287) (lf 10671579287)) (lf 120410416455883) (lf 3227941) (lf 864785691287486508)) (node (node (lf 58827831877675) (lf 1026940568922259546) (lf 58827831877675) (lf 58827831877675)) (lf 117112082825364) (lf 837768490630152203) (lf 1008905279020531764))) (node (node (node (lf 80999653353768227677749252) (lf 8412724203990356328502) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 828761849185206420) (lf 6125039693076896153626) (lf 828761849185206420) (lf 828761849185206420)) (lf 1108016365720617126) (lf 1026940571136852058)) (node (node (lf 1777849) (lf 126456722931776) (lf 1777849) (lf 1777849)) (node (lf 4362584096) (lf 972878685991010346) (lf 4362584096) (lf 4362584096)) (lf 16577781943) (lf 1116978477548503068)) (node (node (lf 1008911880453079196) (lf 9150611993433217990732) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 112713566560397) (lf 3260743) (lf 116559775957036)) (node (node (lf 26391299309580) (lf 1117019159479009382) (lf 26391299309580) (lf 26391299309580)) (lf 51683154083914) (lf 837769595577647158) (lf 123157382692916))) (node (node (node (lf 1695919) (lf 954865381221662778) (lf 1695919) (lf 1695919)) (node (lf 136902151184567) (lf 1071941381092343834) (lf 136902151184567) (lf 136902151184567)) (lf 1957999) (lf 1117019160754192486)) (node (node (lf 8043492070650799079562) (lf 1035940071326974024) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 972881985465417790) (lf 15235375299) (lf 15235375299)) (lf 7919747134) (lf 8265123215508996046876)) (node (node (lf 10773132750418740527108) (lf 8486529211176512684116) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 16040714439) (lf 774704900767711243) (lf 8486511174787770613804)) (node (node (lf 7449468967) (lf 7010483400919983849484) (lf 7449468967) (lf 7449468967)) (lf 123160269373646) (lf 12483387450) (lf 9150620987438333214772))) (node (node (node (lf 1220629) (lf 125356808634426) (lf 1220629) (lf 1220629)) (node (lf 12819325099) (lf 855785095276511268) (lf 12819325099) (lf 12819325099)) (lf 131407076245678) (lf 7527082315773431414812)) (node (node (lf 10537361557) (lf 1008926169741606984) (lf 10537361557) (lf 10537361557)) (node (lf 12027628456416746422278) (lf 891817186803892286) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 3195157) (lf 6715425585324827770924)) (node (node (lf 15503646887) (lf 131956428636256) (lf 15503646887) (lf 15503646887)) (lf 14698569923) (lf 1080949681804935196) (lf 8855256909476329340980)) (node (node (lf 11215908654132681342992) (lf 8191210129628363997196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 123709958062240) (lf 105560230330379) (lf 9150449851752004452406)))) (node (node (node (node (lf 319495) (lf 9150539923744552026166) (lf 319495) (lf 319495)) (node (lf 12282388627) (lf 8781442893991406600212) (lf 12282388627) (lf 12282388627)) (lf 125909249589412) (lf 116557561544788)) (node (node (lf 12282224791) (lf 918839884214009920) (lf 12282224791) (lf 12282224791)) (node (lf 4362592311) (lf 1071957877524906022) (lf 4362592311) (lf 4362592311)) (lf 1859763) (lf 7822284264148849655836)) (node (node (lf 14966579351) (lf 954875278302806092) (lf 14966579351) (lf 14966579351)) (lf 927853687049044106) (lf 3195179) (lf 9150449846254446313516)) (node (node (lf 102816082649251) (lf 9150666044325327929434) (lf 102816082649251) (lf 102816082649251)) (lf 66526963769429) (lf 98965375221812) (lf 7822338320538517733428))) (node (node (node (lf 112160656171146) (lf 8855464076158700388406) (lf 112160656171146) (lf 112160656171146)) (node (lf 531458844581576726) (lf 7453205266386399789082) (lf 531458844581576726) (lf 531458844581576726)) (lf 66528037642343) (lf 1117012563684425818)) (node (node (lf 85231410240267290920763402) (lf 8265123235300205346880) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 8781505956480817807402) (lf 1597507) (lf 1597507)) (lf 66528373178456) (lf 116558702215196)) (node (node (lf 11208532131) (lf 119860995244116) (lf 11208532131) (lf 11208532131)) (lf 6375989323) (lf 3342667) (lf 954857686116761644)) (node (node (lf 11611234469) (lf 828743704692031500) (lf 11611234469) (lf 11611234469)) (lf 122610245001371) (lf 12214951990) (lf 136351522422836))) (node (node (node (lf 3288604689) (lf 1035930175722291258) (lf 3288604689) (lf 3288604689)) (node (lf 1515701) (lf 891813892027105312) (lf 1515701) (lf 1515701)) (lf 7449960551) (lf 6641602571436743295004)) (node (node (lf 1286173) (lf 1026937269984591944) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 972886383511928902) (lf 55531042054213) (lf 55531042054213)) (lf 3260675) (lf 9150566931048665137180)) (node (node (lf 125905692565667) (lf 8855473099850629562452) (lf 125905692565667) (lf 125905692565667)) (lf 16175079629) (lf 837755296490422283) (lf 8855464070661142249516)) (node (node (lf 12819243183) (lf 7453223273088327909388) (lf 12819243183) (lf 12819243183)) (lf 123160269275294) (lf 1035930178205564986) (lf 7822257256844736544822))) (node (node (node (lf 10182836931262867980292) (lf 9150593969139103825978) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 855786745484361882) (lf 101166076461092) (lf 855786745484361882) (lf 855786745484361882)) (lf 62129789796400) (lf 8412526031313100505116)) (node (node (lf 720662262378037388) (lf 1035951066443415624) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 126457663250626) (lf 1071961172301643838) (lf 126457663250626) (lf 126457663250626)) (lf 3227927) (lf 810742498040643628)) (node (node (lf 12416508069) (lf 131956697071716) (lf 12416508069) (lf 12416508069)) (lf 48933972369429) (lf 837764098019508268) (lf 864790089333997620)) (node (node (lf 132504104607919) (lf 6272586620770541846548) (lf 132504104607919) (lf 132504104607919)) (lf 7181492323) (lf 116557561364552) (lf 981884780365283382))))) (node (node (node (node (node (lf 1335435) (lf 1080963973643829302) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 6272613642368306118676) (lf 1466419) (lf 1466419)) (lf 15504007331) (lf 9329000520)) (node (node (lf 14295408787) (lf 1116994970223198266) (lf 14295408787) (lf 14295408787)) (node (lf 1581237) (lf 7453250308979743342630) (lf 1581237) (lf 1581237)) (lf 974947) (lf 819740898920677404)) (node (node (lf 2080595991) (lf 1080989262411497544) (lf 2080595991) (lf 2080595991)) (lf 57730333745221) (lf 3244315) (lf 8043600165833586163756)) (node (node (lf 1450149) (lf 16107044970) (lf 1450149) (lf 1450149)) (lf 46734747664404) (lf 981879286095626284) (lf 8486367063997741006900))) (node (node (node (lf 614411) (lf 131953610063926) (lf 614411) (lf 614411)) (node (lf 29140480991253) (lf 8191210134026410508308) (lf 29140480991253) (lf 29140480991253)) (lf 57731273252903) (lf 14630871130)) (node (node (lf 12416458903) (lf 8486457142587358347328) (lf 12416458903) (lf 12416458903)) (node (lf 864796144299327646) (lf 8191327237512327004198) (lf 864796144299327646) (lf 864796144299327646)) (lf 8121147495) (lf 954848888547246108)) (node (node (lf 10625756950164884652048) (lf 136353133035596) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 42336231399437) (lf 3260721) (lf 1026915279751938092)) (node (node (lf 837765199679471754) (lf 1117015860944126048) (lf 837765199679471754) (lf 837765199679471754)) (lf 15101272277) (lf 1026919680415924276) (lf 116560312827956))) (node (node (node (lf 647199) (lf 9150666024534118629430) (lf 647199) (lf 647199)) (node (lf 9076626847213796245654) (lf 828759098794573850) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 66527500738633) (lf 1035953267949748324)) (node (node (lf 102814874558611) (lf 9150593972437638709312) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624713411) (lf 891813893100847152) (lf 13624713411) (lf 13624713411)) (lf 16712122584) (lf 119857237147676)) (node (node (lf 12013887651) (lf 136353669906516) (lf 12013887651) (lf 12013887651)) (lf 1695947) (lf 3277151) (lf 126455380754476)) (node (node (lf 3288719399) (lf 6125012663782550487052) (lf 3288719399) (lf 3288719399)) (lf 999919527894007962) (lf 100064887128118) (lf 1008905279691817012))) (node (node (node (lf 1812127763) (lf 8265096210403906191418) (lf 1812127763) (lf 1812127763)) (node (lf 2039993) (lf 828753601907441700) (lf 2039993) (lf 2039993)) (lf 110620845065368920025317422) (lf 7822194192156302082076)) (node (node (lf 17594132414484) (lf 14630469704) (lf 17594132414484) (lf 17594132414484)) (node (lf 125908377182403) (lf 111063023288394) (lf 125908377182403) (lf 125908377182403)) (lf 3260685) (lf 8486529180390187106332)) (node (node (lf 1368103) (lf 125358956118106) (lf 1368103) (lf 1368103)) (lf 1728595) (lf 10470121500) (lf 6863008549512073887796)) (node (node (lf 16040452263) (lf 7453250294686092181516) (lf 16040452263) (lf 16040452263)) (lf 53332622901280) (lf 1116994970222804999) (lf 9150422830154240180278)))) (node (node (node (node (lf 1597603) (lf 9150503894947532996662) (lf 1597603) (lf 1597603)) (node (lf 3557187603) (lf 8781370836397368541204) (lf 3557187603) (lf 3557187603)) (lf 57181383442500) (lf 981896878281670732)) (node (node (lf 14295670933) (lf 981890277923422272) (lf 14295670933) (lf 14295670933)) (node (lf 1482909) (lf 855785095410728998) (lf 1482909) (lf 1482909)) (lf 811059) (lf 8412535038512355262492)) (node (node (lf 10805829787) (lf 1117019159478976584) (lf 10805829787) (lf 10805829787)) (lf 99739700883462732043010058) (lf 3211553) (lf 837764093523214380)) (node (node (lf 1400875) (lf 8855446081551400173658) (lf 1400875) (lf 1400875)) (lf 118761551708356) (lf 1116987273641295883) (lf 954862082686779444))) (node (node (node (lf 1663115) (lf 8486484158687564480566) (lf 1663115) (lf 1663115)) (node (lf 3557064724) (lf 909828289865531414) (lf 3557064724) (lf 3557064724)) (lf 1108016365720846502) (lf 1138794)) (node (node (lf 1777813) (lf 119859653066816) (lf 1777813) (lf 1777813)) (node (lf 1581121) (lf 855785095679164458) (lf 1581121) (lf 1581121)) (lf 7986798647) (lf 1035913683047874588)) (node (node (lf 12953329821) (lf 9150593979034708475980) (lf 12953329821) (lf 12953329821)) (lf 5167939596) (lf 3162439) (lf 8412634126500250615852)) (node (node (lf 24741897609229) (lf 1080989262411546724) (lf 24741897609229) (lf 24741897609229)) (lf 1794139) (lf 1116991671687872519) (lf 954862084163272756))) (node (node (node (lf 1695883) (lf 8412580091001303466042) (lf 1695883) (lf 1695883)) (node (lf 136901614297269) (lf 7231979445490303877146) (lf 136901614297269) (lf 136901614297269)) (lf 60480320978986) (lf 1117018061242564708)) (node (node (lf 120409073901723) (lf 1116998268758081600) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161600707) (lf 882809992917844030) (lf 14161600707) (lf 14161600707)) (lf 16711876792) (lf 10469851164)) (node (node (lf 29140078338083) (lf 1008922871877861460) (lf 29140078338083) (lf 29140078338083)) (lf 13893198023) (lf 3252619) (lf 8486484153190006341676)) (node (node (lf 4228243499) (lf 7453178237092054122508) (lf 4228243499) (lf 4228243499)) (lf 12913153249393756454942) (lf 102263910105146) (lf 8855464075059188760628))) (node (node (node (lf 14161207443) (lf 9150539925943575281722) (lf 14161207443) (lf 14161207443)) (node (lf 34088820293658) (lf 8781415881189735350308) (lf 34088820293658) (lf 34088820293658)) (lf 131957436235950) (lf 9150359765465805717532)) (node (node (lf 88521223397525) (lf 868424) (lf 88521223397525) (lf 88521223397525)) (node (lf 125358554259650) (lf 130854232637544) (lf 125358554259650) (lf 125358554259650)) (lf 3260687) (lf 9150620974244193681436)) (node (node (lf 15503515811) (lf 125359358771296) (lf 15503515811) (lf 15503515811)) (lf 14698586323) (lf 1035913685531148316) (lf 8264961099116549947444)) (node (node (lf 35737416605713) (lf 909828289194442764) (lf 35737416605713) (lf 35737416605713)) (lf 123710025179297) (lf 12885426187) (lf 8043645207327418089526)))) (node (node (node (node (lf 4630683653) (lf 8486457137089800208438) (lf 4630683653) (lf 4630683653)) (node (lf 12148170899) (lf 7231889370199221420052) (lf 12148170899) (lf 12148170899)) (lf 125909316706469) (lf 14228217940)) (node (node (lf 1252030384766599174) (lf 1080969471201968192) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 35738356244535) (lf 972878685722574886) (lf 35738356244535) (lf 35738356244535)) (lf 2023635) (lf 837755297430192156)) (node (node (lf 12819095707) (lf 116561923440716) (lf 12819095707) (lf 12819095707)) (lf 120410282221763) (lf 3211559) (lf 7822284272944942678060)) (node (node (lf 90067113590792198824411146) (lf 9150612001129799385178) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 118761551593620) (lf 837768496066019380) (lf 1035926877187407924))) (node (node (node (lf 81000833945388945089052676) (lf 9150593966940080570422) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 6272613645666841002010) (lf 1499191) (lf 1499191)) (lf 62129454243941) (lf 1035947770391609434)) (node (node (lf 972878685320429716) (lf 12885770304) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4362469408) (lf 101166479114282) (lf 4362469408) (lf 4362469408)) (lf 136356019617974) (lf 8412634117704157593628)) (node (node (lf 2617548835) (lf 9150621000632472748108) (lf 2617548835) (lf 2617548835)) (lf 13758931085) (lf 3293511) (lf 8265096202707324796972)) (node (node (lf 24741830492172) (lf 9150666050922397696102) (lf 24741830492172) (lf 24741830492172)) (lf 50033282596890) (lf 864791193341919286) (lf 125356405981236))) (node (node (node (lf 113261375897738) (lf 12482838586) (lf 113261375897738) (lf 113261375897738)) (node (lf 1515703) (lf 8191093047033168429088) (lf 1515703) (lf 1515703)) (lf 62129856929895) (lf 131950724382826)) (node (node (lf 8043618172539944263818) (lf 1117004865827602504) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1613893) (lf 999903583229689918) (lf 1613893) (lf 1613893)) (lf 7919616062) (lf 8412697168098940895260)) (node (node (lf 11611185315) (lf 1026937270387376212) (lf 11611185315) (lf 11611185315)) (lf 16040845519) (lf 810733698323546123) (lf 1008900881645305900)) (node (node (lf 7449600047) (lf 7453205258689818394636) (lf 7449600047) (lf 7449600047)) (lf 1008928926708908190) (lf 981886982677020730) (lf 1116991671688314932))) (node (node (node (lf 29139004465171) (lf 126456320278586) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824091) (lf 909828290805055524) (lf 12550824091) (lf 12550824091)) (lf 1974385) (lf 7822230220953321111580)) (node (node (lf 10537361549) (lf 1026940568519524424) (lf 10537361549) (lf 10537361549)) (node (lf 98531217785703672605851654) (lf 8781541996272953114686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3227925) (lf 810742495758942252)) (node (node (lf 127005875298467) (lf 136354475212896) (lf 127005875298467) (lf 127005875298467)) (lf 14698569875) (lf 1116978477548142603) (lf 9150404814656219037748)) (node (node (lf 11216124826914795126800) (lf 909804097522712588) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1859683) (lf 105562445267008) (lf 918834384642572342)))) (node (node (node (node (lf 581639) (lf 119858981978166) (lf 581639) (lf 581639)) (node (lf 12550824099) (lf 855785094202769428) (lf 12550824099) (lf 12550824099)) (lf 125909249589412) (lf 1080980468130512980)) (node (node (lf 100615985488019) (lf 9150503900445091135552) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592303) (lf 7231979452087373643814) (lf 4362592303) (lf 4362592303)) (lf 1728691) (lf 105563585773596)) (node (node (lf 14966841503) (lf 9150539935839179931724) (lf 14966841503) (lf 14966841503)) (lf 981897982156300426) (lf 3244331) (lf 954857684640268332)) (node (node (lf 6862972516324592599178) (lf 8486529217773582450784) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 66526426865737) (lf 918833289358835764) (lf 8412634130898297126964))) (node (node (node (lf 112161729912970) (lf 9150611981338590085174) (lf 112161729912970) (lf 112161729912970)) (node (lf 531454995955236886) (lf 828752501724708890) (lf 531454995955236886) (lf 531454995955236886)) (lf 62129454243913) (lf 1026943867054456843)) (node (node (lf 85232590831888008332066826) (lf 8412697187890150195264) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 7453376411968333201450) (lf 4765294659) (lf 4765294659)) (lf 8121139304) (lf 8412670146501176623132)) (node (node (lf 11476967587) (lf 123159530176596) (lf 11476967587) (lf 11476967587)) (lf 7449731147) (lf 3178841) (lf 8855392013067104190508)) (node (node (lf 11611185293) (lf 7010429357724455305228) (lf 11611185293) (lf 11611185293)) (lf 122060489244874) (lf 981884783653765174) (lf 8265123228703135580212))) (node (node (node (lf 1204243) (lf 1080966172667084858) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 999900283084193824) (lf 16711622837) (lf 16711622837)) (lf 7449960527) (lf 6715389547731715719196)) (node (node (lf 18143888236565) (lf 1035944469373550664) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 999907981276201030) (lf 55531042086981) (lf 55531042086981)) (lf 3293443) (lf 8412724189696705167388)) (node (node (lf 125906229436579) (lf 9150621005030519259220) (lf 125906229436579) (lf 125906229436579)) (lf 15034073292) (lf 837755301926486044) (lf 9150611975841031946284)) (node (node (lf 16040468655) (lf 828753600296828940) (lf 16040468655) (lf 16040468655)) (lf 122610177917086) (lf 102261695397899) (lf 102266795671606))) (node (node (node (lf 10182981046450943836164) (lf 8855464078357723643962) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581243) (lf 1071957877390688292) (lf 1581243) (lf 1581243)) (lf 7584202800) (lf 8486313007608072929308)) (node (node (lf 2214846491) (lf 123152416637000) (lf 2214846491) (lf 2214846491)) (node (lf 15436726471) (lf 1071964470836527172) (lf 15436726471) (lf 15436726471)) (lf 3277079) (lf 9150395803058917769260)) (node (node (lf 1368229) (lf 136354743648356) (lf 1368229) (lf 1368229)) (lf 46734814781461) (lf 864785695783780396) (lf 7822284277342989189172)) (node (node (lf 12953460909) (lf 828747003763834900) (lf 12953460909) (lf 12953460909)) (lf 15504023779) (lf 119856096297032) (lf 1008906378532159542))))))
set_option maxRecDepth 524288 in
private def p19488 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x282e15085be93ab084461049cd805200ac4dfc9cd137e282c07189d4939b273451d4c21817609ba60fc3c9183b0a642664c1b852e0ad2500c005009602824e6ca0101ca27324dfc0df01c226fa60cc45d1679305e0ca826c982b051c0a484a094c700fc148803c949f298c0708a4e837706ec01f4c138222015a608c11300ad303e4f880131449303622384431219241e21e84410872241a50ec3fb0825286e0f882b29427286c50e844b1425302e1d8830e8a9f005c2a74c09805a078c02b4529803614a20cbc139035e065a603c405180b12d42504c038686108c17b45258a4a07da600c11500da02825ffc033065d2ff624384d297f7065422c8abc97f30eac2674bf787f210425fac263099d2fce25984c897e301a40694bef88b213525f6c49b08312fae16b838897d3128c26a4be786de0e3a5f2c153036d2f8e247841297c3131c24a841a97bf0dbc1c84bdd86de0e525edc29904e12f6622a84d297af058c11a4bd5840612125e9c39d09812f462528bb4979f0f242694bcd84120a7411e42c98936106416482ea9797056c0084bc9842608d25e3c2e9083d2f1622c845097870b5c1c74bc1880600425dfc4a509812ef61c2848909812eee201840100212ee61b783be976f098415d4bb5873213025d9c08d07212ec603d80ea975f082c1394bad804600845d5c12301d12d7e1fd8452876f0da41db427b83c609ec5af433f804e0cfc2744ba981ca00d25d3c34d08e12e9608a806d01a52e3e01a8b8f024d2e8e2508141002210040b240ef80d2043c07780d281af034c06b8071077d2e861a583dc85a30b4416784a08a7b14f45694b9f8a2a0baa28cc495099113e627c8518973b0a141544b9b80aa0d7a5ccc3f102692e5e0ee8b95823e2d125c9c11f16412e4615f82f493af046c4eb4b8f89c6143a590c1e916410bfe1a982fe971b13dc2724b8b858a0d4c17d4b8386922e0a5c4c095164e13725c3c34906bd2e16105826c97070b1417d4b41858a0baa599c00f05d9154e108826e8aa313a428c454f870201fa0dfc14102c903e60df80f90075147e19b803e8a2b0b2c16484a084930824114415582aa145428f424184821264124451b8a360bda2a6c01d168107e60e481f88a972c0c45d454982022e0a0ccc025033102fe01180be8183008c06042f9803e0be217bc01f05ed00d601080348623009c18842f5803e0bd20b5c01d02d5025600d8094812f006c04b40938036024a187c027061d0c4e0138312806f008401b45418a9e150228ac54f0a2913de2a784f689d3154427445478a9215322a1c54b0a8d144e2a5854289bf152c28944db8aa6136a001c4df0005137626e800289b7136c00140bd81fe02f2598c02d16652c960168b30837b00b40de431b805e0c6a01fc029007d0c76017831c864300bc19041a7805a069a0cfc02d033d068601681a0834700b40d141a5805a069201ec029007901060148040961b00ac58640d580560352069c02b01a5036601580d8945f12c42634a0d859a2c924ebc1e916b102f6011806301be02f24e0c9d701c2037c4e049d793ae038c50641f58392017415881f487df0fbc08983dc8a7b2a5411c8a2e8a5714ac29e45038aa2140a5c1c06101252e06034801096ff082c2494b13805a2c4a277c1e508e90ece1d9849282d300740b4404989de01225b6c01d16d92df60fd805696f70ac40924b79869a11ca5bbc5310a77154c29d4b75805a076402b431f805e0c7a294c0490a520252191c02f0645076e0ed805696e70d2c1ef4b7186960fb41ed44e989d201225a0cb4102d11f7e14e87de83f30ac40fc4b6d80ce041c012826b047202f45b684fd0a0d14862a4852096df01541b1452d8a9e14b229cc52b0a7113ae275804896db019c0494b6b83ba0aa20cbc025032d2da614c82b289e313c40244b67841608aa5b2c17116c7095c1214b61853a0aca5afc11705592d7610882a104dd2d6e105826e96b30d3402b4b57841608a25aac0df02492d4e02982ac89c7154c271451d8aa614725a6c01d169900ee014803a96a319ac33f81530dcd13b62768048969f012417b84ed0a67153c299451b8a36152429b4b4d827605a2292c4e30aa614925a5c02f068e015a27ec54f09f914a627e854f09d91386270852889f3154427c45098a961422282c5530a0914be2a8852e8a33143409340d78056035a27fc4ff0a9614625a4c50f09eb154c27a4b4784ae091a59fc02d167d2d161a58056964700bc5914b4387f611325a0c51b009213842784b3f83c6068a06dc02b00da036a59ec4ab09a92cee01580da854f129425f42a5854e01441524b39869a11d2266c4a509ad096e12d84cc966f048c15a4b35895a135a0fec1fd00ad2cce0a481e503412cc60f081a0965f12b414e823a965b003417541bd827e06f40cf4b19859a2c62595c02f069e0b341914b298a6a2c9e2a584fe8287013c00841418282050c2504b25869e0bea591c35106452c861ab8056963f12c42664b1d87960fa258dc34b06c52c66017834f06352c5e0b1842087b300bc1638b1685fb0d2416282fc87ab0f6402983d4962f0cc41a3831a962b0d2417d415f82be0042589c1e503452c461858450961f0eac2654b0d80e20352585c4a909812c261b8837300212c1e260848b04512c16108829704d92c0e44683a111612c063fd83a11041) (ReplayFast.packedGroup 6 0x28bc507c399192d28160a682289387281450780e11385348e1bb80d1078120ee503883a9a430b7c1944c7398e60e1a68fc07b1779347610c8c069a370b341a7831c9a331a8c16e869a9a2f0a744094d15853a135a689c455168516965af85a49a230cc41a3838f06e20dbc1914d0f868e0d8a686c2610319342e12b818c9a130dc46804d0781120042682c3cb0999340e1a383229a030d641914cff80a60aaa5c0c02f071e0e441638b8099fb0cc41c74cfb888611144894cf1858e33c267cc36f066233c267bc3a9072133d61d3838e99e70e9c1fa4cf187520e3a677c117055133b603a8b6699c7338c3eb4bd3894a2f4a675c29904d933a61ce896e99cf08241164ce5895a0a7426a4ce396be1f42670c1750861336e16a8cda83c307640f04cdf887a0a9a47fc39d073e23fa66ec11500da035266dc2c70831336614a84d481db048c0764cd787f210dc2074cd580f6334e1b48386999f333c4b04cd1896210b2667c45b12b5243622c845d1219333622c845d12b9332e1e5893c99930e8446c4cc782460f9a1dac369076933161ce8388921f243c48844cb8732132a4fcc07b13f1330e03d8a069983123c1154cbf891a0e0a65ec45b167932ee0878056997305341174cb780f608aa65ac455090932ce1fb84529963116c6284caf80f608ba656c299056932ae0b0842099530e6c1ce8912994f0b7450e4ca5873202da651c12301cd32861cd879083c307942424145828a07840d34c9f87360e744794c9d80f60e2264dc399071132660878134992f0e14639c49104552e3e1cd839d0f352cc602c8b8e93d710e463949d993d62762590c49d166104ee0148b20803b007409d40c182120302606c43918192fde0ee8c129753004c5d441f980ba07e2237c11908dd09d608c8274806f004c01b4b99886e2fda2a4c1131731078e00d854880e3046403841bd83c606f264ac31f063a0dbc163839499270d1c18e4c91804600945d74c8f86ae079402b4c8d811a0e52645c13307e9032e0658c7a991308641214c8784ce133a642c4b11907099c2644c2589623092598c27d05062cc2640c49d08650be615f82f895cf2b9c577844b156d31fe16f8a1c98fb111421f84491359243e22d84591215241e21b84450886243a1ddc909120e240a038c0710775199e332866905be199a63dc36f078131e608c8bf098ef128428a8c4f880e0042156c2ad04fe0aaa592c145164911be1a88c4e827b04f40bc446d88da01542374c7588b61352639c4a7097d145e104849283ab10a40ea41698a2e05a213ac3bd01a906f613a81bc98e3040402e852886f30de42504c6f866600f2636c061012931ae086809498d30cc41ec8c6797be0baa632c185083500de07280368277009409d84da806f016401b4b8d802601645c64c6389360e52630c2e918bf2fb41ca4c5d85322fea62dc1951609316622d829d1679130e22384c298af048c1f54c5582a608ba5a6c1cd1699314e245822a886b0ffc20d4431886a12542184b8d81ca2e32628c4a509a5313e1de83da838f04dc0e34c4d85860c3a625c369070531260a98414971b00dc5c6807e988f09645f94255896609542644c4588e610d2621c4ab08b6134a620c29d166915361ff8432838f071c2a64c3f834e0a0c0d04c3d857e0c0417a41d583aa05a261dc009001e2c241c94c39889617821ddc3bb167503061d880c0986f12cc12d4c3585ba30ce1fd840e81df0dbc1f883f3078203bc5ef44bd894a12f21bfc48d06fe104a618c3ff083130be21d8c2187f2103a1dac3cb07692c3e14e82b4949b2a1454a844b1539291e14483c694870e842604a2b956e27c40d68aca878f0f1c2ea4a0b88ba17822c6c3ab17e90f1e13085bd078e28ac50583ab09961634027804d009612c42c58475055a11741508ada94170984145804d009600b45058573032a0ab41508aae9417098450580bb148606543174a43805a00ac5214a0b84c2282c5268195005e00ac52386389417282c017802b148d2936026804b005a0ab45574a2b878e0a2c2de8a2b04c2013c026804b005a16442bc8a4d06ba196c156847318421962526c613006629340ca8658949b00a401689e2878f28ac1e385910b7a30a432c44af895e0ff424943d78362278a1e3c28b0ace0f1c1308b0f009e012c015862707ae29321e3c261078e189c1e58628985b00bc01583c2985712c42644a4d81762932612c26109912c3e13083c78992013c025802f0056125c1ee83c6948f0f1424b8b0e945728ac2de4a3f826602da515c585140209841458c2518560844014802b185a02ec13989cb145606b40d7826f148e28fc11c817b148130b661289c70c4d30ae1438559042212a45ab822b13fa13040a680750ada0e641c8849b083530962c28c2518530844613c2a1182d309630e84a90982308e1cf860698430a845fd4a718792133251dc45509a928de15084d493ff058c20d49bd941227fc07089bc938b26ec4e6826b138928d625484be945305840e04a07841208aa4fec15316ad2716014802b138a27324f5c1af035627aa4ecc9d9035a29c24fdc3fb082126ee01689fd137603840718a06937727f4014802d1376037c4e849f9873a2ef24e3c02f00560dbc1e249c5938e08e44fc8a2901ca27124e3c029005628d44fd80e5138d27f6014802d0056272451b80e513f9)) (q (ReplayFast.packedGroup 6 0x1ac635886fb12aa054c4fd8a1d060e237a358c7391a4e1cea347c73d12ae054c1248c4710311a2e345868f02a6092462b8c4710291a3e62b894a8d17315c39b467f8f5e1eac3d48123168611743d68a2f0cd30e641f542598506050412c8669061219fc347868b12851a8e12488188d1725040a989fb088e1a2a347c27f11591a2e13f888a8cff1ce439e86b90e2d19a6141814104b209fc3bf42598f4e250c12c87350cd225640a989fb143a0c1c4724669894a12fc664894b088e236a12ccbbf18ae254a0edc123056d0506018835d0cd2076c0a08259050a0c2462386cf0df61a2c366867d8e4e092212cc28502820964369466b873a1aaa334c1db028200c4142868106121bec334867e828300c41ae8140897b05c41204453896a091a0a0c1db04fe0c2425e814100f6114c33588c5118e1bec4618a2f18620e645f5466b83b609fc25e814100f6114c184866b04fe0c2403d8c470fda082445b822d0df6053421a88b48cd7233c44c839b070a1bec24888cd0e4e08b2229c14100f600c425e81db08a619ac5038c47104119ae18489a70df62694334c3ff06621062229c07b05060c2450386710cd219ac1cc839b098e12642598453100919a664f81230cd119c63a68c470e0919ae091807b0cd3039c3978384828309fc3c08031097a00bc69181db062e0c2433487c90f8e1bec3e28435145e12c4618839905ae0e0c0088367028119a66508c56897b12f403d89f9177a199e1cf88e8897b00bc0188d2303b60c5c5e98795073e12f422087c5179610d2330c3ff08bf12d469641db8cce076c141845f0cd619a4142866b0ce219840a9827f1a322872330c27f0cc119c613f86708cd70a1413f86a288bf199c0ed828308be19ac334c2850d0219b437881530cd20b74358466b850a1ba222fc66703b60a0c22f828506121186230866b02a6092450e82dd0d6a311c343466b8cde2d0c22e8c850cd511863418b4308ba321433f445f850a19f4375856b188e1a3c10484ad053a2c3c672823d04560acc230845f00c231c2333c1db00620d741428259977e0e7436441db80620a0c0ed82590cce1be403d883b0ee2281c38546f98df21dbc3b8c153195d1dbe62387628df3311c4d8466793f20d744b94259850600c40ed807b0612096437c876f18aa01ec37e8a070e021bec16e87090cce0e223b7c6f900f60c24503883f0df6349441c46f980f60c2437c827f0ede3154623871c8edf086403d8453188e1bf639682dd07120e6c1ae87588df31be413f8c4711951be610c83090df2114e03d822f0456123c229818f035e06ac5d882b301720a5413e46f9988e1d7a376c35d0dd9096601881db00f61e8401881db06ba0962376c07b177a0e74503883484b327e44b741db8f760c2412c81db04fe1e02361cb0b0ee5076e0ed8b4306ba197233bc49f04f9197622a848503d60adc15981230cb9076e1578771053a0d740ed465d853a1dba12cc3090cba19dc3618b4304fe1a743c584b504b11b0e13f877d0d7f111c61a467784fe1e1232ec3090cba19dc5a1869d096a0d7412c86b78f361f24091839b07d51a7622e8c470fa919de644835d0f69197618486fb0f9612d432e87d104b30964264465d89720d743e88bd30f8500c614280310cba19dc34e879f0d7d1a7618486c30df61b0468d8b4308aa10c40b38bd502ea1a7435b86888cbb0a0c018865d0e7a24740198309065519763cf803105060c2468d865c8d7305545a1465d8cba1bec35c87a31232246c0a98b4304521154104843102ea202a35cc6fb0e721cec5a1845508621ae45ea87168d73059c0ba87030d6f0824597465d8df21e8c3ce4031850a00c432e86ce8cd3104c24683f907061bb4333c399145d19763cf865c8ccb1bec377465d85060a14018865d061219a4332827f1a360c2433386fd0d461bac37d83470dce0c7425882d305aa3474216868f0ceb115467246679a360c2435d86b7068e2d0c37d831d08aa1ae416a8cd08ccb0c243328667065119a614286750cd1234e0a982488ceb19d437e86ca8ceb1adc0a98c55177e0e0450e4669850a199469086688cbb19743cf83090d0219d433e86fd85be2d7c19681af18fd00c63cf828300621bf43adc30900f61d243ad8033065a0b7c4bd475b98aa24ca37ec3090f3e1bf2018c79f00611cc637d87608e4f053421a403180620a0c393472f86ce02e41e047278e4e1cbc03d83090f460c2437d8c55126a3494498472f80f60c243978d210ebe1bec692875a8e5f346c184872f0e662d0c37d84550e62334416a8c928e4f1c9c18484a50f4601ec260822f073e054c4694727894a01ec69484c104560e7c248838705be1c9a694c72f0f430a9c117822b081a34a2018c0310f3f336c64946fb87fa117422641db8f0a2cdc3e14031850600c20aac45517a900c6184879f04d21bec0ed82df168607441968c7f006600c409c8155032d076e37d83091a3600bc3d08b4308aa10c42428347063a076c16980cf078132261ce8c568df70c2437d479f96be1bee3cf87a30df51f3625a8c888f4700cc19541e186ce0e1a0d0c1e103411bf637e87cd0f460b7c69cc033065934de37e87a3006603a269ac209140934ce0918b0e9a63129c2604d2f940e20da696c17508651e1e22e87869a5701ec6394d2989220e1a3d0c79f0f42349e22e8b429a4b) (q (ReplayFast.packedGroup 6 0x1f241cd87b08edf1dbc5c783a10f1d1dbe3ca839f0f511d6e1d0888a8eaf20541cf87fe8ea3013c1b146678cce327c66489468ccf24fc33389768e9f0bec218473d86a20f72398c433085a05cc2394221843e0884008471b9a060ce2385c07f1692049a374c17d09911b8e18586fa86530c2c19446cd886610bc35ac35505f51a8e1748c30890f1164226848709a906e60f881b883b707c40ed468b83e211fa340c3ff083919961748364865b06c41174259858e0c82073c0e70886112448240e7935e111c48840cb85d21062018c0cb0d1e039c3dd80e70062032c33289891a120cb2065c03101960dbc1e0835d0d45032e0188259019619b61d48bf4819700c412c828306de1b341e080b90196039c184879f0cda1e2434087c7024634da336c36f078202e434586b50dd219b40a98249188e1a4a366c25900620ea468846b58d9a0dbc46486b50e36054c116848f08260ea45e146cd99461ad603a83a917bd096613f82830062039c065836f078202e412c83090d161ad449c86f1119e1cf43b146b5861200c4073836f01960f0405c82590d162efc1cc8bdf00ea1b3c65180eb113a00cc38d468b925a1b8c345875684b300c41b78331072a02bc68840e781ce00c412c86648d3b0f2c4b34665868e0c8c1698cf084b300c41b780e704b233c46494259806233e4073c0e70d3a039c12c868e8283054c0a042598cca1ef412c803101ce1ad232ec833053a230212cc0310cca039c12c82831a121974198838f072a01d43668d2f07320f2c1f246cd940e20ca32ec30916861154595865d05ae28740a98ce10e61197610c827f071e0e6418483470646301c366865d18ae1b4a382c3cb12ed096633280e704b225fa36fc40308311ad61a383d906460b4c646466581ce19943474669811a317a332c0310e162efa196c331071e0e541cc80750659039e13f80e6828308b4334841281cf039c3cf80310282039c1748c3101960c2436f86b50cc91b7e1748c310d9b1bec46646b585d20dbc1ca835d00ea0f0405c8309194630c432e43e78806056c20d414181ce00c40a082e906de2f441c7432d98a613020a0c79f01cd03a6201815d0835039e01880cb05060dbc1e086cd01ce0c24074832d028219bc35a81530e0a2d0c21d84550dde092434a8175141a10c20a0c8bb06de0f041ae80b902821d640a9836f0dbd0cb6074803101960a0c1b783c10d9a039c19686bb0cde054c50e82db0d690cb607482830d9a0c241f3889f0e3a00cc19682db11310f9e018836f07821a8c07482830d9a0c241f38759125e00cc19682db12010f9e1b783c101720f9a074c6cd12fd039e05c83090dfe1d3c1ae86830fa21e2c3e48ce30246039c0748075035e0e5416b8a1c8e9f1a0c3c580b90d461e943e4873d80662eaa35fc2570d7d1b7e50e8669045d1b3601886df0d991cbe0b7840702951c2e1cc8d108dbf0dbc5df839919f91b360188bd106de0e3c358c2c719251a8e1a3831d001e0e9c5c0468b80660cb4075866985ae01d41ca43e78246328c03a839107320f9c4bf8b4309a20ad232ec6fb1349151e5038b0b0a6f01d41cc83908283048c65180750cd20e42018c03104b205042a387af0062255c29b82830e7a054c1a3832305a60b5436f86a28a8f00c4366827f0e160a0c32e854702823214142830906ba1ac437d88a70d161b02385c1410a8e00c43d58b2b06120d1c19182d50e16344c668470b82821eac3d683091a4d1b7e10c84b309411b6624c84328a8f00c412c8537828214dc2a389468daf086413e4547854e111c46c453782822502230c36912d90ed62a38536828300c434e803108c205041848285076919ee5f18228876b1b8c1da86d888c319ec0a0803105061b3434e84b906120a1423086df076a1b5a382c66f0d6e1baa33dc67b00621a7233dc0310d9a19ea37ec45d0956134a37cc2d90ddb0e6c62546bf82ea1f3233dc283028200c4184867b0d7e1bb41da82850dc91bb61b484a50dda0fec3d086f9177d1bb66748bbe8d7f2cac18486ed0ea61afc0a98b4308aa11744cc8249086205d441946ed894a1bb41fd87a1177e0df437cc4930702089c50e46ed97a6263233dc6ed076a0a1433d46ed8f7e2f4c3e0414180620504366ccdb06460d64190469d868e0d7418f4141828200c414187bb00f60c243ad835d0d3a31543a883b50ead1a764ca83b51341096666d8d028283197401882590d3a1974141814100620d7403d83090d9a2d0c22a845d18aa2cac18486fd068e0c8c16a8cd10eaa0ed43a746cd96560c2435f834706460b5437d86cd08aa330422646cd99a2264c1da899e8d7f268c1da89968d6f054c4fd469d8062050403d865d0f420964184834706ba1bb419182d30df634744fc899e8cbb00c4347414180620504347827f16560c2412c87b7168611541a3835d06460b5432e8cd10d6e1e0232ec69d0cba1e1a0a0c27f0062050434786bf0efa32241ae87948d1f0d1c18f4141806205043db825999b634020a0c32119b61eda018c14100620a1435e4031806209641418d23062e00bc35c83310832126c24e8495174506e615b868f03711ae65e0841a8cff1294521425980620d740a082830612096413f867f0efe22a445287171146054c4fd8b4308aa2874242888b03d60c1c0dc83eb0d1f0394117467f8cfe1a2c1cc8a2f0d1e) (ReplayFast.packedGroup 6 0x50e00881430627012c1ee8c2c8237029c20c8401093a126c14283e7018a0a2c38d80290022020c333831301061064200871b084201b407883ad12bd029e06283e705ca029c24d849d023602645c7801100560f1204cc08303b2032403983c501320c541ee411b814e0ffc142828b0236012c026804f055211d41ed83ad0cce105c12b8c4e882f16f42c285d5185218ba08dc667018a029c20b82e50d72125424e828505160cdc1ac80c300ae046c12b81710d6b026c123431380e6026c08dc3d5075a0a945df8312814f0a1420d80a7029a046c0a68bbf0ede2d5c43e431399121fd45d58af8814f03141f382e50022106c14281a50516029c1bb80c901e70cc41e240a780be0c9406e8331075a199c1ea80f3014e2ad45748ae514960cf408483b1017e142c295830f06260b0c2258add0d6a2baa053c3d50cce0eb404180dd04ae05f41528337014e03f2079c08300da03cc4af4b3b892e126403940c585220312519c3ff133312d40ba86cc9123100417384188eff1dfc210411b8b662d5c2f440c5823603141428c571551046e5de811b0df3061c21a46df99de090208dc285040607ec36f811b007e031455486f88237108420c817b030a046a37cc6df050a068c062835f05ce07ec101804f00a6086c15486f905ce050c12b809b048205ec20d849d092a091237cc40302b605b40a545f38be611042f546df830e0314142841b007e126c046839107322aa4101841b0806126c21080c505ce0a145698c05177e32244cc88bb1756135a062c2850592031436f8c310842106424e8495080228cc37c8891090a0d6c23a8c5316c922465198bbc8df30a2c24a849d029a1be4242835b18ae11d40268ba3180e04c4041889101fa0e64036895f831202da448c95f177e22445ab87bc946703140c384208df328cc37c8c07180a050c008804b07b91be662f84a50df103166648ca306b612140628b4118a611d40b8845504ae04c412080a907ea0f2426987cd894a2662062ccc91946121422a8285165a0b2409880c507320fd41e482eb001e100411187cd094103166648ca3050a04c42428b2d05920314175800f0802088c25084a308aa134c05783c907e903166648ca30a3e0a14098835b090a2cb416b80fd018a01442358b3b16da0fb425b80a1016e062420d849d173d03160988475018a10d40a6895e818b03f401580fd018a0d6c02b495f977e2fac4af83829993328c5de4b4187fe05d45a08bfc9947061c3bf4ca1823e0aa262fc4c10df11dfe20d849d092a2e7a053c0a70efd2ff625a843294671dbc12487568eff28cc5df8c888eaf1d5c3bf411b893a125408d4aa9811a04c41d383f501fa01c41c84aa7982e262253ac8a1073e223244cc1ab05651f262688a748df322645538bfd0f920a6437c43d795520f5c53549d993b22aac4f281b114d92e3e0178b8e96db0b243cf83be84df0a641374a4397420f0a0ecc0c91485068e0ec81a29587336c18e4aa798be21ba529c13f034928ce57c8a33154e294c5b68ac2993f06540d94bcb832a2eba4c9c96d132626225c7c2c7002121f643e8859073e219a43ec39d17951be637c83cb171e135c24584ab182e26d237cc7330ea61be43a047d78fae1bfa0ccc44b03311f263e48b5710f93226382896c97fb1f045ab887a8eaf1d5c1d08bfc8df31be43964c5f92be22441c14c5786ba00fa629c1e908e92f362568bcc8feb1fd438e4c4f95aa2ba42688aea980f0ddc0648c050f6e0f12602c3bf07820c74064814292bf257c4b64bfd8ff21ffc1ce8808977b2ef42424beb90de2d5c3d84be3896a086c250493f975624fa5e9c2990fb51fd63fa88531852233a5e5c3a110a922b6456829910dd01be123806f09411f5e3bd81950fad2f0e392839d0e3d2e0610a82170021086e10d8b8097831cb43ac839b0e812ef61a6835e970308740084ad386960d7a49fc85305421fd2094cccb127d046e121824702360aa2061c0c3010604a407e48c796120044044839091332e04463489190de218c16c88608fbf0a643ef477f8efe20723adc75b113222b41cd88c68eb71d6c1cf839d1121292656983b114911fae42582a10fd52eae14e82990fcd2e3e437887b10c621f437c886092e712944b9411182220aa25c0c89f118222b437c889896930a6465e4a4386ee0f024d1c93d073e239a4d0c43908861f4a4cfc497071d26662558984932b10ec4db49938616249a4c6c36912d5235e1b488ae85bf0b7c46b497b8eca054c3ec4973895a20a246bc2dd11ad257e1b4894688fb10dc22b847c92af0ff4227494b80ea0e423bec4470ef9250e24d83710d9924ce2028c4e9263054c20847af880e1eba496c2e30729246603a8918923b054c461c22f045201d424788c30729246616b839692030564008447d93f611f40d5889c8a8701242a183ce91b70f2426b48c597fa113a461c2d7082522961e588ae913b0fec227488b85ae106241dc18708351cf639e83c4906f014c1af482186a20c7a405c4f50a611f3625184d28f8f116467247c5895623b23e1c45703df07c423e41ed83de07b402447bf83e2116423f47b786a20c723bacb0b0ee91ebe0b784328f57116423d47a3801e0baa3cec4c109120e0a3cdc3ff18091e263338bbe8f0f0e844a6477f906e0e6c404475b8eb6228a3b9c9631832257a3b7c76f0f36)))) (q (q (ReplayFast.packedGroup 6 0x7fc4ee82a3031600b432c86550b2206c42fc81830a7a17a40ca8257055914f615186550cb207fc0c5804f005a00ac36b8c5308ba14f44df81f10cb5060e0d885f908ce07fc4ee85910546195432c804f009a00a4016818308e2196c22b81f1155a27b40d7817f14e5060e23381ff13ba164432c82a3031614f42f48195005200b40c18cca8a7b013c016802b0dae314c24241b188ce07fc4ee85910cb209fc2f4819505461954027804d005200b429e817f04a611c432d8457155a27a40d88a6e8a7b119c0ff89dd0b22196413f85e9032a0a8c027804d0a7a11d45ea453d8546195432c804f009a00b4238865b08ae16dc56041ff8546062c027804d005a14f412a827f040607fc32c86550bd211c432d8591032a115c56081810b6f109c544453d830e119c0c58c47054614f410085910cb2195420d84210936029c31e85c90c260c2c2e181950bd20a0414285b68b930b5c1ae82e90c8a182c37686228b87060454345b7805a00ac14986d7052a306229ecc470caa196c21f860a855b2a142138ab08547062c33084668317119c15686f908ce0ab40c3818b148e106c24e84950a7a1324026804b0546001c0bc85c90bf217a432a829710a114f6026804b005a00ac155827c876728a42e442ad855a0ecc23343df9a6a106a1d9c5c30b6e1734500802f005a00ac14c83df0bee084425682d5138a06240bf8c05099214f42d584b114ae06542d185a9148a0ff41d949c5805200b44ec45f7805200b42e3819513ca2aac0d88a6d03122aba1efc5b70b9a0a644ee83df14ae320a1efc02f00560f7c2c3826714922b5a2e6c5b70bee16d4026800704ce1324258829d02f221442ee45b78bee291c2db85cc8bef00b4015827d093212742648189083516de52385f70b6e08444ee8c270afd170e02680070b8605e40bf84348b8727742c88a470bf219642e489c50caa170c62d85e8938b17e4016802b151a271414b85e904fa127420d4a8d829a058c514c2490b652776014802d145126fe54684271599119e4df8466938b00a4016885103122772233c4670c9e2afc32a89c5055b013402582ac938b00b42e48029148e17e414e89c5030205fc4eec1c113b216424e2c67508611b6624c8c808b8710c4016802b04fa2c8436c446793ba013c026804b0052002401680070056099c26484cf0166126425880a9015e0ea407e82ad04fa05e423a82ef148e12140c385c308ce15bc2ee8ba30b89119e21d84670b72173c14b85ea8b8700a401580fd0b8615b44e285da94af00bc01584970789277664383ab0ea126fe623864f137e196c21b8655096a05d462249bf809e0134016802b0cb233444ee86d70bd20a6452b824b051a16440ca89bf02ea195423a845d157926fe014802b04820a3c4df4a57805600b436b85e90052001c52b818902fe05941208291137f15e405280a3137d295e014802d14ae2e7610081c094af00b42c88af1032a29b24eec2af0c9e013c026804b005e001c01582a9173a0a042bc82830b222bc40b28ce113ba184c1ae864507ba290c0918c8914ad277601780290066277463f830b1962188a670c5790c9e012c0148009026a0d74309860b05da00cc16d89da99a31964027804d005a001c2fc827f04060a242f48591032a3344578816513a6195423a845d14dd334614385f8999705fc1eb4abf8876182a543c02f005a2afc2138a86999301340278474988b013c0268c4481c303840934a4784fe291a219c1750866127412143df809e012c1ef4cb1938e18f2651c1750402342a631c2e918c62f1a4d0c00d06ea15161e28545077d0576201815d178d01de107807704551f3e4d087cb087a1f3a04bc061012d322e247822898bf14bc29f4c57866e00f2085c10b18d9313e0f48484980b05345ab4bf388d62d6251bc46b09090ee62568a368647115444e42d385a60ee41914beb82c2106a5d5c2e9071d2ea6106822a947307440e681c515191c2e03081010e15272e5d48a39139501ae034806b07812ea607289ca90a32b442138a8e82d7074c0b547f390a20a843f941a783ca069a4e9c25102ea06324e5c9d301be272a51cc0e314712e8e15089be95e3193c2c881530b652ad630486051962182a293c1e908e5137e26f8526953f002417646b186621ac2541c4a90ff529a628c80d28a8b04640694519801a0bb2111c00f001a088c28a406780ce2ad2233c467084e2a0c2068af088cf29a42068a9e876b0b1c3db4169876a119a00ec01d02d10b5612f81630a32106a165c25d0595093e1278bf28597058c1f38b17083608d41658085002108fe24d83c1078a0b543db4095847608fc0858094879f0f3c05f85050a89094e1018435090a0d3423a81e71a1904be129812f05752b86214842515c12d9608780d295d70b0400c84dc95d304346364ae5868230f2040c4fb09ea020256ec33b05860bd213ac06301fe02fa036c06d04e92ad6083809494970fb456941d584ae090209bc343026e075201cc039067104ee08f813a8a3701645d441d58852146c0ea49ff820231b2196c32d056d257e0b0843491ff0e9c1c847f5874e322a334c3ff13fd16f647f88e10742253a062c3cb166902661478291018a0d7404c44178532135208dc029005e0ce2053c02b005e0f1204cc0c501320ba43344099818a0f9c053841909361274200811b0132) (ReplayFast.packedGroup 6 0x6de0978183041e013c02682b7036e11d4126848503d60acc14e85b9088217120dbc2b70306083c00e812f097202642ba8c3105ae0ee40db857b0ab22ffc2cf43b9801230c41758435029a013c17d830d092e0f1c3a78455077208bc29b8b068773164c1dc8596878f05ec2158484861b05fc2a642b7803a00245198183041e007409784b9013215d40d8804f009a00b40158475090a07ac12682b3052a1b5c15b84410a4e194215bc2990b9d09362f98182841f291c097801d17aa013c026800908ea05d425a82fb0a9900760c1862b088e09342c0862b003a060c22385eb000e0934107822502ca18ac0a98183088e04bc101845713a609242dc420f803a060c31584470bd60a1c2ce401d800e093415b8165030606c43158447087200bc01684570b02167446981530c0e16e4114822f143a095c0ba820d041e005c5338a6b14ee0734186801c856f0a040c1824d0c56111c027800908ae16042e78607032a227458284550b7205d43a7424d830618ac223824d051a1672126c1830c56111c0978029005a08040e08283029a2d5c2e7412f825e169c2cd41b7809a012c016802b055609f41038a05086904be0c181b7025e18241f5861f0362060c220839f0ca6312c1ff888a825f0f5c0c18449049a0adc097827f0b9d04be0c18449087a119c0a681b104d206541e38c9f03d611e4227848f182e09cc14a80bb025e158a15bc18308920f5c126843d009a08142f581f1056e168464f814d08cf10d4302424d849a060a15bc183036216dc15b8121087a11241f58029005611c423380fc88e3013c026802f000a00b4048854908e2186c2b7807b142515261ff8563083217f416b8cd48a4f162c2b785a90bba10b605d8bca87d7170c027836087af060c1eb8609087a257c30243d783061104224895f0ca509362248580836f195c224860683630fac14683eb0502060c2c181b1049a15fa0d8c58307d610b414781b703d606c42f8860d0ace00cc140818304ba0134025802f005606d415483c3078a2d841e48497093e0f5c2668c5104860a640ba8a0b0ada115a1ebc5c7032a16d20d8c3eb085a0a0414781b703d6183c2b48033036206d20dbc58307d60a040c1802f005617c412681b70ad2149c2af424d805e00ac2c385270af906de2c1842d07d60a040c1804d009600bc01581b705520f0c1e483d7006609342668c51053230e4195424d805200b44f289e1056209321ebcc1d0ba10936014802d0a9227420dbc42d0c1e00cc1f582810bae00a401681b1160a06dc2df814d049a0f5a2d0c2810b9d15ce14b8c168adb0a0433485dc8a7b0f241f24527983e0f0a216c527085a0fac29e81630ad9149e2c285270ae618d22c1c28707d510b6015802f07860f2421645278b0a0fac0c185ff088219a431b43eb800a0fac03a852701220a142c1442d805600bc1e2849b092e060c25c804f009a002417d8473085a2ad422084490ca5160e2d08b670ba9115e0c184570c061104323456d830614f431d8435087a18da293c183138e160c4e383eb00ea168c65c89c7030610d42b6863687d7149c3138183138e16ac2d6812107d618a22d6c617073a18a22d5c02f00560fc41e145a78306111c224864a8b37060c30484430c0516161ae83128ae715cc0c145838c6a15ce22385fe8a4f149c313456d888217fa293c029005603f40c185270ada15642d589bb0b92112c25285830b360a242bd81950b2e3364300456d805200ac07e856d0ae6159a2bac20113b915ce0c189c70ae6186c22085fc8ae701ec2e6862e8adb00a401580fd086a05342b68183138e15cc30e8c231a3d15b6014802b01fa271c2b385cd00f6272c12b82490b75149e014802b01fa159c4e38527030626ec2e4856d0b0a01ec2ba45858306169c21c85ab0b52112c2c285830b3516160038289040605944e98a468b07129426a8295053218042cb456d8b42271c0c1856d0aeb186422385fc8adb1e843154527938e00a401580fd0306013c02685270bee15d422185a70ada160c3244575805200ac07e804f009a16b432b85830ae9149e4e38029005603f4027804d0a4e16b432b85750c3e160e4dd85c900f6112c31c4527938e00a401580fd0306013c026843d0a4e11c42b786510c3616a44dd85c9089601ec4e14527830611243038183089200a401580fd0b06159c2e489bb08961614293860a8c7311cc4e14527938e013c014802b0bfa173c03d86010a4e270a305c59704fe166a2c2c029005603f41ff8567137617242258beb0d161612300c02f005a00ac13e849f0789160e0c18449005200ac07e856307fe26ec300820b1376271c5f58583032a32dc30e4583938e32dc2c146018b562fac0ca857a8bef060c30f84430c3117860ca802f005200b4015803313ce272418580bb0bc117960c186010882111c32186690c8117260178029005627042e48a3d01ca273a2edc14d173917362e489bb009e0134014802b0896270c117814d086a11d22e4c02f005200ac4e08a028b870ba408d446780ea0a14115820b045e177439384668b6f060c2d684490b3914f60c1863b088618d2233c1830bb6110c2f244578306111c21c86048627013c18941838306013c00482fa855b0804242425f84be30aa151c3fd031507fe1fe84570317065422741838316311c0c141b18bae065431c418388ce)) (q (ReplayFast.packedGroup 6 0xe0c1b487b306d23274363407384da0f9c32084b90132007412b86510cd62244584859d0436004404d807317a2326405b466b89721e22330c8fd0d5e237c4fc87968caf0e7c3c34653803a084c165465184062ef21c9c891003a106424d84030725192e00e86468c930ba45f68baa8c8f00445dd864585ca1062320c26d09721e2431bc01d088722441748c610832100c2ce430d86b2015a0bbc26d186210d431b83ff096a007418688910d9a05dc221430d896a0bac162830c8c6f09b431acc3107fe0b944cc4071850a01c2253c3fd0416129c698849304560e641b3894a84db09b4220863511d509b631a826d12f118d61368439088e23b2313cc7b06a217320cfc00f033d18665ee8a6918f517361b780698a8a01a41e241fd803a07f451b805688872c245f1437786ea0ddc18e8b6507851016203840487bb0f7408c83c4880b126c202859d07210d563be878484db2efc13684bb02ea12d41aa829509aa11542178431080a2c52219c3a1088e25ba1aac25702ea12d400e8b63086609042e68355013a11ac02b40d980d20362136c26d0886111c478426d84da25f2045c08b0021087610e86b48aa72cdc449426d889223aa11ec619146a189c47540ef922630a439640c58542031205dc8f3011b02ec077823d011a09b431a86370aa616fc143879311a60a243914637854223ec682855311ed18d642d82870ef2234c144870e84db02ec077823d04da215a046c08d017603bc35682870ce60a24469866284db0a8425488db0fe908f607780bb011a1aa431a88eb04220a84254823d047627ac136463590aa330c14387788c5304cc5db40ef817620043ed82870ed20a2431440bb811a06c431a864101de2efc31b8b030952191446d82b502462d7405c80bb18f623d2322c4a90d56306c1f184d68c6f212434b8b3710b103be32084a903622c2c1cc86450c6e1a6c46d83f501de16fc4474637873212a431b8c1a8c8b2124321c637056919060d887db0d0e1fa43208b370ffd19065df8399094a32b431bc1210c6d18d65df86350ccd18e633586a68c6b06c453a83990c5f0ad4090862e811b0a2c0d887fb0c7218d42548b0b073202345ef84d70c77239c1e588e88c731fec31a8667161518d60d886350ff518de46d83f48c6b2c2c1cc81310c5f29c41fa455385422cd41e48553017231ea30cc8010c320a9a0d8c1b10fd206c4150884886470c8c5ea462b8f2e234c394462993fa1c0229bc3a70a6d189e22188f08c3f2c240b786cc88cf126c2334071955215fc04683a702620e5c1fa833700e2182230ec87d10c1186e0a984108c33201c221880885bf239416f8908818f031c041461785c60e3a307c49f0729183657e8aa5084e2bda305c29711322c12304ca6301f9181e1b78b0c898f159c57e425b8966096a20ec4c7092a1072302c889088a2182073c0e7136233ec4dc4603805632ea300c9f101ca29822ffc43505dd17f60258281055117de58483948be7007c1a18b4e872716741c945eb894217961bb8375002117760168c8e8baf014c1b145d580622ee21cec39f073a1c92041c08301f917461cf87348b9f2bbc5708a9a8b27164c5bb8adc8b9b126424e842e8b930a4436945c7980a10d22e2c3a719da0e422dcc201090a0a440b085b9195516fe05d8b5c8b7705841008421090a16e60748c57038116de4e685788b6b1d9c342807b0fb916b659680908b57269437e89a68b5308fc20f45a78246306a0e9c5190a89073e0e981cf1509168e65489a68b43037c65644ff85322d6a136c55304da019c27f8b4c8b3f127424c849f182a05140d3842e8b3b021c00840e181fe03822cdc3171341165e0058c068b270cec626427581be09d206dc11501b501be10e806e8b170b14167839481c30164070412b82560aea292c3bd164500d602d85250069161e16282ec8b0710e4485458185d2224420c849b0806341c1ca425b8752096a0bec4b1086a05f42a6457f874e2eca2bec3ff178d15ee25883ff086a1ba4366457588b611ea2b7cbe70d622ee211cc34d047115b61d58c868ad32d0461845678ace26dc22e89b88acf116422d89b4878f0d341e341c183820a0c0d34565841608b22b1ca8504d62a3a0bdc17b0909157e1f182b48823322c208454185ba0e2229fc45d12ad14be080812681a7034c06c8119077d0bd6005800f0d720bba022c3a30a7e1504297851105ea011c02281268ab30d041f182f518be0e8a2a4c33d181504d602581348a6f097404783910307127c1b883730305035603480d48a4f2e0425044718fbe1fb21ddc3bb18fa11c42238441135511c663e89b3081631f44ca446786e2266222bc34706660c7a01cc2d7061200e2215c11f07b90f5e01d83388487127424a8242847307a460941e380ba0f5a0b5c23903c613fc0b543eb83be120c10243bb87763034483891487af072c27641d183be2d620ccc1d103310f1e24183628393040c0e484e885a30b4458a43b98a2a0042169c35105a50ade4e589bc849b09343f882a1109d093614e82990fc5083e3f9829d05321f9208bc11700e506de20688dc83630a745e94183920208d2097c00f05dd007600e812f030612e404c820f036206dc0b1825d162e10d420d82d7049a127411a8075011e1dfc1ae85e5163a33140918564836f06dc0c1801d025e12e42e1835d0f11) (q (ReplayFast.packedGroup 6 0x16ec1cf8441088e347c373415582aa0a140e04227900618ac48141c183821e440e080cb044e0d542548cc307ed089e33581c1177e12ec065807306ba089c46f85b5087205343bf88dc844f089c37c866319861ab20e0c1550196112422081c1073e0c1c1d086b912ba25341ae828512362ffc36041c18882032c03986c308820554065807303822c2c40b41c196160a140e0415582aa12343c880cb06fa0d542348209095232dc1fb828b092610f43768911099a225a249c90b0e52133444a43f78d5e10f4359437d897601cc25c808d0132089c38f88550ff230a447042278ba20534210841b05ae0fdc639837d044e124a246c155091911a637b843d10b90d560398803087a201a0aac155019601cc224844106aa0e7c18387ad0d7221ac40b895d12b60d7448d8bff0d82133414588a682ab032c03984b908d213045e1876f0eae18742de8155099a0a2c3ad44cd841215ca0aac19509721dbc0398757041218e43308c17196e10f41fe829711c6113c0aa875a898311a4246cb0b091912a646f843d11c5123606580731a62200a234c0cb0882195c1aac441019601cc1aa86c30882032c0398b0b102e2c1c3ce842d829a0b5c21043558882111c0398b0b1071070668f8690819707044af807301960704136c4b9050602320e0c355051e09b4065842d06aa070403984b908d208f2136c0cb097201cc21681c1047a0ffc541879109822c042a3837104d90d562168553091a154c2b480cb038212e42168073047a1a8c1aa84a909820e642a5808f17be0a7431d84cc82bf0dcc0af456985160a1c2a9c0cb038210b42a984a900e612e411e84c107320e4c06581c1085a01cc25c823d0d460b5c2b4842d019601cc25c81c1047a0b9c1ff826d0a8d154e21680cb00e612e40e0823d0d460d5640287010d0e1fdc019832b17fe0c2418582d70ffa2f741b783c500ea02e407541c1838210d40b180cb085a07043518435029a30c416b84b90132154c03983548abf17345ef455384921e421aac7010d0e2ffc3fb41c1838210b41aa848d803a14da1aac48d019607045df8399097601cc3fd83550c86224a1aac073019607042468bbf073212ec3fd864306a9123603980cb097209fc04641c1819601cc25c808d050a2efc0e0848d0aa60a042af455391260a742a9455f81960d542bf8c41053a157a2bfc72511a61e521aac71511a60d522a9c6ad0aa623ea246c0731601070621680cb177e0e643878295099a0f242b7863a8197111c22480cb0382257c4be41c18382032c2248447085a25f423480cb085a111c2248bbf12fa1a8c18389250e962ffc36844698afe22441b9869684db007424b861e8383032c2248bbf074225d2065c0cb12be10b4065848d0506007414481c102ae2c240398447003a0e9c136838f058a062412682a515a20c1439341c1885a0804242846906ba0e9c038859d001e00f40e0459d803a0bec2ce87af1666267a2cec1c10b3a315c1cb448d8196257c21940cb885a032c246862f912200741f386728197123421683ff01962efc1d084b918620b5c04c87430d922ffc4904433886601cc2238b0b0cfe20d2246c42d091a18bc03884328c5f111c246830708661d141ae844712462ffc365448d9616111c0398822885b192c246842d00e61fe43c78d350c5d10b6216848d08922512246c48d0c971cac0b1862f886a1caa246c48d0f221cac24680730cfa1fea246c48d00e610b4224839f0ee912361cf872b160e053424645d1995e0924343448d891a1a02216c72b12be1cac21a8163177e12e4395842d086a053461882d7013201cc333835d0b6a174435e8bff122d10b63958669085a1cac21a814d09720264039864b073e18bc1cf84b90c7232bc3b7464b8e5630c4246c2d70f3910b63958435029a01cc216848d02c616d63fc82490f1d123639584b9013210d40b1842d00e61aa43c88cc30ff510b6395895f04fe12343958c310972026403986b1085a16d440886bd10ca16fc4d1442d8e5630c40398435091a1ac40b184b9013216d4585842c8b6b0f9c25c801d013217942da442d90261f743b587030d1210b440c448d8e56257c13f8bd508aa12322dacbd508d630c42da8b2d0a8916d61f3801d0c960334374448d8e5612e404c8c3105ae0e7c21a816300e62c2c24640cd8bca03341e2448d891a1eec64e8692891b16d424686f5193a197a246c1950706123422745b58b6a0e22395c073177e1cac223839f12811cae25c8667011a09fc317c62f14e9190e14e86428c5f0e6431787fa8e4f0a941268ad48e4730a443f46638df2234c38f8cc30cc518be14e862e8e1f098400e8203090a04ac5f946f98ed21a1c40087f90ee21c0237bc8830882217a376c441087a1caa374c01d06191ae638f84410e7515361ff854d058a1b32355c6ab0f3211043e946b5829a1082355c43d0f7105de14a8bee80e701cc0bb843d089223b2039c17700e61aac22088f08d5701cc4c146a78bca0efa34dc685058a106234bc01d0d0b0f9c0084673961209b2045c4010806022a136c59d11fd01ce1368073112200741f38b09094a19cc5da83908ce700742ce45698dee1e345ff867280e709b403985690d0a061c24284a508aa0d6c23a8c5302e2075405280a9179e0fd2342c26d00e619061ae877e8ad312d461883ff02ea15a417286cc84af) (ReplayFast.packedGroup 6 0x97c146828f00760ce433f41e583ca08d41a38499093a283439841e5851a0a3c017830906e610d412f828106fa01d41188347010a0d8450683950b3600440b781e4872b16042cb8b5f0c8a12ea1b9c0e7011e08d424f88fe842b183c11a41b183060e52073c28705020a3410a814d046605640b1875101ce097c20a81b108d210941b9837f0732133a234c2a508da168456d8459104611a4464442583620dcc16e84c90afe2fa220acb0919ed039e146821502c60a04143837d029a02ec20a85b50c4e111407389fb08491056146821502c60a040ac82870ea208cc0a685f705ae0da61be897f01cf1054073824d943a08420d8c1b1049a15a416e85cc842b0d943a88369046a127410a8369046a081c1b28751072612bc236849905020a1c1be82a50986132426344cb8672175c5a544c3836224fc2df84cb0b6d12be140828706fa0a3412f8435017616d4313893f088a17f461a85a309510e7e49f824d073e130a1b4c28705020a942a0808f06fa11b41b482d50cce0eb42b3893f15f50da62a08281011e01d41b28287051e083c34082d705de166c257838706d226344b48cd712cd1a061b2828d051e00ec68783388b6f06c412684a90ad11506143828104be023c1528667075a10d405d80750a810fde2a280d30b6d096612c83b507ee325233fc62b159d19f655c8a81035e27ca331c93f0c3111ce23986628a83150456a466b80aa33fa331c02d054a19642c885e90cb624fc5fd46618cc2221232fc667075a2bcc32f8aba8cc31d844da8c291085197e16e84ba8caf308461989b48977258c25d886e895f195c246cccd199d109616e896286e712bc22483730f8e1232211c42508462a82313c881107e189c3af437f87120dfc1c1465782521362325c04d08e911c623882a10fbe2132107c24d0ad206c410785bf05ba3082322c2dd08c1190e1dd856708da2bfa31dc37d0c71131e1dd84c68c730eb433383d519122be22a0c24d0ad20e7c2a0462f88aa1862315c62b0c5e256231bc447087618ac4f989370ec200cc37744af895e258230ec8811366232c5a489ac842309341be8210873f24fc1cf85698fd60a6414e87dc88c311841c34211910220fc4d882110c39154e2a98597194e254c40e8949018a21ba266caf3157615a431584cd0c5f0b6416e89348c570b6c16e891e81df202407788608c4f30a44d8461f90f22a9c3a6461d9102305c3af45fd8bfa1d022dbcc8907aa294451389f501c61b4a09ac1350b6d18664b984d48bfb258c60b886e8ba311b41be893f0ace2b6a2e6c24d082a16fe107843b049908160288204870b11841c241438b36050a2dec8470de626744ea88888b771cf41e045b58eca26e44448c29108d16863ae883d0e4626ba2cec1950d31165e3758997110216fc41f45538aa621122c0c5811089045e242835903d2275c08b8056810301840408c6c8b07003417741e5880e10c40a581e516f1160637888870b7e266a2bfc90d121d15ce2b98425084e2b8a2b9ca9308462a722b4c96305b224e22a9c6f1110e27544cd44b989720d8a2a5c4b516c5151e1a48362899b21a40ca873889830eec57744bb832a1d0225cc05516a512be65e895a89530b74253ccbf081d124e27f85a116cd0b961d386488117170c047808a842f09745eb4215842e085420f82e50021057e46b88a081170ba4045843d02be0e52246c81b102e2d243ee4469935e31644d444498e2e22ac45381ff10950bd6174842081172f1c2e1808b18c5001e00382f488831004322443d86e224b221cc267016d0f3e08483ce839301740e443a1804e2baa1cecbc117860e741d087368867173418e805317e2189a0d3c1a708610fde029861886e70dcc40d43df809a17f21c9c49f125a2e021bec08d054d066e0b7819a86e7258439f8c2910d9066e0cd814a86ab01d45ee42cb803a125c3d78b0884db1a744b7423d819e0f12113c031078507064b483cb12e1032e2358430811b032c046801d02a902360e080cb00e612e4140808c8383032c00e81c102ab058c20d849d0595032e0aa837d044e032c355835500e612e411e801d0a8e0dc41b98684844f089c1be8790844f09b4148837d00e609b40aa8227050a032c1ef88051006129c3ed422782aa0df406580730866089c21c83f684db0e4c2dc839306fa09b2219c0cb0b0624121c9c39302aa10cc1efc54709360f7a219c07306fa1fea1c9c39308720df40aa8073120a0fde4008209095e0d9c2a3439386fa055406580731006242c39486af0412089c1fb88d508660e64115807517be23e41c9830b05ae34e2219c37d019601cc585880287ef01cc065837d07ee089a1bec4410892032c4c1815506fa01c40aa837d0196007421988910b0210f41cc83e7118d10f6448844100e600741f380110112165c2fb82d7161621044068329105d0df61be85bb03810df60aa81c10c5e070422080cb07ee0df418383a10dc21d545ff892a86fb05540e080cb16160df21fbc63702a90df6448844100e6007434888410e120f9c00880870c6e20340198bff06560b5c1858bdd105d07060658447088225e20aac0cb02aa07041be86ab095210f414883f6887b032c661835486fb055414881c102aa16ec136c07304d9070606584490882260c0aa80cb05221104223837d038216ec4aa437d8882111c2dd87ca8383))))) (q (q (q (ReplayFast.packedGroup 6 0x16e4149409d88ba0a8a04dc55f17be2f9c1638432811f0e9c3fa855f16e5022e08c8056810b247c019874080d321e4062882880bf00ec265404f977617aa026c74d0066249a004c28100120a1c12e8183042612d40ba84530a96087404e83df055224cc0f4842e80130024127818280130a0414780090466002403a808b00d2060c1468213049608d4026804f0cce021402f814302da081424a814a80bf0e144a3404f86ba0132004c08b009a01a414381830426092c11a8bc9009e0564126800906ba199c04781430bca017c08d824103f6045a047cc8907ca16aa045c08f0306092c02681b105ae060c11a804d011601a4125809b003a195c3274069846a0a1c146806902aa11b40c1821304960a340268235050e03642cd8085034600440d283df0b2217a42fc865b18ba196206cc16302e2060c0aa8235051a0a1c109824b01b2068c0d2861d0ace11b41dd865714aa2b1425d87cd09aa0b74135886082e3060c0aa82350ace0a34109824b009a0a1c0b8859b010a194c0d380110b2217e40f7865a834f05b4201814b82962cfc1b941718306058c0aa8075046a0a3414380850ca605c424a841f05ae11840f281d312c9058e0478155850e060c146824b046a2f24034c14d02c6159c0aa80690f9a105a0b8c23504260a1c0b1865302e22eec32c85910caa17e43e1865a82e3096420f4069910a22045cc8888809b0a3c140804c80bf2e9404f85ba809b097402f8c470099017e11a81a704ba013402f821705be0a941b4808500ea08d402f825d009a069c10b82df04260a1c121816d02e2091c0348245174a08fc2f584a103c2188a034c17102da0b7c1788643092e01a40538011063211d40c08484848709740268235034e017c10b82df05e2190c1b48287040a125c1b982d504850dce051824086d308d412e804d034e017c10b82df17920a960a682a485ab07ec62742a5854a25fa10bc21302c6085c042837306d22e7a02fc1a704ba0134109808f042e017a0d3c25d009a311c146823505aa058c0d342d5846a0a3416a81a786f2069c32b88f308761bbc49b8bff0ec10b563bf808f05a90de60d388f305b6249a16ac25d009a311c12e804d1792058c11a82d5029a0de416fc62b05bd0b5612e804d179208d414682d502c605640a685f705ae0de615281a686e716a420f802b17750da624b8495083e01a43d18b8e80bf0dbc02f8bdc85ab19642bc85e90b22184c2f0863c854b104c50e83f913690a5e14b871282ab234446581551199097e01d871a84b314541bc409b811e2f240ac843d04262c24480809b02fe061c08b8240849b05c459c817a848f0f7c2f282428237026c10e86df1675002600482ef0235090e6778ca10781085603984be840b084c10a8bc8834705b40c6820503462dac121814a846b060c118c073054d08560518246841f116c0f741e5889222a20e9c48d03de1c445a4873a834f26c449a89ad0dc6265a0c1c25d00990556467847d0e3905160a281a681df0e4405dc4971285017e12c81d2809b013402f80ef0176058c32040bb809a03bc5fc805f050e0a04152828d051e02ec0aa81e500760d74178818283cb0a1c140804d00be03bc5fc815503ca061c317848483cb0a041478287054a013402f80ef17f202ec146815506fa00ec0f282350b3e0d741be80bb054a18ac178867d0e99079605780ab06ba0fd431582f118f227cc52786d281df017c0268287050203bc16a825f09921264251820f03ca08d40c38a3b0909079607780af099d03be1438281051a017c147837d01de013c15281550c4e02ec0f28215029a294c2a9859b05de197a10ac28d050208d4103861e82ab0e7c05d40ef80be0a1c14082a5042203bc0aa83130c7503be077828705020a3402f8211042a02ea077c28d051e0a1c140804d00be08cc10881e5054a19a41be862701de17fc2cd863881df03bc30c865f08aa068c242421586fa189c3b9866105ba30ba108c37d127d0796140828d009a0794027828700be02ec1cf82f1054a2ef41be82110346197a0f2c28f00be0a1c0268281051a08cc020877f015e02ec17882a5177a0df40d1893f0c56133433e839c83070df4108862b0c6e195a02fc04d03ca04d41ae805e826b0ea4267405f83ca023c026828705020a3c10a8235030e12141a6805f0c96023c02f84b7050e0a0414781e5042a08d40ac804f087a060c204852680bf023c0f281b1009a0a1c140828f042a08d40c38331090a0564146803b087a0c941bd82a508d60df449f813503062404186839100be033405983d51912289c5328b8d13e90856152839306fa24fc09a41b1823606c20f2c04d011e013c146828f05020a1c0f28a9f030614dc1c883a90a320104152837d04b224fc1fb41e5811e08541cb83a701cf061c5de404f82c6106c24e8234809b039c5fc804d050e0a0415285d0809b0a0412f804d0cd202ea026c28706fa097c146828f050207940a68163009a08c402782d705de166c1268580809f0a1c140828f051a097c0f2814d02c60134118804f07ad08c61be862b06d1013e0f2825f05020a1c1be817f141a10c422a8662809b0a1c140828d01ce097c29b837d009a013c23941e5850e097c140837d127e10d41b981e505e20b5c147828105de166c2c08597186611142de41e583ca097c1b9828705020df449f82a5086a) (ReplayFast.packedGroup 6 0x14c41f6807d8a76004c54a834b06be0c94126830e80b7028c02d406d87ba0f5202dc35307da0bec17f858b18560eb2009ca0d00da296400980e100b501b60598012808f0c0c54d404598d6140429c8b908027028c00989df00da0114548833500f9011604080dd00da0b341a780451482011c54c810901462844031801313be2a5c2a784f30a0602fc1d78333063502060098c6f13bd01b600989df18de011c54c8a971526028c50880451482018c06e815503c5011e00989df06660ed45488351014628440228a4100c6004c4ef8a97007a03742a784f30a06011c52c831f075e02fc083819e808f028c5088a97008a2904031854f09ee020408e82a2808b004c4ef8333008a037401e40458026277c199803d0026277c0238a9906660d1c54b80f114b20c741f180a314220af416382cd15222a4c1c083010089011e1de845680272a5c0518a110026011c52c805901ca040454c80bd14820ef41ec8a91070201b4516870b07c211ba036c3bd00da0a1406d40bd808e29640808a99014628440728a970546047404084f70551020628880bc808f283405181e315262a5c0528a2d06022a6c54982bf014628441c0801f0242004c010806103262a6408981dd187a0be4023857301022e242ee820d150a04e411441dd870214d428983e90745064e5748b2915c904060518a11152e016408280e507c6049c1528511152214cc572819280ff2e0c549407d858e319c58c4049945a006e08080a31422018400d80e500b2004c01389ff04ba13ec27e8b2707c2138c27a8511006e01fc03e8325064e0dec54882eb15a60af454c804909b9038619981dd13be1394271802100b213f410f8a41141a038210fc067048103860708119077a2dc208ac9ff14590386549801f0146284454c821f020a13ac63681c3145a04545a5405b95260d1c0708a4b06be2a6402d82d194c6277a070ca93024229041a380a314960d7c54c80e113be182401e42a98146284406f8063152e153c0f1c2a5152107760518a11064a0ccc01b89de817b2d2c1a380a31422141c05e81e315162dd40ee856283c7028c508806301fe141c05f83af16960aa454e81e316562a4a0f1c0ff0046007c1a181e28553077c0f48a8b021e2a3a152c2c718d10a8e09080a31949064e5068a92821f01745bd405b868e0f840c98a5907e6043c30181c300b604340cfc0a51459016e54b8021068e00bc0cf805b151607445fb8a9d09a22a3a0cfc341003e13b42a18533075e2b941ec8a90832700841a0801f01462844082805901ca154409381c30a222d2c27e811518da28b2070c0a31422004c0108341003e0f84031810901c60a8c54b83f314b201640708b310aa2143c0d481c30a0a02fc05e83af04d2064c190819f15090a8e0518a1100c60d041e783af07b22a440aacae51016153a051c0a3001a055458a8a92850f2a5c07dc3071535028e0aa8a9301f602bc0518009054602420aac0af152e03ec1438a9081f7091c5c18a93015e03d61358a968157315c4ef40a3814603ec4ef40a3814628b406e815507c20a940558a590a5e144427e806701ea29020e5ca9d03962a2a152c059026229620aac0af02aa2a5c643866682ab05541528a91170e02bc5498287152d0a960aa8b87071a0d7c1a68a9b099e10c42b9808d13090556057815515262e0c151c38f092e127c1684155815e055454b82a505462a42152c0a306622a540558a59015e2a5c192837b145a09ac161855915ba164c54c8535075e0d2c1ed8b270232019c52042a3962a2a4c143c301048d09ae1828a9a84bb039427c89fe84b30404120c0a9145900e61fd803880df094403741ed853209020dfcc73085a32ba0d9c30b090d0646660844e829f1a5403d881c8093139c19e802700b2146c0248125029e06440f681b2830306fc3e8413785e606040c3857314fa2a6c09b8aee849f0df4423424d875e0f52125c937188624ea0f0c1e10dfd091e12c824d111a093c475824704a605341254247848e23b4478845b04ba09ac39088ef050a0ff40c5885684d70a4412ec25d11b2091c47688f104d6337c479426b849a19b4446425d8d5223c403d824d111a091c4768a070ff6337c12a88f2849b091c476825d048e1f1426a829d049a1fea12ec45d11dd093e127885713fa091c47687c5049e215c12e828711e209ac3904287853231d2135c24711da09744f588f3188e0ab433a87fa84bb22341278857051227f4390424f8506093c390425980121e42127c1530497092c126c231188e23ca125c2490ff5091e642837d11e506c613381b0848b088413e40b1875a02c41ea424386fa3222120c459090e13641d884fe847f0534209423582a600243bb42338016059210fca9306822a6210ecae70cb1085e1d3867316120b9c1c740d58c0e035447f421387ce191a102c4b5186205d42a6406f82ea0ffc25a806f0d362ff20f7c43f0ae90796378807b12c507863a0807b0cdd00e661980390899074e16e837e837f1f6421b87d483630ea458f41a781520902028c05100a611d20d2c9fb0f75068e57a84291545066e068801083070d9c5bf417180660c2c4fb416d87f224c20b1c20313a505663fa834b06c1050e2038142826b099c09a415586e2185a0a5c009037d050e10f819a819b012c066412b84c204aa08dcb8f0d4d02c60588bdc81b3)) (q (ReplayFast.packedGroup 6 0x10e027837d025a011c0a6800900860ecc5f9404386ba0124004804f06fa26141ae8047029a010c124884510661b8c40740578312011a027c3f3190d011e02383ab17c1011e004835d07e20fcc02380498ade2db2023c131008e04b41ae80d50efd010e3d280430f81011e1be84350262011c1f8835b06ba089c1bb83c0808f0d744c48133130a22ec493845d07fa12ac37184d5089e0a5414c865d031e1b5c43d40458f9229ea01dc5730b9d001e1428047008a0b4c0038283050200ec01e8525009201640a54049827e0682022c047050600ec0038281007a0d741ac804506de01b2023c00705060a0401d803d00621754022c2ef07ad00ee01d8c2d1a46084a01dc283000e056c0d0803b0b0a179201dc441014e088410980d100ad001e003841b0842126c24e84950806029c02780d101e500b6013833b0091001e023802d06ba0c4c00381fb061a0d64067806308560f0a003c283005a0a14023835d062609fc242806100c6290c18680d108d6079c0c680ad00760ce413380b506fa2f7c00380450792046a031c0cf0cee08f2030cb9303d20f0c067830c80b708d441f4045930a16ac37e8044808f00b4140802f062e00c41de804704890166018849900af09f4023c11f008d01163788963119e32a4663402d84f20d74141828500ae0c5c02282d3079206840ce8b25062a00b41998331061a3054251805917b21d3a02cc1a1033a05240a3800b164a00b4277848507920b4c6088b97023a0a04250805901220e3c09a80b1034e12da02cc059190e0e6426282b707ca1b2202cc1d5096d015e13c83c506de0dd402b82ef0671015e14182850075011e1ae8ba0808b0024018403988b200e2021c6e30f7500f60078164806f1f3c0c040298086253401b8267007a1cdc01484c88087321401b403d8086228c13f8867129e00f440a82a100121ea41048c168087010c4a8803d102a0a742568b6109aa07ac65a404383e200f45b08814807b311c01bc37d12a500a614484b3102a12ac451829d18b2254451d82ac803704f40f3817a802f10440d2401390a22b62000c00114b202cc0098b830035004e0008a59014a005c5168013152a2a4c0148add0002296405980f48053028c508806100262a54161833b0a6214d429d8b270622025c6358067021608dc54c8a41151e00ac5c9827b1499005e51683251526000452c80291532043400b402987e22b4a00bc00114b202cc54b80a31422004c54a8c6d0a0214e41358adc800300a400b8a9100262a540518a110002277c193803700861392000c03d0002004c58a82cf001a03dc022400180262a5400b8a91058200040518a1114820ec413a850b0a561524192832705a101160698283007500f601e8a92808713f40548114807b00a400b8a9100262a54000833d014628440548a2d1536018418180448053005c00dca91152e03ec1234017807a28b40518a1113fe13f42888029002e010c29783e100262a5400d89df066e147c1b2835f04020d340e54017800200f451680a3142201840098a95067a041401380170a5100f603f80a9152e09ac123401780b2005c4ef40298146284406e80e50155000654c804700262a54000833b152600a454b80a314222e2c5488381007a047417f8b15163e003461d8a9b11ca01cc050403d8146048405b4029952e2e2c07d8a908003011c54b8001153200a40318a908053011c54b80fb0003000454e805b151e011c54c8121014600a403e803d039e015c2ee407d808e2a6400f8a93152e028c5088b8b162a2a4461d83810bf500a654c80470242028c02c805d13be2a2c01481d100af047405b403d9532000454e835700b62a3c0818013152a009c0518a1109d613c427484e309c2143401e89df005201f406e80df007629040d4811900ae077c0fa8a8a80fb040c0098a95004e13a42868551021e0f841e38a8a807b040c0518a1101ca146c087812503522a2c15783ea8003016c54781031532004c54a80270146284422a81d700022a4401e89df00b2039403e8b8b1526007c16185f3067e04dc286810f151501f60008a91008e2a5c54c8063971609ac549403d80022a4400bc51f0522315a000c047152e028c50882d70702000400b83970bf5005e02382868003011c54b80fb008e2a5c02d8a8f014628441c082d7000201745458a9b030e299c2108397036d00060098a95004e040c0eb82c1014628441c0801709da13ac19f84f70a5a147428682e1064a0c9c4ef803d007e03740d4810f0a9e2a2c00081bb03322a1202dc0a31422011c54b805b15220e0454c8013152a01f454e813b1726277c0158327171a018c520407d80b62a6408f834b1812011c5428013152a112c0518a11152e2a441c08a9b060e0e5c470405b9532047c1a58c09150a011c54b8013152a2e2c54982c3153600741828b93172e2a745268a390ae62a2c601847902d101260fc81c90a45011e03e8a9900b62a4c0248047152101260248a9880fb2a6403e80498152004c54a834b07da0d7c19b804913bd01f60098a9500b62a4c161833b01020bdc1f6807d00ba2a2c1e3813680fb0d2c0098a9500b62a4c19d82c307da01f428784fb0146284400f802704b213ac0e180a9145a018404980bd0052015c5ca8119151e290414d8b54817b0d2c00983ed06720d7a040c013152a016c54982c30676) (q (ReplayFast.packedGroup 6 0x21ec00487c1015e27f44cb40af8b8e21ea055c0090f82186c3a940a980ca0df414487531066266c614827f10f5019600487b30156019405489668157091c1328c2b03de0182054c66d127a091c16e8d2b0d8d026e3f0808b85061c1a041c96700cb00044b5405788e21352029c37d128d01461be89768097222422c8886808b12ac1fc851719ca281c14e8bcd056a2d84032846508c602aa016c04514fd008662c8020803f048c1f4401b9102054c3bd400b88ca02aa000c009000200345d08057001601445ea400b8002044c08f811900a6012c1f385b9001a068400d8441042609141ea800b05260ccc041401b801a0d7a009c0b10c19000613380010992125441d40018b7200342428009188e321c1cc80af177a31841338c83016602a42208057162a332424b8499092a084c20d8419000a006c16b851f06620aec1df8013000202fc1494001818e0002009c2bb013622840af838280030aec0068477003e0004016808b038211c400940bf990e320c24b800d177a125420c8331077e099c05980af0932015c2428cc90426001415d82d718c20e64004828504ae228401486bd024604a452f408b95ae297c518808b02d500b650f8a191412288c0168a20816f0bd41d6406180c202dc1188984816f311c03040ad99ca31041a2829d04120acc15a8249165e017408280ac80c302dc45a8825053a00243dc82b3056a017403040b7817a095441280b7130102f61be8984816f0a2413f8747185221da058c4230345021620d800d01cd0086010808480c3008403040ad8042071a055c02118e1029e01084da8007008400140a5880e1b32051c39b095102860048b570f81022e576842715bd009e1a5808a804b1bcc22c86f080471e9434180330dfd00861be80090046008409a86308047008c0538027004a2eb42c44027804a0024052802701421ed2013c63104ce009401180a3004e04d464384c911a600a41cc8495193a222c31f40a3975a008a013cc470b8100962b6863080470294011855b188e18c2011c0a50012155c05385550492009c012814d02a615ac20d8cb30ae1008605280a3004600842b08599176217b2053c0a30046009414180a70506028c0558023004a02b45ed828d0b3102b6146859481570a0c0138025192202ac5af85d881570a0c0558c910bc6028c2e580ad001a2eb443940ab804e00945e280aa815b02940518023004a15745ed85608157028c1418023004a029e2ef8bdb0be9029605182850ba60294011802504e102962f782990ba5028e05186310c4a2fd41d48023004e0edc30a40a3814609fc00485d3014a009c0128c910b4a1eea052c023004e00945d787bb0df6015c31640a381460a2c2bb40a3814600242d840a380460084144858f17621884075835505ae009c010802517ca193469c82e90c2102865d6855681372b1c56882b114b9025e1b78b72812710ec123407385161fd45b980731a22026a047c00900f902365ad80df16cd021614e8b61056a07cc03040818b86110a03fc1570285002e00580cc80fb0df43ec4005800a045a039c28b011d019e03d81be80c308246728c4104922cbc1a28105038d016e22c87ba80b3054c0dc405789621324618817d058a15ea027c29911a1010e38682970e3900d619680ec801f016c386400d806a0d7402c8057078a0efc1e883d3014e0184021804f1802019c007800d080222442a28419050209dc04883b916fa12141f68b4508d610e425b4067806a0d7402c8057077e0f441e983c5014e0184021800907ce16e45be848507da2e4c033868501a21dfc14981890575019e0cd809a80af336c02b404f86ba00d402c804f006a029c1ae804304062f54128879f05762e4c1df404f806a0d7402c80a700c20df4623804f04321e6c4c2835b0f3e0efc11e84ab07922df45ec848480c71bfc3a081e118e5018601a835d06b602645618059077e0fb45f08189099d01661b782c880af0d74649401b988e006a027c00901b100d6027835d008600d420d8421093a12546798b9e806b013c1ae8043030e05fc0c4816117f200fc1fa80af074e013c02183f507320f9c0d0800906ba1a3c23b8001013200d402c8057011a1804512405994b6278c0728a1480af015c4c989ee80af021402b8033035a1e9403d8a1880af1cb439986ff05b2327201ac035011a1bc436e86bb0cde0c2c4f78ab3035a2b2201acab7159627c45158c0f039a00d2026c04d0da5013e1f68b7300ae02642678be1145e0614027405796e6047c08c805707da0f9c00485b903420164031805100c212146328293093a09f2030c3e706ba16e40d080090086046408f811d052609f424e80610831018e1f385b90342015c004889116e6012c08c811f00c501661ae85b900820f9c0d0805707da00244108043086a30c4517837d00b22dcc08c811f023a0624030889100c7091414940618b5a02da02bc20316e6047c095404f80a21212024c45d0f75011e0a7877680870fcc1f8804f06ba1e7c024804300ae08e40f480990572011c07c804f00c20a0c0884061803a0a9c02cc01d0b2215e432c861302e218f202bc35d0f3e010c02381bd06b6013c2428bf7003a06141be821c80870d741ad804900ae04c4099804300120f9c2dc81a105261b5c3018cdd0979010e096835b009e011c0a6837d0086121400483b316f9) (ReplayFast.packedGroup 6 0x11ac186809f168d02d60ba84b5003a2e0c2a686d90a3231da021c01d0012004c05a816702ea05bc58480bb0946036c148828b050a06a40c483fb0346069c0a080428177004c05a816f02ea05cc004801d01760a1411140bb83520bb4008833701860c3205ac01301762e0c0d4818900260b5c21880db09060fec5d980b5047e06320dfc3fb08260ca40d041bd81e22ffc073417b817206aa09ac1a7045102765ff810c802704d404e801303720ba433285b903722e6c16b81bf037a05ec08541bf973605ec09641bd81322e6c5ff80f702f72ce45ea4013826a06e41748131026a06e404e8665013216e400982d701ca2ffc0bd4013853a08dc1578135017a027417e81b905d22e6c41b82ab07ce05e459c8012837719ac1b140e981a20e4204ec56d017a06e404e800d05d204a4006809d003a0b5c10b80e9021e01c45ff811c837302f40498188836f02ac207415b826e0034055818880b7016c0ad41b18736091a01cc3c1007106b61e1803883570f1401c40278056009a0d4c0010131033e1ff84b5019d056e06d8117185204540c180db0356045c06d81ad0232060c0ad806f035106b620b82990916305a0d5c05b12ae02f20d4c89d0311069e105820902050696003814900a2169c0a34043820e082c07c80430475068e08a811701e2316c08c41a1826e054c09c40298052228459b80de833f0f242ea8242833b014400f80e48193032401c419b8c3606220ccc153045e246433d419388420622091c635031100d6091803480cb0df4032418986fa25fa025c37d009501a61be806880370df400d402386fa008a023c37d008d00961be8024809f0df4027400f86fa003a021c37d008501361be804c80c70df4031418786fa07820c2c37d0495060e1be87d683030df44bd417f86fa18120bec37d0b9105ee1be867082e30df42b3416b86fa2bc20b4c37d1159057e1be870482b70df42d9415786fa16ba0aac37d0af1053e1be863282970df44c5414986fa20a20a3c37d10f1050e1be87bc827f0df4429413d86fa234209dc37d101d04e61be8732826f0df43d2413186fa249a096c37d113d04a61be893a824b0df4497412186fa1b9208ec37d0de5046e1be866e82330df43c5411786fa1dea08ac37d0eed044e1be87b082230df43a0410f86fa1d92086c37d0eb1042e1be871c82130df4431410786fa1c4a082c37d1111040e1be87e682030df443740fb86fa179a07cc37d0e1903de1be86a481eb0df434c40f386fa1d32078c37d0dfd039e1be868281cb0df436940e186fa1a5206fc37d0d89036e1be898881b30df43b284590ec5016e02d807c81ab076401c40d186de00e2067c2190941033603a80a397ba00e2033c3bf007101960f084bb0fae01ec2ce81e480af182c5ab4007819e001c2b688b0800f033c03388b9188e1fb425680090f02028c03288b311a61c64156845500ae134c00388a4814722dc03288b3113602ac0668c3280cf091c03388b100ca22cc22280cf014622840d8857500c1019e2b680ce80cb033c033889b00121e0445b80650d3e03544af80d081ab033c00088b9116e116403086e300720ff425584d307921bec1428309109a060c1df4065819e000445c80090f020194035806080cb033c62387ed19860192035c1ef048d019e0048781019e17c4109844101aa1a7c03388a105d2192463083a519560e6412f806b0a7a22c206ac0cf116e0a44068c2850e3221341058c17188e11c2067c37d117503361238447087622ec6428060818f0b5c63940bf801a1942050cb69035633aa041c7f5023a0e9c1308a3e8073028401c88ae80cb06c44504039807200243d9403980ca01140328021010600e2032c065103d027621f824680cb311c01cc37d00ca0a4400487c1007224a404e89970ea602c60a98229091e02ac20940af82a619ea055c2db048d027604e8283013a02ac2dc899c815702744af898510f60a245a488c081430a2c032409d80ca0a14032887b013a261421a814d16ae0a3c3e0403980ca00e44ce80a10132265a050c06501420a443a940a1815602c443d403980ca00e44cb8291050a266c3a9887b015e10d40a680a0807302a401c40ab850a019201cc065015600e44cd40af83fe2612032c37d00ca15b44b6409b83a6091a045c2dd048d01960048065011619e43da8123019a02ba045c0650116031c000809b188e02fc416409b818e311c032809b008a1a3204dc0c700ca026c03d80cf1056011602280ac819f2cdc09a8d1681370194503882b024603b45b3832d0135019603288ae819b311c063c065018e0df446040c7818e0df44c840c786fa1b74644801e815f2c3c3b6408b80ca22bc04580af0d8e048c6568870815f00243da8065011621cc45e84930da9022e057808b131e019445e800900421ed205fc26d188102be05f808b00ca34cc457408b817e02bc03287ef105620c40ed808a817f02bc34680090cf2019435080210db502be11880af188e1b72057c23112d602bc1418c470ea502be0328009015e1ed40ed8782815f019406380af017d031e46081db132102fe12d80bf03b600a403d8a0f186d02fe03288bf114201ec6578d2b192e053416b8399083902be30d80a9888a091a032c065015e129410a80a8815f0a2413f80af130a02763a9887b013a266a058c00913fa1f02057c75304fe)))) (q (q (ReplayFast.packedGroup 6 0x4e004800302960a2412981890026044c0888153002a004413f856502010056001814b04a60624004801302260a2408881530cce0eb453c4013802a199c00940158296000c129828b002a000c0a582530312022c001828906ba0104178804d13b500560a58003040618a4099818901160024144816b002a0fd45c98bd4802b000c0088c9a8027052c00182530312022c144828b0012080c1c4818706fe0e0c253801502a60544244849106d60db40dc8157014e06340b184fb02ce025408a400b8512000e005814b000e002c0098053004e011c06d802508b201ec117802905320a7c07d8cb71a5601dc5d48191091e006422682c10742000c2848521032e122c5d880c109a500a626a848b196d009606d80f5004a0a6427f81ed090e136405c8309013d009e00580130506009c08d80250d15009e004805301b60174672814300260a0c03d80f301760522009c00901b6004c0c4802908b202a423d40138052015c02582850026009c09b810903da13fc05c82c90196336c0d5402788b2018c14c848709aa06cc26c830909160f24013826e80c70a14148810680af03dc025c2850096004c0968029027e036c22c81951622113c22888c5091e0c241e4802704e5013e3df80da8097036c3df802880270a4406d804b005203cc027801300ae0fec0914057809600a422c818a809f036c0ff80bc80970a1409f800b00520a4408381f1009611fa01ac1130ede026a014c00b011e002c09e8285020a013c082820b052233ac5ab8899021d004e1428211001600d401481a70522018c0098057049d004e01481a7006a08441488065002603e2032c1a704220084031c0130215017622c80da80af015c08740358052002c082813f0042040a014c0650016002403e80850229002e0048143000e00a40058b5704160284079402980520a140a34029806a014c69580e48017001c02e8035050600a403188730016026469580f48017040c1088c4119ca281c5e680ad16c20ad41e6807900150266141887301de05346518099036206e4253818880c7038c014c28300ba05a4148802880bb001c004805d0226018c088828302020a4406f406380ba0024089800d031200d4057405d8012050c003806304d20f8401a84770532037427f80b901fe01ec08c805c81ff0e1c66983670912236c01c40dd801a06241f0847701ba2d5c0a9805d841632b45b484ff19d6017407f81c503ee137c0934063801a062401a8063050a0a44083800d0219018e01a80091a5619ec07a81530506018a086c0af031103de148810a806b001c0238035052200d4079828505ae03bc0a68153032503be5ab8146806b03bc029810d05ae03cc00480f7006a050a08cc0f500fe082c0504035806a0392086c0e100a503de00487b5024204343b88caf0d6a0622077c0090506050c077810101bf124c06f40ef8506051c071c00902862d9c03d817c81c300340458188806b01ec01a407f96ae01fc11740d381a606aa065c1ab0f6e00e2063c2250276068412440c398aa062205dcc55031208bc0a6822b091606440d7818f02ee1b5c05c80eb0842031c06f40b581c2008407b409f879206b204ecc3301b5025e50e80da810b1f1c06d4083813a049203fc0f500f60402017c02f035501b608a829d023101a60f880a9090100de03e80bd006e083a032c0090231016e05e81711679011e0048142808702f40c48093051200240c48011008615d405e4043821e315403e4027817206b200ec01116cd006e02d80f080231634008828b00120a240c3827f0036036c02d8065001a0c8c0c4401b803609fc145807b01ea055400880090512061c06d8065185214fc02380bd13fa01bc0c4401b84fe004414580090512044c06f801b03d6040401380e30039009e145800900220a240c38bcb01b500760c380650369006e004801102260a2c13f8101041618a414a8289030e004e60b80da80231fd403a88ff0106025a007c3fb082630cc0548180800b001400882e900260b9c007801d06c20d241a6843102de19ca008c189015206240028013003a002403e80110a32161c499845f049e006c02282890279006e0028011003a2ccc584800900fa06240c088c2802300140048189001e004c0088181001201f4171801d0ce60e9c202816f01de01d41c58be319ce093a008c2e3000a002403e800f0026007433983a702de01fc0778ced0209003e0028665031202a40a54005800a010c62b800900260b5c5c182cb001e00340c4851916662e3c06d8011050606fc0d58067004e05cc065401181b6034c0a2801b0355003e0098b83059600140218c5705ae20dc5cd8ba1001e00440c4851916662e3c0338c3f01b6006e1fd8009037e176c2094011906e027c5d0879f00ce02fc4b9821102be135a007c005106e2e840098b830596003c0c4801307fe0212007c00905ae102c28c8b33171e019c06d8283037d001604f800900260b5c174833106b20d740c480db07f62e0c4b982cb00da019c002841300220a0c0cf800f1a2a001a008c06900a100160098b8305960ba40c480db07f60b8c00e82d7051209fc5ea8b13000a00443d78499047e1cba002c01304fe0a241ac81fd0012080c17480db05ae021c0958295000a03cc103818907f6104c60b801a813f004c23380b5003a0b8c10d8175096a2e0c4cc84311266) (ReplayFast.packedGroup 5 0xa1400b8011026100760c480ab012d00661418042802f062405580110081004e0088189003e04c2002c0190006003c00b8013042206e4233800519e9006600e8017053200440c480db07f6004c0db8108802f000c03880130012050c0a3801d092605f400b401380120a0c14280110026006409b815b037900660c480190506004401280b1018d00960c480190006066c0dc84671239006614180f280270094141828501e6007400c8012804b002401a801d008e00dc14c80270026009408d4047803a0624078806900f900de0088189020e04240bf80ab189100d60a1829101ca00740088189092604240bf801f81560272008c00f000e00d40728011006e057c00f80508087007414c8146806f002400180370506050c0688189123a03ca01bc147001e00dc14c8006806f003c01a8011000e039459b805080230d740a581890152004201ac04705220624142814713fa03ca013c0710005009604682b4803b003c003401b8b8a000a00cc009001e0a540c48019023a039c14c861b016a03d435f89068033062400c80590295006614c800f052a01b408b86bf006d005e079800f000e03940c48003166e014400483a70332050a009c00f0296286c00340118f56036a007c28904fe00440078107001200740784011801e004400c80028023005c0238003001e004400986a30185005e0018159001f005c007802500a203140a4400f84fe005c01380130012000c144828b006a036c00d81a700860b5c174800f0311010e00180db01a2028c03a822d010e0534069857d061206245a1815301b10106026832e807b020c090401784fe005a01ac02706c9005e00980270ea201bc144818901e6009c004814302a6005c5ab817e804f004c0048003051200d43518027096a058c0ba803d014a0592013c0350026000c13f86a30312009c004814302a604d201ac28b00120a2405f8189004e04c4055809702a606f2013c28901e5004e01a80270406004c5de403580060a2406d8009010206240dc81430d6e03ca013c26108da05c401384c100530204001402786ca004e00180190026056200cc7f5074e080c13f8629023e01ca009c00305ca010a005c10f025200cc08e4003800609fc00c8009002611dc005801a8033000c00c802584fe051a00cc0190416014c65b80e4802b01ac05e4013802609840014013804a004c00c8015029a01fa012c27f000500661458002802b000c13f80090226004c001814b0512294c0c18015001a004401e8233051603841778091142d005600480030512004c06d8015022e03c40a68c29006a04541028188802b02f400480030512036c0c1804912ad)) (q (ReplayFast.packedGroup 4 0x151c1b183c701ae015461284c9092a20ec1458009000a160c097809102ca05e401d82b716a200b2009c36505160d8c02a828900bd00462648002801f000c2c68650801b1634001400b84aa000a002c66d00070024007800700160a0c0a38003028600140068299180a10d402d4003829e002c00285b906ca002c002800302ba2c245d58161016d002e004800f000e00440028019001a000c00980d1001604e409b812900360084084868b143604ec06784d10309002e00f8011000a006400680030026034400b801d001600cc00a8022803f001400c800d002e046c027811c802b006c010810701f2033c00a401d8032000c00980d1065e0b5c67a40198026004400b800301a204c40798019007a048416b803301460cac03a830902f603aa00cc0030082013407282d7019a03b200bc00300260344002801705ce323200bc00300260344008801701d2006406480d503560d441f7803f01f9006600180050026034400c8684802f000c00980d1002e0066015802e802f000c04486850009004e0028013001a057c00281a9001a0672009c0f3009e052a008c029000b0044098801d002204c400282850312004c206801905220024197814701e6050c0d78b84800b0624009814d037202a4002800f002e0a0c0a580e51946069200cc0190086) (q (ReplayFast.packedGroup 3 0x2dbc0018ba715b50046030808b01263082004c007001a006400480110116004c030809318661eea009c011002a00340458019073201840498c3302da1d241488c9d0d9d00464118011092e0014620896f079200241e58067007200c405c8b5d10e9003600988111282002400687a68027004c00a4005802e0052001c005037500060008002803330ac00140178756000a00ac4cf0005001e002800680270ea4001400f84ce000a006c005008a2282005cc4700050016001826304fe000c00280b317e9001600180051856080c007848505760d646294005801a000c14583650bae004c19b8331001612e414482bb1636) (ReplayFast.packedGroup 1 0x3c005800700320184001800100d6209c672845d130d000e0028019001a00240308007002225f4411845b053a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19488 : (runProg 6 (evenMask 217) (s19488,get4 s19488 0) p19488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h68 h76 h84 h94 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u100 := (R u84 (R u76 (R u68 Z187 68) 76) 84)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s19488 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5448 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1221 84),Z7059,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u121 Z2541 121),(R Z4488 u100 100)⟩,⟨⟨(R Z464 u12 12),Z5575,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7531,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z4948 u117 117)⟩,⟨⟨(R u7 Z710 7),(R Z5691 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1820,Z3430,(R Z5210 u100 100)⟩,⟨⟨(R u84 (R u68 Z1002 68) 84),(R (R (R Z5807 u43 43) u107 107) u117 117),(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,Z2151,(R Z4208 u100 100),(R (R Z5343 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5474 u43 43) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1280 121),(R Z7130 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z4583⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z5608 u43 43) u107 107),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u63 Z1566 63),Z7598,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4983⟩,⟨⟨Z758,(R (R Z5718 u43 43) u107 107),Z758,Z758⟩,(R Z1922 u117 117),Z3524,(R (R (R Z5249 u43 43) u100 100) u107 107)⟩,⟨⟨(R Z1072 u117 117),(R Z5839 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2259,(R (R Z4280 u43 43) u107 107),Z5368⟩⟩,⟨⟨⟨(R Z297 u72 72),(R Z5499 u117 117),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1388,(R Z7322 u28 28),Z1388,Z1388⟩,Z2674,Z4652⟩,⟨⟨Z625,Z5630,Z625,Z625⟩,⟨(R u1 Z1666 1),Z7672,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5016⟩,⟨⟨(R u65 Z845 65),(R (R Z5755 u43 43) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1995 7),Z3727,Z5275⟩,⟨⟨(R Z1125 u118 118),Z6895,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R Z2344 u110 110) u125 125),Z4343,Z5395⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5530 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z7451 u28 28) u116 116),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u63 Z2840 63),Z4924⟩,⟨⟨Z654,(R (R Z5668 u100 100) u117 117),Z654,Z654⟩,⟨Z1734,(R (R Z7752 u28 28) u116 116),Z1734,Z1734⟩,Z3326,Z5037⟩,⟨⟨(R u84 Z903 84),(R Z5783 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u104 (R (R Z2079 u72 72) u100 100) 104),Z4071,Z5305⟩,⟨⟨(R u71 Z1167 71),Z6971,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2454,(R Z4408 u117 117),Z5423⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5452 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1239 57),(R Z7072 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2556 u117 117),(R Z4504 u100 100)⟩,⟨⟨Z473,Z5584,Z473,Z473⟩,⟨(R u126 (R u94 Z1541 94) 126),Z7577,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,(R u57 Z2940 57),Z4956⟩,⟨⟨(R u7 Z720 7),(R Z5696 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1871,Z3446,Z5217⟩,⟨⟨(R u84 (R u68 Z1010 68) 84),(R (R (R Z5812 u43 43) u107 107) u117 117),(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z4227,(R Z5348 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5479 u43 43) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z7173,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2632,(R (R Z4596 u43 43) u107 107)⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R Z5613 u117 117),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R Z1603 u127 127),(R Z7633 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u57 Z3022 57),(R (R (R Z4993 u43 43) u100 100) u107 107)⟩,⟨⟨(R u76 Z785 76),Z5730,(R u76 Z785 76),(R u76 Z785 76)⟩,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z3550,(R Z5253 u100 100)⟩,⟨⟨Z1076,(R Z5853 u117 117),Z1076,Z1076⟩,(R u76 Z2284 76),Z4296,Z5375⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5509 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1392,(R Z7353 u28 28),Z1392,Z1392⟩,Z2683,(R Z4680 u117 117)⟩,⟨⟨Z632,(R Z5639 u117 117),Z632,Z632⟩,⟨(R u65 Z1694 65),(R Z7691 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z5022 u43 43) u107 107)⟩,⟨⟨(R u65 Z856 65),Z5766,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u104 (R u71 Z2010 71) 104),Z3756,(R (R (R Z5281 u43 43) u107 107) u117 117)⟩,⟨⟨(R u7 Z1137 7),Z6920,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2401,Z4364,Z5401⟩⟩,⟨⟨⟨(R u65 Z418 65),Z5545,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,Z7492,Z1447,Z1447⟩,Z2857,Z4931⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z5673 u43 43) u100 100) u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1755,(R Z7763 u28 28),Z1755,Z1755⟩,Z3382,(R Z5043 u117 117)⟩,⟨⟨(R Z940 u20 20),(R (R Z5791 u43 43) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u57 Z2089 57),Z4092,(R Z5315 u100 100)⟩,⟨⟨(R u71 Z1175 71),Z6981,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z4416,(R Z5431 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5464 u43 43) u107 107),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u57 Z1248 57),(R Z7097 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4547⟩,⟨⟨(R Z491 u66 66),(R Z5591 u100 100),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z7589 u28 28),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R u57 Z2947 57),Z4961⟩,⟨⟨(R u71 Z739 71),(R (R Z5702 u100 100) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1894,Z3471,Z5225⟩,⟨⟨Z1024,Z5821,Z1024,Z1024⟩,(R (R Z2185 u110 110) u122 122),Z4248,(R (R (R Z5354 u43 43) u100 100) u107 107)⟩⟩,⟨⟨⟨Z265,Z5485,Z265,Z265⟩,⟨(R u94 Z1320 94),(R Z7254 u28 28),(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R Z2662 u116 116),(R (R Z4615 u43 43) u107 107)⟩,⟨⟨(R u76 Z588 76),(R (R Z5618 u43 43) u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1614,(R Z7645 u28 28),Z1614,Z1614⟩,(R u121 Z3046 121),(R (R Z4998 u100 100) u117 117)⟩,⟨⟨(R u76 Z797 76),Z5738,(R u76 Z797 76),(R u76 Z797 76)⟩,(R u104 Z1951 104),Z3644,Z5263⟩,⟨⟨Z1088,(R Z5858 u117 117),Z1088,Z1088⟩,Z2310,Z4307,Z5380⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5516,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1425 84),Z7367,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4696 u117 117)⟩,⟨⟨Z644,Z5650,Z644,Z644⟩,⟨(R u65 Z1701 65),(R Z7734 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u63 Z3231 63),(R (R Z5026 u43 43) u107 107)⟩,⟨⟨Z871,Z5771,Z871,Z871⟩,(R u71 Z2018 71),Z3866,(R Z5288 u117 117)⟩,⟨⟨(R u7 Z1145 7),Z6934,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2429,Z4380,Z5406⟩⟩,⟨⟨⟨(R u65 Z431 65),(R (R Z5551 u43 43) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z7513,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R Z2874 u117 117),Z4939⟩,⟨⟨Z680,(R (R (R Z5677 u43 43) u100 100) u107 107),Z680,Z680⟩,⟨(R (R Z1764 u66 66) u100 100),Z7769,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,Z3388,(R Z5052 u117 117)⟩,⟨⟨(R u84 Z948 84),(R (R Z5797 u43 43) u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u121 Z2117 121),(R Z4107 u117 117),Z5321⟩,⟨⟨Z1197,(R (R Z6999 u28 28) u116 116),Z1197,Z1197⟩,(R u104 Z2489 104),(R (R Z4436 u43 43) u107 107),Z5437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z5469 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1274 121),(R Z7118 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z4568⟩,⟨⟨(R u76 Z520 76),(R Z5596 u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u63 Z1557 63),(R Z7594 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u121 Z2957 121),Z4977⟩,⟨⟨(R u71 Z746 71),Z5711,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1908,Z3503,(R (R Z5238 u43 43) u107 107)⟩,⟨⟨Z1046,Z5830,Z1046,Z1046⟩,Z2242,Z4263,(R Z5360 u100 100)⟩⟩,⟨⟨⟨Z293,Z5494,Z293,Z293⟩,⟨Z1358,(R Z7297 u28 28),Z1358,Z1358⟩,Z2668,(R Z4636 u117 117)⟩,⟨⟨Z599,(R (R Z5622 u43 43) u107 107),Z599,Z599⟩,⟨(R u94 Z1635 94),Z7652,(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z3071,Z5007⟩,⟨⟨(R u1 Z817 1),(R Z5748 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1975 u110 110) u118 118),Z3651,Z5271⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5869 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,Z2332,(R Z4324 u100 100),(R (R Z5385 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5525 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1429 84),(R Z7413 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u63 Z2827 63),(R Z4716 u117 117)⟩,⟨⟨Z650,(R (R (R Z5663 u43 43) u100 100) u107 107),Z650,Z650⟩,⟨Z1723,(R (R Z7739 u28 28) u116 116),Z1723,Z1723⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z5032 u117 117)⟩,⟨⟨(R u84 Z892 84),Z5777,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u104 Z2059 104),Z4060,Z5296⟩,⟨⟨(R u71 Z1158 71),Z6950,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2450 u107 107) u127 127),Z4399,Z5415⟩⟩,⟨⟨⟨Z450,(R (R Z5557 u43 43) u107 107),Z450,Z450⟩,⟨(R u94 Z1481 94),(R Z7527 u28 28),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2885,Z4944⟩,⟨⟨(R u94 Z692 94),(R Z5682 u100 100),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R Z1789 u43 43),Z7791,(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z3422,Z5198⟩,⟨⟨(R Z969 u67 67),(R (R Z5802 u43 43) u107 107),(R Z969 u67 67),(R Z969 u67 67)⟩,(R Z2131 u107 107),Z4116,(R Z5328 u100 100)⟩,⟨⟨(R Z1207 u20 20),Z7037,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u57 Z2509 57),Z4464,(R Z5444 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5449 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1226 84),Z7062,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u121 Z2542 121),(R Z4492 u100 100)⟩,⟨⟨(R u76 Z467 76),Z5578,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7532,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u104 Z2914 104),Z4950⟩,⟨⟨(R u7 Z713 7),(R Z5693 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1821,Z3441,Z5212⟩,⟨⟨(R u84 (R u68 Z1004 68) 84),(R (R Z5808 u43 43) u107 107),(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z4216,Z5344⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5475 u43 43) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1282,(R Z7131 u28 28),Z1282,Z1282⟩,Z2619,Z4584⟩,⟨⟨(R u76 (R u68 Z574 68) 76),Z5610,(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨Z1600,(R Z7603 u116 116),Z1600,Z1600⟩,Z3018,Z4985⟩,⟨⟨Z774,(R (R Z5719 u43 43) u107 107),Z774,Z774⟩,(R Z1923 u117 117),Z3545,(R Z5250 u100 100)⟩,⟨⟨(R Z1073 u117 117),Z5841,(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R (R Z2264 u12 12) u43 43),Z4284,(R Z5369 u117 117)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5501,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1389,(R Z7333 u28 28),Z1389,Z1389⟩,Z2677,Z4656⟩,⟨⟨Z626,Z5633,Z626,Z626⟩,⟨(R u1 Z1672 1),Z7682,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z5017 u117 117)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5757 u43 43) u107 107) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1996 7),Z3729,(R (R Z5278 u43 43) u107 107)⟩,⟨⟨Z1129,Z6900,Z1129,Z1129⟩,(R (R Z2345 u110 110) u125 125),Z4348,Z5397⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5540,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1438 84),Z7453,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u63 Z2842 63),(R Z4925 u100 100)⟩,⟨⟨Z657,(R Z5669 u100 100),Z657,Z657⟩,⟨Z1743,(R Z7753 u28 28),Z1743,Z1743⟩,Z3373,(R Z5038 u117 117)⟩,⟨⟨(R u84 Z905 84),(R Z5784 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u104 (R (R Z2081 u72 72) u100 100) 104),(R Z4076 u100 100),(R Z5308 u117 117)⟩,⟨⟨(R u71 Z1169 71),(R Z6972 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2461,Z4411,Z5425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5454,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1242 57),Z7073,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2560,(R Z4508 u100 100)⟩,⟨⟨Z476,(R Z5588 u100 100),Z476,Z476⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z7578 u28 28),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,(R u57 Z2941 57),(R (R Z4957 u43 43) u107 107)⟩,⟨⟨(R u7 Z722 7),(R (R Z5698 u100 100) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1879,Z3449,(R Z5218 u117 117)⟩,⟨⟨(R u84 (R u68 Z1013 68) 84),(R (R Z5814 u43 43) u107 107),(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,Z2171,Z4236,Z5350⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5481,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z7178 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2657,(R (R Z4600 u43 43) u107 107)⟩,⟨⟨(R u76 (R u68 Z583 68) 76),Z5614,(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R Z1604 u127 127),Z7634,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4995 u100 100)⟩,⟨⟨(R u76 Z790 76),Z5733,(R u76 Z790 76),(R u76 Z790 76)⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z3613,(R Z5255 u100 100)⟩,⟨⟨Z1077,Z5854,Z1077,Z1077⟩,(R u76 Z2287 76),(R Z4300 u117 117),Z5376⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5511,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1422 84),(R Z7358 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2735,Z4684⟩,⟨⟨Z635,Z5641,Z635,Z635⟩,⟨(R u65 Z1695 65),(R (R Z7695 u28 28) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z3120 u122 122) u128 128),(R (R Z5023 u43 43) u107 107)⟩,⟨⟨Z859,Z5768,Z859,Z859⟩,(R u104 (R u71 Z2012 71) 104),Z3823,(R (R Z5282 u43 43) u107 107)⟩,⟨⟨(R u7 Z1139 7),(R Z6922 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u63 Z2404 63),Z4371,Z5403⟩⟩,⟨⟨⟨(R u65 Z422 65),Z5546,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,(R Z7502 u28 28),Z1461,Z1461⟩,Z2858,Z4932⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z5674 u43 43) u100 100) u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z7765 u28 28),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,Z3384,Z5045⟩,⟨⟨(R Z942 u20 20),(R (R Z5793 u43 43) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u57 Z2091 57),Z4099,Z5317⟩,⟨⟨Z1182,Z6983,Z1182,Z1182⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z4424 u100 100),Z5433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5465,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1265 121),Z7107,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4548⟩,⟨⟨(R Z514 u12 12),(R Z5592 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u94 Z1547 94),(R Z7590 u28 28),(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z4962 u117 117)⟩,⟨⟨(R u71 Z740 71),(R (R Z5703 u100 100) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1895,Z3472,Z5233⟩,⟨⟨Z1025,Z5823,Z1025,Z1025⟩,(R Z2186 u122 122),Z4256,(R Z5355 u100 100)⟩⟩,⟨⟨⟨Z267,Z5486,Z267,Z267⟩,⟨(R u94 Z1331 94),Z7287,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R Z2663 u116 116),(R (R Z4616 u43 43) u107 107)⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R (R Z5619 u43 43) u107 107),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z7646 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z3048 121),(R Z4999 u100 100)⟩,⟨⟨(R u76 Z803 76),(R Z5739 u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,(R u104 Z1954 104),Z3645,Z5266⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5860,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,Z2313,Z4308,(R (R Z5382 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5519,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u76 Z1426 76),Z7392,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4700⟩,⟨⟨Z646,(R Z5657 u100 100),Z646,Z646⟩,⟨(R u65 Z1703 65),(R Z7735 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R Z5027 u43 43) u107 107)⟩,⟨⟨Z882,Z5772,Z882,Z882⟩,(R u71 Z2021 71),Z3868,Z5290⟩,⟨⟨(R u7 Z1146 7),(R Z6936 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2431,(R (R Z4387 u43 43) u107 107),Z5409⟩⟩,⟨⟨⟨Z436,(R (R Z5552 u43 43) u107 107),Z436,Z436⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7521,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R (R Z2875 u117 117) u127 127),(R Z4940 u100 100)⟩,⟨⟨(R u94 Z681 94),(R (R (R Z5678 u43 43) u100 100) u107 107),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1765,Z7772,Z1765,Z1765⟩,Z3412,Z5054⟩,⟨⟨(R u84 Z950 84),(R (R (R Z5798 u43 43) u107 107) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u121 Z2119 121),(R Z4108 u117 117),Z5322⟩,⟨⟨Z1202,Z7001,Z1202,Z1202⟩,(R u104 Z2498 104),Z4452,Z5438⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5470,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1276 121),Z7122,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z4572⟩,⟨⟨(R u76 Z522 76),(R (R Z5599 u43 43) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1558,(R (R Z7595 u28 28) u116 116),Z1558,Z1558⟩,(R u121 Z2961 121),(R Z4979 u100 100)⟩,⟨⟨(R u71 Z748 71),Z5712,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1919,Z3505,(R Z5243 u117 117)⟩,⟨⟨Z1054,(R Z5833 u117 117),Z1054,Z1054⟩,Z2253,Z4264,(R Z5361 u100 100)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R Z5495 u117 117),(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R (R Z1363 u28 28) u155 155),Z7298,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,Z2669,Z4640⟩,⟨⟨Z609,(R (R Z5623 u43 43) u107 107),Z609,Z609⟩,⟨(R Z1657 u128 128),Z7656,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z3079,Z5010⟩,⟨⟨(R u1 Z823 1),Z5750,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1990 7),Z3663,Z5272⟩,⟨⟨Z1105,Z6889,Z1105,Z1105⟩,Z2334,Z4332,(R (R (R Z5386 u43 43) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5526 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u76 Z1430 76),(R Z7424 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u63 Z2830 63),Z4724⟩,⟨⟨Z651,(R Z5665 u100 100),Z651,Z651⟩,⟨Z1724,(R Z7740 u28 28),Z1724,Z1724⟩,Z3319,Z5033⟩,⟨⟨(R u84 Z894 84),(R Z5779 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u104 Z2064 104),Z4063,Z5298⟩,⟨⟨(R u71 Z1161 71),Z6951,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2451 u127 127),Z4400,(R Z5419 u100 100)⟩⟩,⟨⟨⟨Z459,Z5564,Z459,Z459⟩,⟨Z1487,(R Z7528 u28 28),Z1487,Z1487⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z4945⟩,⟨⟨(R u94 Z695 94),(R Z5687 u100 100),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u107 107),Z7793,(R (R (R Z1813 u67 67) u100 100) u107 107),(R (R (R Z1813 u67 67) u100 100) u107 107)⟩,Z3424,Z5202⟩,⟨⟨(R u84 Z997 84),(R (R (R Z5803 u43 43) u107 107) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,Z2136,Z4192,Z5338⟩,⟨⟨(R u84 Z1215 84),Z7055,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u57 Z2512 57),(R Z4473 u100 100),(R (R (R Z5445 u43 43) u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5450 u100 100) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1232 u72 72),Z7067,(R Z1232 u72 72),(R Z1232 u72 72)⟩,(R u121 Z2547 121),(R Z4496 u100 100)⟩,⟨⟨(R u76 Z469 76),Z5579,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z7568 u28 28),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),Z4952⟩,⟨⟨(R u7 Z714 7),(R (R Z5694 u100 100) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1826,Z3443,(R (R Z5213 u43 43) u107 107)⟩,⟨⟨(R u84 Z1007 84),(R (R Z5809 u43 43) u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z4220 u43 43) u107 107),Z5346⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5476 u43 43) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1288,(R (R Z7135 u28 28) u116 116),Z1288,Z1288⟩,Z2620,(R (R Z4591 u43 43) u107 107)⟩,⟨⟨(R u76 (R u68 Z577 68) 76),Z5611,(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R Z1601 u127 127),Z7604,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u63 (R u57 Z3019 57) 63),Z4989⟩,⟨⟨(R Z779 u12 12),(R (R Z5722 u43 43) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1924,Z3546,(R Z5251 u100 100)⟩,⟨⟨(R Z1074 u117 117),Z5845,(R Z1074 u117 117),(R Z1074 u117 117)⟩,Z2280,Z4291,Z5371⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5504 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1390,Z7334,Z1390,Z1390⟩,Z2678,Z4668⟩,⟨⟨Z629,(R Z5634 u117 117),Z629,Z629⟩,⟨(R u65 Z1689 65),(R Z7687 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3107,Z5019⟩,⟨⟨(R u65 Z849 65),(R (R Z5758 u43 43) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1997 7),Z3752,(R (R Z5279 u43 43) u107 107)⟩,⟨⟨(R u7 Z1132 7),Z6901,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2346 u110 110) u125 125),Z4352,Z5398⟩⟩,⟨⟨⟨(R u1 Z396 1),(R (R Z5542 u43 43) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u76 Z1439 76),Z7458,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u63 Z2843 63),Z4926⟩,⟨⟨Z663,(R Z5670 u100 100),Z663,Z663⟩,⟨Z1744,(R Z7755 u28 28),Z1744,Z1744⟩,Z3375,Z5040⟩,⟨⟨(R Z915 u66 66),Z5786,(R Z915 u66 66),(R Z915 u66 66)⟩,(R u104 (R (R Z2082 u72 72) u100 100) 104),Z4084,Z5310⟩,⟨⟨(R u71 Z1171 71),Z6973,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z4412,Z5426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5459,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1244 57),Z7076,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2576,(R (R Z4520 u43 43) u107 107)⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5589 u43 43) u100 100) u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z7587,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R u57 Z2945 57),Z4958⟩,⟨⟨(R u7 Z723 7),(R Z5699 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1888,Z3469,Z5220⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5817,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z2177,(R Z4240 u117 117),(R Z5352 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5482,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z7217 u28 28),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R Z2660 u116 116),(R (R Z4603 u43 43) u107 107)⟩,⟨⟨(R u76 (R u68 Z586 68) 76),Z5615,(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R Z1605 u127 127),Z7642,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4996 u100 100)⟩,⟨⟨(R u76 Z791 76),(R Z5734 u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3635,(R Z5256 u100 100)⟩,⟨⟨Z1079,Z5855,Z1079,Z1079⟩,(R (R Z2289 u100 100) u107 107),Z4304,Z5377⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5512 u43 43) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u76 Z1423 76),(R Z7359 u28 28),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4687⟩,⟨⟨Z638,Z5645,Z638,Z638⟩,⟨(R u65 Z1698 65),Z7717,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z3121 u116 116) u122 122),(R (R Z5024 u43 43) u107 107)⟩,⟨⟨Z864,Z5769,Z864,Z864⟩,(R u104 (R u71 Z2013 71) 104),Z3824,(R (R Z5283 u43 43) u107 107)⟩,⟨⟨(R u7 Z1141 7),Z6923,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u63 Z2409 63),Z4372,(R Z5404 u117 117)⟩⟩,⟨⟨⟨(R u65 Z424 65),Z5548,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7503,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R Z2872 u117 117) u127 127),(R Z4933 u117 117)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z5675 u43 43) u100 100) u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1761 u66 66) u100 100),(R (R Z7766 u28 28) u116 116),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,Z3385,(R Z5047 u117 117)⟩,⟨⟨(R u84 Z945 84),(R (R Z5794 u43 43) u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u57 Z2093 57),Z4100,Z5319⟩,⟨⟨Z1184,Z6991,Z1184,Z1184⟩,(R u104 Z2485 104),Z4431,(R (R Z5434 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5466,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1270 121),(R Z7108 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z4555 u43 43) u107 107)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5593 u100 100),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1553,(R Z7591 u28 28),Z1553,Z1553⟩,(R u121 Z2955 121),Z4964⟩,⟨⟨(R u71 Z742 71),(R Z5705 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1899,Z3491,(R Z5235 u100 100)⟩,⟨⟨Z1032,(R Z5824 u117 117),Z1032,Z1032⟩,(R (R Z2187 u110 110) u122 122),Z4259,(R Z5356 u100 100)⟩⟩,⟨⟨⟨Z268,Z5488,Z268,Z268⟩,⟨(R Z1338 u122 122),Z7294,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R Z2664 u116 116),Z4628⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R (R Z5620 u43 43) u107 107),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7648 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z3059 121),(R Z5000 u100 100)⟩,⟨⟨(R Z808 u72 72),Z5741,(R Z808 u72 72),(R Z808 u72 72)⟩,Z1957,Z3647,(R (R Z5268 u43 43) u107 107)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5864 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4316,(R (R Z5383 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5522 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1427,(R Z7397 u116 116),Z1427,Z1427⟩,Z2825,Z4704⟩,⟨⟨Z647,(R Z5658 u100 100),Z647,Z647⟩,⟨(R u65 Z1704 65),(R Z7737 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z5029⟩,⟨⟨(R Z885 u20 20),Z5774,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u71 Z2022 71),Z4055,Z5293⟩,⟨⟨(R u7 Z1148 7),Z6937,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2448 u107 107) u127 127),(R (R Z4388 u43 43) u107 107),Z5410⟩⟩,⟨⟨⟨Z440,(R (R Z5553 u43 43) u107 107),Z440,Z440⟩,⟨(R u94 Z1475 94),(R Z7522 u28 28),(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R (R Z2877 u117 117) u127 127),Z4941⟩,⟨⟨(R u94 Z684 94),(R Z5680 u100 100),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1787 u43 43),(R Z7780 u116 116),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z3413,Z5193⟩,⟨⟨(R u84 Z952 84),(R (R Z5799 u43 43) u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u121 Z2126 121),Z4112,Z5324⟩,⟨⟨(R Z1203 u20 20),Z7006,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2503 u110 110) u128 128),(R Z4455 u117 117),Z5441⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5471,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1277 121),Z7127,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2610 u116 116) u122 122),(R Z4576 u117 117)⟩,⟨⟨(R u76 Z525 76),(R Z5604 u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u63 Z1560 63),(R Z7596 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u121 Z2962 121),Z4981⟩,⟨⟨(R u71 Z749 71),(R Z5713 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1920 u117 117),Z3519,Z5245⟩,⟨⟨Z1060,Z5835,Z1060,Z1060⟩,Z2254,(R Z4268 u100 100),Z5363⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z5496,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨(R (R Z1364 u28 28) u155 155),Z7301,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,Z2671,Z4644⟩,⟨⟨Z620,Z5625,Z620,Z620⟩,⟨Z1659,Z7659,Z1659,Z1659⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z5012 u43 43) u107 107)⟩,⟨⟨(R u65 Z840 65),(R (R Z5753 u43 43) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1992 7),Z3670,(R Z5273 u117 117)⟩,⟨⟨(R u94 Z1107 94),(R Z6891 u28 28),(R u94 Z1107 94),(R u94 Z1107 94)⟩,Z2336,(R (R Z4336 u43 43) u107 107),(R (R Z5388 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z5527 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z7446 u28 28),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u63 Z2836 63),Z4921⟩,⟨⟨Z652,(R Z5666 u100 100),Z652,Z652⟩,⟨Z1726,(R Z7750 u28 28),Z1726,Z1726⟩,Z3323,Z5034⟩,⟨⟨Z897,Z5780,Z897,Z897⟩,(R u104 Z2070 104),Z4067,Z5300⟩,⟨⟨(R u71 Z1163 71),Z6953,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2452 u107 107) u127 127),Z4404,Z5421⟩⟩,⟨⟨⟨(R Z461 u12 12),Z5570,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1499 u125 125),(R (R Z7529 u28 28) u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z4946⟩,⟨⟨(R Z700 u110 110),(R Z5688 u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z7796 u116 116),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,Z3425,(R Z5204 u117 117)⟩,⟨⟨(R u84 Z998 84),(R (R Z5804 u43 43) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,Z2140,Z4200,(R Z5340 u100 100)⟩,⟨⟨Z1217,Z7056,Z1217,Z1217⟩,(R u57 Z2518 57),(R Z4476 u100 100),(R Z5446 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z5451 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1235,Z7070,Z1235,Z1235⟩,(R u121 Z2548 121),(R (R Z4500 u100 100) u117 117)⟩,⟨⟨(R u76 Z470 76),(R Z5582 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z7572,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,(R u57 Z2939 57),(R Z4954 u100 100)⟩,⟨⟨(R u7 Z716 7),(R Z5695 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1832,Z3445,Z5214⟩,⟨⟨(R u84 (R u68 Z1008 68) 84),(R (R (R Z5811 u43 43) u107 107) u117 117),(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z4224,Z5347⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5478 u43 43) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1296,Z7142,Z1296,Z1296⟩,Z2623,(R (R Z4592 u43 43) u107 107)⟩,⟨⟨(R u76 Z578 76),Z5612,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1602 u127 127),Z7627,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u57 Z3020 57),(R Z4992 u100 100)⟩,⟨⟨(R Z780 u12 12),(R (R Z5723 u43 43) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1931,Z3548,(R Z5252 u100 100)⟩,⟨⟨(R Z1075 u117 117),(R Z5848 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R u76 Z2281 76),Z4292,(R (R Z5373 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5506,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1391,(R Z7343 u28 28),Z1391,Z1391⟩,Z2680,Z4676⟩,⟨⟨Z631,Z5636,Z631,Z631⟩,⟨(R u65 Z1692 65),(R Z7690 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z5021 u43 43) u107 107)⟩,⟨⟨(R u65 Z854 65),(R (R Z5759 u43 43) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u104 (R u71 Z2007 71) 104),Z3754,(R (R Z5280 u43 43) u107 107)⟩,⟨⟨(R u7 Z1135 7),Z6919,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2347 u125 125),(R Z4356 u117 117),(R Z5399 u117 117)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5544,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z7491 u28 28),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,Z2848,Z4927⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z5672 u43 43) u100 100) u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1746,(R (R Z7757 u28 28) u116 116),Z1746,Z1746⟩,Z3376,Z5042⟩,⟨⟨Z917,(R (R Z5790 u43 43) u107 107),Z917,Z917⟩,Z2083,(R (R Z4088 u43 43) u107 107),Z5313⟩,⟨⟨(R u71 Z1174 71),Z6976,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4413,Z5429⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5462,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1245 57),Z7081,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4524⟩,⟨⟨(R u76 Z482 76),(R Z5590 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z7588 u28 28),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R u57 Z2946 57),Z4960⟩,⟨⟨(R u71 Z733 71),(R Z5700 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1893,Z3470,(R Z5223 u100 100)⟩,⟨⟨Z1023,Z5820,Z1023,Z1023⟩,(R (R Z2183 u110 110) u122 122),Z4247,(R Z5353 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5483,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7251 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2661 u116 116),(R (R (R Z4608 u43 43) u107 107) u117 117)⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R (R Z5617 u43 43) u107 107),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1606,(R Z7643 u28 28),Z1606,Z1606⟩,(R u57 Z3033 57),(R Z4997 u100 100)⟩,⟨⟨(R u76 Z796 76),Z5736,(R u76 Z796 76),(R u76 Z796 76)⟩,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z3642,Z5262⟩,⟨⟨Z1082,(R Z5857 u117 117),Z1082,Z1082⟩,Z2295,Z4305,(R Z5378 u117 117)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5515,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1424,Z7362,Z1424,Z1424⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4688⟩,⟨⟨Z641,(R Z5648 u117 117),Z641,Z641⟩,⟨(R u65 Z1700 65),(R Z7733 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z5025 u43 43) u107 107) u117 117)⟩,⟨⟨Z869,(R Z5770 u117 117),Z869,Z869⟩,(R u71 Z2016 71),Z3854,Z5287⟩,⟨⟨(R u7 Z1143 7),Z6926,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2423 u43 43),(R Z4376 u100 100),Z5405⟩⟩,⟨⟨⟨(R u65 Z428 65),Z5549,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7511,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R (R Z2873 u117 117) u127 127),Z4935⟩,⟨⟨Z679,(R (R (R (R Z5676 u43 43) u100 100) u107 107) u117 117),Z679,Z679⟩,⟨(R (R Z1762 u66 66) u100 100),(R (R Z7768 u28 28) u116 116),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,Z3386,Z5049⟩,⟨⟨(R u84 Z947 84),(R (R Z5796 u43 43) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u121 Z2115 121),Z4104,Z5320⟩,⟨⟨Z1196,(R Z6995 u28 28),Z1196,Z1196⟩,Z2487,(R (R Z4435 u43 43) u107 107),Z5435⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5468,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1271 121),Z7110,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2596,(R (R Z4556 u43 43) u107 107)⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z5595 u100 100),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1554,(R Z7593 u28 28),Z1554,Z1554⟩,(R u121 Z2956 121),(R Z4967 u100 100)⟩,⟨⟨(R u71 Z745 71),(R (R Z5708 u43 43) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1902,Z3500,Z5237⟩,⟨⟨Z1044,Z5826,Z1044,Z1044⟩,(R (R Z2188 u110 110) u122 122),Z4260,(R Z5358 u100 100)⟩⟩,⟨⟨⟨Z269,Z5492,Z269,Z269⟩,⟨Z1341,Z7295,Z1341,Z1341⟩,Z2667,Z4632⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5621 u43 43) u107 107) u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z7650 u28 28) u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z3069 u107 107) u127 127),Z5006⟩,⟨⟨(R u1 Z814 1),Z5745,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u104 Z1963 104),Z3649,Z5270⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5866,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4320,(R (R Z5384 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R (R Z5523 u43 43) u100 100) u107 107),(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R u71 (R Z333 u67 67) 71) u72 72)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z7408,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2826,(R Z4712 u117 117)⟩,⟨⟨Z649,(R Z5661 u100 100),Z649,Z649⟩,⟨Z1712,(R Z7738 u28 28),Z1712,Z1712⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z5030⟩,⟨⟨(R u84 Z891 84),(R Z5775 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u71 Z2023 71),Z4059,(R Z5294 u117 117)⟩,⟨⟨(R u7 Z1149 7),Z6940,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2449 u107 107),Z4392,(R Z5413 u117 117)⟩⟩,⟨⟨⟨Z446,(R (R Z5554 u43 43) u107 107),Z446,Z446⟩,⟨(R u94 Z1479 94),(R Z7525 u28 28),(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2878,Z4942⟩,⟨⟨(R u94 Z686 94),(R Z5681 u100 100),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1788,Z7781,Z1788,Z1788⟩,Z3415,(R Z5196 u100 100)⟩,⟨⟨Z958,(R (R Z5800 u43 43) u107 107),Z958,Z958⟩,(R u121 Z2128 121),Z4115,Z5325⟩,⟨⟨(R Z1205 u20 20),(R Z7025 u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2507,(R Z4456 u117 117),(R Z5443 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5473 u43 43) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1279 121),(R Z7128 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2611 u118 118) u122 122),Z4580⟩,⟨⟨Z531,Z5606,Z531,Z531⟩,⟨(R u63 Z1562 63),Z7597,(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u121 Z2963 121),(R (R Z4982 u43 43) u107 107)⟩,⟨⟨(R u71 Z751 71),Z5715,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1921 u117 117),Z3521,(R Z5248 u100 100)⟩,⟨⟨Z1070,Z5838,Z1070,Z1070⟩,Z2256,Z4272,Z5367⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z5497,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z7310 u28 28),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,Z2672,Z4651⟩,⟨⟨Z621,Z5626,Z621,Z621⟩,⟨(R u1 Z1663 1),Z7667,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5015⟩,⟨⟨(R u65 Z843 65),(R (R Z5754 u43 43) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1993 7),Z3725,Z5274⟩,⟨⟨(R u94 Z1119 94),Z6892,(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R (R Z2342 u110 110) u125 125),Z4340,Z5390⟩⟩,⟨⟨⟨Z387,(R Z5529 u100 100),Z387,Z387⟩,⟨(R u84 Z1435 84),(R Z7450 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u63 Z2839 63),Z4922⟩,⟨⟨Z653,(R Z5667 u100 100),Z653,Z653⟩,⟨Z1729,(R Z7751 u28 28),Z1729,Z1729⟩,Z3325,Z5036⟩,⟨⟨Z899,Z5781,Z899,Z899⟩,(R u104 (R (R Z2078 u72 72) u100 100) 104),Z4068,Z5301⟩,⟨⟨(R u71 Z1165 71),(R Z6961 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2453 u107 107) u127 127),(R Z4407 u117 117),(R (R Z5422 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z462 u12 12),Z5574,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z7530 u28 28),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z4947⟩,⟨⟨(R u7 Z707 7),(R (R Z5689 u100 100) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u107 107),(R Z7817 u116 116),(R (R (R Z1816 u67 67) u100 100) u107 107),(R (R (R Z1816 u67 67) u100 100) u107 107)⟩,Z3427,Z5206⟩,⟨⟨(R u84 (R u68 Z999 68) 84),(R (R Z5805 u43 43) u107 107),(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,Z2145,Z4204,Z5342⟩,⟨⟨(R u84 Z1219 84),(R Z7058 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u121 Z2535 121),(R Z4484 u100 100),(R Z5447 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19488 ok19488)
