import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s19718 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14630420504) (lf 286725) (lf 286725)) (node (lf 8486322024707295297670) (lf 8855464086054305038408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698520779) (lf 675614717875765256) (lf 14698520779) (lf 14698520779)) (lf 3195139)) (node (node (lf 42334217805837) (lf 1008892084881096732) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124835161333678096) (lf 1080987063388209238) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 8855446076609906966672) (lf 3195205)) (node (node (lf 29139004497941) (lf 1035947772606201900) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819194011) (lf 1103464381473275916) (lf 12819194011) (lf 12819194011)) (lf 123709958095056) (lf 1026906483658555403)) (node (node (lf 6375596055) (lf 1080962874669400116) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 1103496268921569316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 62129856897103) (lf 125358956118023))) (node (node (node (lf 7158066364012550996100) (lf 131956025983000) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994466657705893576714) (lf 112158239801420) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121510062301381) (lf 765688909446594572) (lf 121510062301381) (lf 121510062301381)) (lf 3162383)) (node (node (lf 7527046286980775231620) (lf 1026906485001322524) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174686353) (lf 139653279334500) (lf 16174686353) (lf 16174686353)) (lf 8120885321) (lf 3457381)) (node (node (lf 100615985488019) (lf 8855256909476329340980) (lf 100615985488019) (lf 100615985488019)) (node (lf 12684992669) (lf 1103469879568367636) (lf 12684992669) (lf 12684992669)) (lf 195720049893444) (lf 819754097556504628)) (node (node (lf 87046201075363972919820304) (lf 8265060184905422045248) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840311429) (lf 134702523875376) (lf 125907840311429) (lf 125907840311429)) (lf 1974385) (lf 131950724448368))) (node (node (node (lf 13221601413) (lf 139654083772440) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510458380) (lf 123151745466452) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448519) (lf 828759098391920660) (lf 14027448519) (lf 14027448519)) (lf 3326247)) (node (node (lf 1140957193) (lf 1144013272941756460) (lf 1140957193) (lf 1140957193)) (node (lf 169328347742228) (lf 1144040764490956900) (lf 169328347742228) (lf 169328347742228)) (lf 122610245066907) (lf 3375481)) (node (node (lf 10671595675) (lf 1144026467618357300) (lf 10671595675) (lf 10671595675)) (node (lf 17114325151) (lf 1103469879702585366) (lf 17114325151) (lf 17114325151)) (lf 127008828350631) (lf 1080963973643681803)) (node (node (lf 2885984291) (lf 119859653312576) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 1507432) (lf 1646665) (lf 1646665)) (lf 2007267) (lf 119858310512664))) (node (node (node (lf 9740205143286557491204) (lf 981883685282676764) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228243495) (lf 139653009899604) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573325) (lf 936849889374634032) (lf 123709085573325) (lf 123709085573325)) (lf 3424565)) (node (node (lf 14027071633) (lf 1144026467081486380) (lf 14027071633) (lf 14027071633)) (node (lf 135802505339063) (lf 1103458883646619656) (lf 135802505339063) (lf 135802505339063)) (lf 140202833862875) (lf 9328836632)) (node (node (lf 121506840682651) (lf 1026940573888315444) (lf 121506840682651) (lf 121506840682651)) (node (lf 869299194305052832) (lf 12349341728) (lf 869299194305052832) (lf 869299194305052832)) (lf 66528037642341) (lf 14630420491)) (node (node (lf 11611185285) (lf 109959216529480) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874249) (lf 1103496271471706186) (lf 57729796874249) (lf 57729796874249)) (lf 25233924200) (lf 105558888153112)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948912214040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589991) (lf 1035937873511891016) (lf 12416589991) (lf 12416589991)) (node (lf 8043708269824413548682) (lf 936849886690279432) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3318163)) (node (node (lf 95117487743109) (lf 85769960718364) (lf 95117487743109) (lf 95117487743109)) (node (lf 132503030849709) (lf 1080989262411497558) (lf 132503030849709) (lf 132503030849709)) (lf 5704818709) (lf 3342663)) (node (node (lf 99516339626131) (lf 8486511174787770613804) (lf 99516339626131) (lf 99516339626131)) (node (lf 104466222497946) (lf 90169349013516) (lf 104466222497946) (lf 104466222497946)) (lf 123709823778976) (lf 810742494416699403)) (node (node (lf 14966595743) (lf 100061330178102) (lf 14966595743) (lf 14966595743)) (node (lf 55530505183301) (lf 12349390886) (lf 55530505183301) (lf 55530505183301)) (lf 16175194319) (lf 14630871160))) (node (node (node (lf 2483101701) (lf 1035951066443415576) (lf 2483101701) (lf 2483101701)) (node (lf 11611234467) (lf 8855446073854818779212) (lf 11611234467) (lf 11611234467)) (node (lf 990904631520952460) (lf 936849886958714892) (lf 990904631520952460) (lf 990904631520952460)) (lf 3293455)) (node (node (lf 1302673) (lf 1144040759659118620) (lf 1302673) (lf 1302673)) (node (lf 1482931) (lf 131956026048624) (lf 1482931) (lf 1482931)) (lf 8120967253) (lf 3178857)) (node (node (lf 819742003734659206) (lf 981890283963154484) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1432179319744348190) (lf 1103478675661520916) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 134155788370084) (lf 98961684070411)) (node (node (lf 123708011454623) (lf 1008911876090396736) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026932878448541828) (lf 1103496269726875696) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 62129454063665) (lf 774704900767711256))) (node (node (node (lf 73735) (lf 7527046286976412385308) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 8053768276) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 999900282278887444) (lf 14966972619) (lf 14966972619)) (lf 3391789)) (node (node (lf 3288473609) (lf 7527136367765052981292) (lf 3288473609) (lf 3288473609)) (node (lf 101716973625493) (lf 1080990362460094566) (lf 101716973625493) (lf 101716973625493)) (lf 999920078253867162) (lf 3473785)) (node (node (lf 14698127515) (lf 1026919677798547508) (lf 14698127515) (lf 14698127515)) (node (lf 1581121) (lf 134702523662358) (lf 1581121) (lf 1581121)) (lf 135805189808295) (lf 1026926274868150283)) (node (node (lf 11476983971) (lf 1080969471739166784) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 1103490773510832196) (lf 57729796874311) (lf 57729796874311)) (lf 2023635) (lf 139649519812632))) (node (node (node (lf 900799099506311300) (lf 8855247889082935050268) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702695) (lf 139653278367828) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353743) (lf 936856486981271620) (lf 132506252353743) (lf 132506252353743)) (lf 3359031)) (node (node (lf 1543675923) (lf 1026915279752036396) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 1103472077786349576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 140202699612367) (lf 123151744958475)) (node (node (lf 103914654638221) (lf 139652607934516) (lf 103914654638221) (lf 103914654638221)) (node (lf 4765294659) (lf 1103496268653133856) (lf 4765294659) (lf 4765294659)) (lf 13282160193960349040712) (lf 126450682986507)) (node (node (lf 15369281669) (lf 1026930672914841672) (lf 15369281669) (lf 15369281669)) (node (lf 114912455614601) (lf 13959495760) (lf 114912455614601) (lf 114912455614601)) (lf 16376365244) (lf 105561169854488)))) (node (node (node (node (lf 1597573) (lf 123151745466392) (lf 1597573) (lf 1597573)) (node (lf 11879620745) (lf 112155958083660) (lf 11879620745) (lf 11879620745)) (node (lf 42336231399437) (lf 891787499989942280) (lf 42336231399437) (lf 42336231399437)) (lf 3211529)) (node (node (lf 95118293049477) (lf 139648446414876) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953460909) (lf 139653412601942) (lf 12953460909) (lf 12953460909)) (lf 5839052823) (lf 3211601)) (node (node (lf 98966516703378) (lf 8855473077860397006892) (lf 98966516703378) (lf 98966516703378)) (node (lf 1548469) (lf 12349177868) (lf 1548469) (lf 1548469)) (lf 15369789603) (lf 94563637493771)) (node (node (lf 12819095703) (lf 1080983769551077430) (lf 12819095703) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 1103496269055787046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 17114718439) (lf 123153356161035))) (node (node (node (lf 4630618117) (lf 1035953265466703896) (lf 4630618117) (lf 4630618117)) (node (lf 1400995) (lf 8855464088253328293964) (lf 1400995) (lf 1400995)) (node (lf 6376005711) (lf 5903633724897170210836) (lf 6376005711) (lf 6376005711)) (lf 3391773)) (node (node (lf 1433739) (lf 6715425585324827770924) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 1026943868396666976) (lf 12282388643) (lf 12282388643)) (lf 8120868889) (lf 3285391)) (node (node (lf 18143619768329) (lf 8486403092794760036404) (lf 18143619768329) (lf 18143619768329)) (node (lf 17114341567) (lf 1103486372243030036) (lf 17114341567) (lf 17114341567)) (lf 61029942616135) (lf 1026919677798285323)) (node (node (lf 123708011454609) (lf 105561170018368) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217785703672605851654) (lf 134703329247300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1657386792259289136) (lf 1026906483658555416))) (node (node (node (lf 1122439) (lf 8486276978811053899804) (lf 1122439) (lf 1122439)) (node (lf 846773498580123788) (lf 126458467762260) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040845519) (lf 7674638250666331865110) (lf 16040845519) (lf 16040845519)) (lf 3178801)) (node (node (lf 5436219409) (lf 864785694508711980) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424645268) (lf 16442785800) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14832853197) (lf 3219847)) (node (node (lf 8043492070650799079562) (lf 139650057011252) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441187619047604256) (lf 134700241584150) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1108012517094375590) (lf 119860189790215)) (node (node (lf 55528894275619) (lf 918844283200045128) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259986953) (lf 13154189380) (lf 57729259986953) (lf 57729259986953)) (lf 1728691) (lf 1008905279020367896))) (node (node (node (lf 352267) (lf 864776895999770652) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 131949449314388) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353741) (lf 936859785516154954) (lf 132506252353741) (lf 132506252353741)) (lf 3375425)) (node (node (lf 14161191059) (lf 119858310856748) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1103486371437723656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1144037465621381278) (lf 9329115160)) (node (node (lf 8117414157133615939724) (lf 1144037462734798900) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13624713411) (lf 1103475378200330276) (lf 13624713411) (lf 13624713411)) (lf 16040878251) (lf 17046339595)) (node (node (lf 10846928735012479320070) (lf 139651399204936) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 110514207752328) (lf 5534689829625983565832) (lf 110514207752328) (lf 110514207752328)) (lf 140203773386943) (lf 1008916274136809496)))) (node (node (node (node (lf 1597579) (lf 8053768216) (lf 1597579) (lf 1597579)) (node (lf 101166211170440) (lf 139651667624012) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912724082885) (lf 7453178237092054122508) (lf 114912724082885) (lf 114912724082885)) (lf 3326217)) (node (node (lf 6346382602072256233604) (lf 1008892086491807772) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132504104607917) (lf 123159933026400) (lf 132504104607917) (lf 132504104607917)) (lf 8120885333) (lf 3318163)) (node (node (lf 47832447000599) (lf 139649520435244) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559213) (lf 1103496267310956556) (lf 12953559213) (lf 12953559213)) (lf 1859779) (lf 1026915279751708683)) (node (node (lf 53328528777241) (lf 1080963974181027894) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311491) (lf 1103478677137915946) (lf 125907840311491) (lf 125907840311491)) (lf 17114718383) (lf 139653278367755))) (node (node (node (lf 11074084997) (lf 1080990361923141656) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 1144040762880344140) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 828750302298767380) (lf 6375989319) (lf 6375989319)) (lf 3277089)) (node (node (lf 1695903) (lf 8412526040109193527340) (lf 1695903) (lf 1695903)) (node (lf 1482805) (lf 1144046261780742240) (lf 1482805) (lf 1482805)) (lf 8120770585) (lf 3457393)) (node (node (lf 2214797333) (lf 8265060178308352278580) (lf 2214797333) (lf 2214797333)) (node (lf 12819292335) (lf 1103496267847827476) (lf 12819292335) (lf 12819292335)) (lf 1612349146718330950) (lf 139650057461812)) (node (node (lf 8265006124671624773776) (lf 105561170034752) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8486430125394151096454) (lf 134704134553680) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132507124760752) (lf 139648445939736))) (node (node (node (lf 1122313) (lf 6715425576528734748700) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 1026943867054456916) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 101166076461092) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3309873)) (node (node (lf 14026940557) (lf 918828887621337132) (lf 14026940557) (lf 14026940557)) (node (lf 170428463505430) (lf 2007224) (lf 170428463505430) (lf 170428463505430)) (lf 14832738461) (lf 98965375057944)) (node (node (lf 1279038238836817932) (lf 1080962874132316212) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557171361) (lf 1103472079396962336) (lf 106115557171361) (lf 106115557171361)) (lf 57731273498697) (lf 119860458258443)) (node (node (lf 12148056227) (lf 1008916274136907848) (lf 12148056227) (lf 12148056227)) (node (lf 4899512329) (lf 1103503967784779846) (lf 4899512329) (lf 4899512329)) (lf 17114783975) (lf 98964099989528))) (node (node (node (lf 1400971) (lf 918820091528314908) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 126458467762262) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 130854232637544) (lf 123709085524113) (lf 123709085524113)) (lf 3506497)) (node (node (lf 14161240211) (lf 94566053756972) (lf 14161240211) (lf 14161240211)) (node (lf 105565532897460) (lf 1103496267042521096) (lf 105565532897460) (lf 105565532897460)) (lf 53332689952801) (lf 918820090991050763)) (node (node (lf 2214846487) (lf 1144039661758087220) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 1103486373316771876) (lf 14161600707) (lf 14161600707)) (lf 15973761194) (lf 126450683002891)) (node (node (lf 12282290339) (lf 119860190183496) (lf 12282290339) (lf 12282290339)) (node (lf 120410416455883) (lf 666607518621007880) (lf 120410416455883) (lf 120410416455883)) (lf 140203706269886) (lf 1080976068271767576))))) (node (node (node (node (node (lf 548869) (lf 123151745450008) (lf 548869) (lf 548869)) (node (lf 11879637157) (lf 1026930674257133640) (lf 11879637157) (lf 11879637157)) (node (lf 13893198019) (lf 828750301493461000) (lf 13893198019) (lf 13893198019)) (lf 3227907)) (node (node (lf 80999653353768227677749252) (lf 1026906483659014172) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124835161333661712) (lf 123153356161110) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 14698569923) (lf 3162439)) (node (node (lf 46731190542357) (lf 1080983768879988780) (lf 46731190542357) (lf 46731190542357)) (node (lf 12013887643) (lf 1103466580496564236) (lf 12013887643) (lf 12013887643)) (lf 123709958095008) (lf 1026906486276390940)) (node (node (lf 10805829787) (lf 1144046258827952180) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 1103503965503078436) (lf 1613893) (lf 1613893)) (lf 1648378493358686254) (lf 125358956118027))) (node (node (node (lf 1089541) (lf 14630715416) (lf 1089541) (lf 1089541)) (node (lf 1342097980609806346) (lf 1026940575498928204) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 114912724033677) (lf 882806691430170636) (lf 114912724033677) (lf 114912724033677)) (lf 3211535)) (node (node (lf 647215) (lf 1144039660147474460) (lf 647215) (lf 647215)) (node (lf 132504104607889) (lf 1080990369036763238) (lf 132504104607889) (lf 132504104607889)) (lf 5839069209) (lf 3506533)) (node (node (lf 819742003734659206) (lf 819754096281436212) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 1103472078591655956) (lf 1564735) (lf 1564735)) (lf 195720049893412) (lf 864790088797028363)) (node (node (lf 87046201075363972785569808) (lf 918839885153534016) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1026932878649893058) (lf 1103489672657010736) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 62129856913489) (lf 139654083772427))) (node (node (node (lf 11074183301) (lf 17046634520) (lf 11074183301) (lf 11074183301)) (node (lf 1351104630041640972) (lf 125351037157460) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966989007) (lf 891813891221798932) (lf 14966989007) (lf 14966989007)) (lf 3162411)) (node (node (lf 2214731789) (lf 819749695819005996) (lf 2214731789) (lf 2214731789)) (node (lf 101716973740181) (lf 1080989262948466788) (lf 101716973740181) (lf 101716973740181)) (lf 122610245001371) (lf 3408249)) (node (node (lf 120407194837147) (lf 98961818550324) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200551833775) (lf 1103472078725873686) (lf 140200551833775) (lf 140200551833775)) (lf 135805726941383) (lf 139650190983179)) (node (node (lf 2886000675) (lf 1008911877701107776) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 134706147819630) (lf 44535120453701) (lf 44535120453701)) (lf 2007251) (lf 1008900880973791256))) (node (node (node (lf 9740205143287027277830) (lf 8264952078723155656732) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449468967) (lf 1035953265466703956) (lf 7449468967) (lf 7449468967)) (node (lf 132505178595533) (lf 1071957878195994672) (lf 132505178595533) (lf 132505178595533)) (lf 3473717)) (node (node (lf 14027202705) (lf 94563772039212) (lf 14027202705) (lf 14027202705)) (node (lf 101717107859607) (lf 1103463281693196296) (lf 101717107859607) (lf 101717107859607)) (lf 123710025195679) (lf 14629928971)) (node (node (lf 86322065875085) (lf 1035947773143072820) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194036617376) (lf 1103489671583268896) (lf 869299194036617376) (lf 869299194036617376)) (lf 62129454227529) (lf 123151745449995)) (node (node (lf 15369347237) (lf 139651399188552) (lf 15369347237) (lf 15369347237)) (node (lf 7047028745) (lf 134703731245130) (lf 7047028745) (lf 7047028745)) (lf 2007261) (lf 1008911876090232856)))) (node (node (node (node (lf 1138821) (lf 8053751832) (lf 1138821) (lf 1138821)) (node (lf 11879637129) (lf 1144040762611908680) (lf 11879637129) (lf 11879637129)) (node (lf 1679437) (lf 999900281473581064) (lf 1679437) (lf 1679437)) (lf 3449251)) (node (node (lf 112709673787525) (lf 139648446398492) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953460911) (lf 125352379449430) (lf 12953460911) (lf 12953460911)) (lf 186922681532436) (lf 3162443)) (node (node (lf 99516339626117) (lf 1008900882584829996) (lf 99516339626117) (lf 99516339626117)) (node (lf 103366039781530) (lf 1103473177566429196) (lf 103366039781530) (lf 103366039781530)) (lf 15504023779) (lf 864785690750451723)) (node (node (lf 10671579287) (lf 1008906378532257846) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 1103486373450989606) (lf 55531042054213) (lf 55531042054213)) (lf 16175194287) (lf 1026943867054456843))) (node (node (node (lf 4630585349) (lf 1080987063388209176) (lf 4630585349) (lf 4630585349)) (node (lf 11611234467) (lf 1008918474770874444) (lf 11611234467) (lf 11611234467)) (node (lf 990906280989720716) (lf 101164465848332) (lf 990906280989720716) (lf 990906280989720716)) (lf 3326223)) (node (node (lf 1433745) (lf 1080949680529866780) (lf 1433745) (lf 1433745)) (node (lf 12148170915) (lf 139654084640880) (lf 12148170915) (lf 12148170915)) (lf 6510256153) (lf 3228009)) (node (node (lf 18143619768341) (lf 864790092555223092) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575607) (lf 96766955749396) (lf 12953575607) (lf 12953575607)) (lf 1099004218327990436) (lf 98965375320116)) (node (node (lf 106113677893777) (lf 1026926274868314176) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026932878649892996) (lf 114361021104176) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1657386792662138960) (lf 810733698323546136))) (node (node (node (lf 188423) (lf 774704903452196892) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 17046356052) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 101165002719252) (lf 16040714443) (lf 16040714443)) (lf 3440941)) (node (node (lf 5435957257) (lf 864785692092792876) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424759972) (lf 1144046262183395430) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 999920078253801626) (lf 3506553)) (node (node (lf 10671579283) (lf 1035926877187506228) (lf 10671579283) (lf 10671579283)) (node (lf 35738356162593) (lf 1103489670912180246) (lf 35738356162593) (lf 35738356162593)) (lf 1108016365720846534) (lf 139650862153739)) (node (node (lf 8338730055520019054755) (lf 139650862612544) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 108864805060676) (lf 44535120453641) (lf 44535120453641)) (lf 2023603) (lf 918833285130780696))) (node (node (node (lf 1138699) (lf 810733702887145500) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 1080990361923141716) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556937) (lf 936857586492899398) (lf 123709085556937) (lf 123709085556937)) (lf 3408183)) (node (node (lf 10134659219) (lf 1080958476085788716) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1103473177297993736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 140202699612319) (lf 123154631229464)) (node (node (lf 6936696433977169445004) (lf 8486511179185817124916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5033730115) (lf 134700912672800) (lf 5033730115) (lf 5033730115)) (lf 13282196222757368004680) (lf 131948912214027)) (node (node (lf 125905692565637) (lf 1035937872303800392) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455598217) (lf 1103512764549021776) (lf 114912455598217) (lf 114912455598217)) (lf 140204310388959) (lf 139650862153752)))) (node (node (node (node (lf 1204359) (lf 125351037157400) (lf 1204359) (lf 1204359)) (node (lf 12416491657) (lf 1008918473160163404) (lf 12416491657) (lf 12416491657)) (node (lf 44535388872717) (lf 936823496263729160) (lf 44535388872717) (lf 44535388872717)) (lf 3227913)) (node (node (lf 112710479093893) (lf 1026940572277702684) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879686289) (lf 131949449314390) (lf 11879686289) (lf 11879686289)) (lf 52232641372183) (lf 3342673)) (node (node (lf 98966046916740) (lf 1035922480349102124) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548461) (lf 1103486371706159116) (lf 1548461) (lf 1548461)) (lf 1892579) (lf 119858310512647)) (node (node (lf 14966841503) (lf 1008906380142968886) (lf 14966841503) (lf 14966841503)) (node (lf 97926681079912863791333380) (lf 1103503965637296166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911055) (lf 139653009899531))) (node (node (node (lf 4630814725) (lf 1080989262411497496) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 1026932873280389196) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 6493929535256949604372) (lf 7449747535) (lf 7449747535)) (lf 3440925)) (node (node (lf 1695883) (lf 7527082324569524437036) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 8855473106447699329120) (lf 12282388627) (lf 12282388627)) (lf 8120967241) (lf 3342703)) (node (node (lf 2214797335) (lf 918833285667848244) (lf 2214797335) (lf 2214797335)) (node (lf 140200686117047) (lf 1103489670777962516) (lf 140200686117047) (lf 140200686117047)) (lf 61029942616103) (lf 1080962874132037643)) (node (node (lf 864779649745649808) (lf 139650862317632) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 127007083520195) (lf 13154844740) (lf 127007083520195) (lf 127007083520195)) (lf 132507191877809) (lf 1035913683047514136))) (node (node (node (lf 1237127) (lf 8855211860285916020764) (lf 1237127) (lf 1237127)) (node (lf 846771849111306380) (lf 131956025983060) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712209) (lf 101165136936982) (lf 1712209) (lf 1712209)) (lf 3211569)) (node (node (lf 9731940489) (lf 900814489111822380) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 16442884116) (lf 1499191) (lf 1499191)) (lf 14832853149) (lf 3416479)) (node (node (lf 1286173) (lf 119858847727668) (lf 1286173) (lf 1286173)) (node (lf 175926222913568) (lf 1103512760656707606) (lf 175926222913568) (lf 175926222913568)) (lf 1108016365720617126) (lf 119860189790219)) (node (node (lf 55528894341157) (lf 1144026468960534600) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874309) (lf 1103512763743715396) (lf 57729796874309) (lf 57729796874309)) (lf 1108019663920054450) (lf 1026919677798285336))) (node (node (node (lf 614411) (lf 864776898415689756) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 139654083772500) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556881) (lf 114361558171728) (lf 123709085556881) (lf 123709085556881)) (lf 3408193)) (node (node (lf 10403111059) (lf 1008900880974135340) (lf 10403111059) (lf 10403111059)) (node (lf 12416639157) (lf 1103489669972656136) (lf 12416639157) (lf 12416639157)) (lf 1144036915530023070) (lf 774704900767711243)) (node (node (lf 8117414155484147122316) (lf 8486529193584326639668) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161584323) (lf 1103478676735262756) (lf 14161584323) (lf 14161584323)) (lf 16040681643) (lf 14630436875)) (node (node (lf 10847144907794593103878) (lf 1008926176720977992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114362699792520) (lf 5903624711100845686792) (lf 114362699792520) (lf 114362699792520)) (lf 140204243271902) (lf 109959216431128)))) (node (node (node (node (lf 1335443) (lf 17046355992) (lf 1335443) (lf 1335443)) (node (lf 101166882275464) (lf 1008918473160179788) (lf 101166882275464) (lf 101166882275464)) (node (lf 121510062301387) (lf 693631315408535564) (lf 121510062301387) (lf 121510062301387)) (lf 3178765)) (node (node (lf 7526974222789667537028) (lf 1144037461124186140) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132503030833297) (lf 1035953273251348580) (lf 132503030833297) (lf 132503030833297)) (lf 5839167513) (lf 3490145)) (node (node (lf 84022336846697872777953286) (lf 7084369478396991160372) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559197) (lf 134699570495500) (lf 12953559197) (lf 12953559197)) (lf 1859747) (lf 1080958476085461003)) (node (node (lf 53330676293661) (lf 900825484228100160) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840344261) (lf 1103496269324222506) (lf 125907840344261) (lf 125907840344261)) (lf 140203773452495) (lf 126451891093515))) (node (node (node (lf 13221568645) (lf 126451891093528) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 1080976068808933452) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 720657311219318804) (lf 7449731143) (lf 7449731143)) (lf 3162407)) (node (node (lf 1695919) (lf 8486313016404165951532) (lf 1695919) (lf 1695919)) (node (lf 20669964324) (lf 139653010096224) (lf 20669964324) (lf 20669964324)) (lf 122610379350219) (lf 3482023)) (node (node (lf 1677893641) (lf 8486421107193269551156) (lf 1677893641) (lf 1677893641)) (node (lf 12819292319) (lf 134700107366420) (lf 12819292319) (lf 12819292319)) (lf 1612349146718330918) (lf 100061329932299)) (node (node (lf 1008911880453079184) (lf 1026940574693621824) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1035937878814244998) (lf 13960151120) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 132507124760752) (lf 810742494416699416))) (node (node (node (lf 9739988966106397196292) (lf 7084360458003596869660) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228259887) (lf 1035951066443415636) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298454544) (lf 891813892429758502) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3326257)) (node (node (lf 10805715081) (lf 981896880496148524) (lf 10805715081) (lf 10805715081)) (node (lf 170427993604118) (lf 16443228222) (lf 170427993604118) (lf 170427993604118)) (lf 1008927827197264028) (lf 9060384792)) (node (node (lf 1279039888305586188) (lf 98964100268084) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115288670369) (lf 1103473178908606496) (lf 106115288670369) (lf 106115288670369)) (lf 66528037642343) (lf 1026932871938015243)) (node (node (lf 15369281699) (lf 1026930672914825288) (lf 15369281699) (lf 15369281699)) (node (lf 57729259970569) (lf 134703462809670) (lf 57729259970569) (lf 57729259970569)) (lf 17114783927) (lf 139650056749080))) (node (node (node (lf 1663115) (lf 8265060165114212745244) (lf 1663115) (lf 1663115)) (node (lf 62126769446957) (lf 131956025983062) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178546321) (lf 936857581124190278) (lf 132505178546321) (lf 132505178546321)) (lf 3522881)) (node (node (lf 7748434236364146507923) (lf 139649520156716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819341483) (lf 134699302060040) (lf 12819341483) (lf 12819341483)) (lf 1585320401457250336) (lf 85767544340491)) (node (node (lf 4228128799) (lf 8855473082258443518004) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 1103489671851704356) (lf 15235342531) (lf 15235342531)) (lf 15973564586) (lf 131948912230411)) (node (node (lf 15503515811) (lf 1008916275747618888) (lf 15503515811) (lf 15503515811)) (node (lf 13893214411) (lf 5903633718300100444168) (lf 13893214411) (lf 13893214411)) (lf 1148553160883421374) (lf 112158239719448))))) (node (node (node (node (node (lf 548883) (lf 125351037141016) (lf 548883) (lf 548883)) (node (lf 12416508069) (lf 1144039663100264520) (lf 12416508069) (lf 12416508069)) (node (lf 14698537163) (lf 720650714149552136) (lf 14698537163) (lf 14698537163)) (lf 3260675)) (node (node (lf 81000833945388945089052676) (lf 1035913683047972892) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702701) (lf 139653009899606) (lf 11879702701) (lf 11879702701)) (lf 14698569875) (lf 3227975)) (node (node (lf 46732801155093) (lf 119858311135276) (lf 46732801155093) (lf 46732801155093)) (node (lf 104466222563498) (lf 87970325725196) (lf 104466222563498) (lf 104466222563498)) (lf 1013431976714698912) (lf 1080949679992307723)) (node (node (lf 10805829783) (lf 139650057306164) (lf 10805829783) (lf 10805829783)) (node (lf 55530505150531) (lf 134701181108260) (lf 55530505150531) (lf 55530505150531)) (lf 16175194343) (lf 131956025982987))) (node (node (node (lf 872488965) (lf 17047437336) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 119860458618956) (lf 11745468587) (lf 11745468587)) (node (lf 990906280989769924) (lf 891813890684928012) (lf 990906280989769924) (lf 990906280989769924)) (lf 3244303)) (node (node (lf 81605370723245044590002182) (lf 8855473069064303984668) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8855301943827497320592) (lf 126458467909734) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8120885273) (lf 3539301)) (node (node (lf 86871553228934) (lf 7527136372163099492404) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356211759) (lf 1103473178103300116) (lf 35738356211759) (lf 35738356211759)) (lf 195719848296484) (lf 900818886352863243)) (node (node (lf 106113677910173) (lf 105558888316992) (lf 106113677910173) (lf 106113677910173)) (node (lf 918844288368394372) (lf 1103490772168654896) (lf 918844288368394372) (lf 918844288368394372)) (lf 62129856913457) (lf 17046634507))) (node (node (node (lf 13221666949) (lf 6641602571436743295004) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510409228) (lf 126450683002964) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040730831) (lf 909828289731313684) (lf 16040730831) (lf 16040730831)) (lf 3195179)) (node (node (lf 3288473613) (lf 981884785868062764) (lf 3288473613) (lf 3288473613)) (node (lf 99517816152213) (lf 1144046262049177700) (lf 99517816152213) (lf 99517816152213)) (lf 120410684874907) (lf 3424633)) (node (node (lf 10537361555) (lf 119858847711284) (lf 10537361555) (lf 10537361555)) (node (lf 140200551833759) (lf 1103473178237517846) (lf 140200551833759) (lf 140200551833759)) (lf 135805726941351) (lf 105562445086784)) (node (node (lf 11208532131) (lf 1144037463540105280) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 1103496270666399806) (lf 4899528773) (lf 4899528773)) (lf 2007219) (lf 1080958476085461016))) (node (node (node (lf 13490004101) (lf 8412526031313100505116) (lf 13490004101) (lf 13490004101)) (node (lf 7449600047) (lf 1080989262411497556) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573321) (lf 104465953521726) (lf 123709085573321) (lf 123709085573321)) (lf 3506485)) (node (node (lf 7674638256168252833928) (lf 119858310840364) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802102669463) (lf 1103464381204840456) (lf 135802102669463) (lf 135802102669463)) (lf 140202833862863) (lf 123151744958471)) (node (node (lf 121506572230797) (lf 1080983769416859700) (lf 121506572230797) (lf 121506572230797)) (node (lf 869298094524989600) (lf 1103490771094913056) (lf 869298094524989600) (lf 869298094524989600)) (lf 66527500738633) (lf 123154631229524)) (node (node (lf 12148056197) (lf 119860189904968) (lf 12148056197) (lf 12148056197)) (node (lf 114912455614661) (lf 1103512764146368586) (lf 114912455614661) (lf 114912455614661)) (lf 2007229) (lf 1026926274868150296)))) (node (node (node (node (lf 1204357) (lf 17046339608) (lf 1204357) (lf 1204357)) (node (lf 12416508041) (lf 1080973869785677896) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921925) (lf 101164197412872) (lf 44535388921925) (lf 44535388921925)) (lf 3482023)) (node (node (lf 95118293082253) (lf 1080949679992782876) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686383) (lf 139653278367830) (lf 16174686383) (lf 16174686383)) (lf 6376054855) (lf 3195211)) (node (node (lf 810733704834072708) (lf 1144037462197927980) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 104465551409306) (lf 1103475376589717516) (lf 104465551409306) (lf 104465551409306)) (lf 1876195) (lf 900814488306286603)) (node (node (lf 12819095707) (lf 139650191228982) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 1103489671985922086) (lf 55531042086981) (lf 55531042086981)) (lf 140203907735783) (lf 1080987063388209163))) (node (node (node (lf 1409392645) (lf 123153356161048) (lf 1409392645) (lf 1409392645)) (node (lf 1417387) (lf 1144037464345411660) (lf 1417387) (lf 1417387)) (node (lf 5436465227) (lf 7453376395475658784780) (lf 5436465227) (lf 5436465227)) (lf 3162391)) (node (node (lf 1695889) (lf 1144046257217339420) (lf 1695889) (lf 1695889)) (node (lf 12148170899) (lf 17047437432) (lf 12148170899) (lf 12148170899)) (lf 8120868937) (lf 3309929)) (node (node (lf 13745439023113) (lf 1144019870548492340) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575599) (lf 134702523645972) (lf 12953575599) (lf 12953575599)) (lf 134155788124324) (lf 119858847449095)) (node (node (lf 123705863938193) (lf 1035933474257272896) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687899719) (lf 1103503966308384816) (lf 56630687899719) (lf 56630687899719)) (lf 1657386792662138928) (lf 864776894657298456))) (node (node (node (lf 319495) (lf 981879287236100124) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 123159932829780) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 828750302432985110) (lf 14966972615) (lf 14966972615)) (lf 3457325)) (node (node (lf 3288604689) (lf 864785692227010604) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424759956) (lf 139653412749414) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 990912328639266970) (lf 3539321)) (node (node (lf 14698143899) (lf 1080962874132299828) (lf 14698143899) (lf 14698143899)) (node (lf 175926223028272) (lf 107762206408726) (lf 175926223028272) (lf 175926223028272)) (lf 1108016365720846502) (lf 109960223178824)) (node (node (lf 1351717) (lf 8486421118188385828936) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 1103496271069052996) (lf 7047028807) (lf 7047028807)) (lf 1859795) (lf 98961684070424))) (node (node (node (lf 106507) (lf 1144013271868014620) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 126451891093588) (lf 16040468655) (lf 16040468655)) (node (lf 132505178579145) (lf 108864000032838) (lf 132505178579145) (lf 132505178579145)) (lf 3309887)) (node (node (lf 10403094675) (lf 94566053740588) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 1103478674856214536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1008928926708908190) (lf 125351036649483)) (node (node (lf 8117288054694580748428) (lf 8855446060660679245876) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5033746499) (lf 10738270240) (lf 5033746499) (lf 5033746499)) (lf 13282196226605860044872) (lf 9060679764)) (node (node (lf 8412526040113556504708) (lf 1080973869248593992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114362699792580) (lf 134705073422430) (lf 114362699792580) (lf 114362699792580)) (lf 140204310388927) (lf 109956800512024)))) (node (node (node (node (lf 1204363) (lf 126450683002904) (lf 1204363) (lf 1204363)) (node (lf 12416589961) (lf 1080976068271833164) (lf 12416589961) (lf 12416589961)) (node (lf 1495239061920104460) (lf 6272586616372495335436) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3260681)) (node (node (lf 112711552835717) (lf 119857237393436) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686381) (lf 17046634582) (lf 16174686381) (lf 16174686381)) (lf 6510272597) (lf 3424597)) (node (node (lf 810733704834072708) (lf 1144040760732860460) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548445) (lf 1103490769752735756) (lf 1548445) (lf 1548445)) (lf 15504007363) (lf 119858310512651)) (node (node (lf 1318945) (lf 8855464076158700388406) (lf 1318945) (lf 1318945)) (node (lf 112713432342723) (lf 134701315325990) (lf 112713432342723) (lf 112713432342723)) (lf 16040911023) (lf 1080989262411497483))) (node (node (node (lf 9463472261) (lf 125352379449368) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 8855473095452583051340) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 828744804740546580) (lf 5302214727) (lf 5302214727)) (lf 3178785)) (node (node (lf 1695879) (lf 810742496564248620) (lf 1695879) (lf 1695879)) (node (lf 1466531) (lf 1144040764222521440) (lf 1466531) (lf 1466531)) (lf 6510157849) (lf 3408241)) (node (node (lf 1677910025) (lf 918833285802065972) (lf 1677910025) (lf 1677910025)) (node (lf 140200686117039) (lf 1103490770289606676) (lf 140200686117039) (lf 140200686117039)) (lf 57731273252903) (lf 98965375615028)) (node (node (lf 1008894837821505680) (lf 119859653034048) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127007486189767) (lf 134703463465030) (lf 127007486189767) (lf 127007486189767)) (lf 16175186128) (lf 1080949679992307736))) (node (node (node (lf 1368199) (lf 774704905868115996) (lf 1368199) (lf 1368199)) (node (lf 846773498580074636) (lf 14630715476) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 62128917192781) (lf 936831192845123606) (lf 62128917192781) (lf 62128917192781)) (lf 3244337)) (node (node (lf 10805715085) (lf 900814489246040108) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 16443015204) (lf 34638307581975) (lf 34638307581975)) (lf 15101305037) (lf 3383707)) (node (node (lf 18143888187405) (lf 1008905279020646452) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389089) (lf 1103475377529241626) (lf 106115691389089) (lf 106115691389089)) (lf 62129454243941) (lf 119860190339144)) (node (node (lf 55528894275589) (lf 109956934828104) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120437257) (lf 1103492972668338246) (lf 44535120437257) (lf 44535120437257)) (lf 2007269) (lf 1035926877187244056))) (node (node (node (lf 1155211) (lf 1144019868937879580) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 17046634580) (lf 16040452263) (lf 16040452263)) (node (lf 132505178579089) (lf 1071971072872398928) (lf 132505178579089) (lf 132505178579089)) (lf 3440961)) (node (node (lf 14161207443) (lf 1035922479141011500) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 1103490769484300296) (lf 12953526455) (lf 12953526455)) (lf 1843297) (lf 810733704162213916)) (node (node (lf 8117414157133615890572) (lf 8855464075059188760628) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15235326147) (lf 96768029491236) (lf 15235326147) (lf 15235326147)) (lf 15235375275) (lf 123154362794070)) (node (node (lf 10847144912193109417990) (lf 1035947774485250120) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114362699776136) (lf 6493920521460625080328) (lf 114362699776136) (lf 114362699776136)) (lf 140204243271870) (lf 139651399090200)))) (node (node (node (node (lf 1597587) (lf 123159932829720) (lf 1597587) (lf 1597587)) (node (lf 101166882259080) (lf 1035940071327055948) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912724082829) (lf 8781343810401557757964) (lf 114912724082829) (lf 114912724082829)) (lf 3195149)) (node (node (lf 7527046280383705464964) (lf 8486529180390187106332) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460881) (lf 1080989269525135460) (lf 12953460881) (lf 12953460881)) (lf 8120967255) (lf 3514795)) (node (node (lf 84023517438318590189256710) (lf 981884786404933684) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685058221) (lf 9396092940) (lf 12685058221) (lf 12685058221)) (lf 1876069) (lf 94567329103916)) (node (node (lf 53330676293657) (lf 981894682815037504) (lf 53330676293657) (lf 53330676293657)) (node (lf 112713432342661) (lf 134701583761450) (lf 112713432342661) (lf 112713432342661)) (lf 140203773452463) (lf 126453166309478))) (node (node (node (lf 10000375941) (lf 139653412601880) (lf 10000375941) (lf 10000375941)) (node (lf 11068262641749675245580) (lf 139651667918924) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449862223) (lf 828752501322055700) (lf 7449862223) (lf 7449862223)) (lf 3227943)) (node (node (lf 7600842271574581133446) (lf 8855247897879028072492) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 20669964308) (lf 8855473108646722584676) (lf 20669964308) (lf 20669964308)) (lf 121510733373595) (lf 3539313)) (node (node (lf 2214797321) (lf 8855355988668131672116) (lf 2214797321) (lf 2214797321)) (node (lf 17114325175) (lf 9932963860) (lf 17114325175) (lf 17114325175)) (lf 131407143526599) (lf 1008906378532012043)) (node (node (lf 1008911880453062800) (lf 1035947773948379200) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1035941177416278150) (lf 14899675230) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16174940336) (lf 94563637493784))) (node (node (node (lf 79791760533807327459983364) (lf 7527082315773431414812) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449485359) (lf 1080987063388209236) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461164236816) (lf 101166210678822) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3375413)) (node (node (lf 14026940553) (lf 8265060173910305767468) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091751) (lf 16443375696) (lf 105015777091751) (lf 105015777091751)) (lf 1826911) (lf 9328820248)) (node (node (lf 88521223397525) (lf 139650057027636) (lf 88521223397525) (lf 88521223397525)) (node (lf 869299194305118384) (lf 1103478676466827296) (lf 869299194305118384) (lf 869299194305118384)) (lf 62129454243913) (lf 9060401236)) (node (node (lf 125905692565667) (lf 1035937872303784008) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047094345) (lf 13288407110) (lf 7047094345) (lf 7047094345)) (lf 16577781943) (lf 1008906378532012056))) (node (node (node (lf 1155085) (lf 8855355975473992138780) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681342992) (lf 14630715478) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 132506252353681) (lf 3547567)) (node (node (lf 1220629) (lf 1008926174841929772) (lf 1220629) (lf 1220629)) (node (lf 12685041819) (lf 1103512759717183496) (lf 12685041819) (lf 12685041819)) (lf 123710025212065) (lf 85771235786780)) (node (node (lf 6375612447) (lf 1035926878395613236) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 1103490771363348516) (lf 14161633475) (lf 14161633475)) (lf 15168258218) (lf 9060679766)) (node (node (lf 15503581351) (lf 1144037464076976200) (lf 15503581351) (lf 15503581351)) (node (lf 120410282221763) (lf 6493929528659879837704) (lf 120410282221763) (lf 120410282221763)) (lf 3162371) (lf 139651667558424))))) (node (node (node (node (node (lf 548899) (lf 126450682986520) (lf 548899) (lf 548899)) (node (lf 11208532105) (lf 8855473093253559795784) (lf 11208532105) (lf 11208532105)) (node (lf 14698504387) (lf 891813890416492552) (lf 14698504387) (lf 14698504387)) (lf 3293443)) (node (node (lf 81000834017446539126980612) (lf 1080949679992766492) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751783085) (lf 1035953265466703958) (lf 106114751783085) (lf 106114751783085)) (lf 119860928987282) (lf 3293511)) (node (node (lf 46732801187861) (lf 139652607868972) (lf 46732801187861) (lf 46732801187861)) (node (lf 104466222563482) (lf 1103472078054785036) (lf 104466222563482) (lf 104466222563482)) (lf 123709957996704) (lf 139648445939723)) (node (node (lf 12819112095) (lf 981894682143948854) (lf 12819112095) (lf 12819112095)) (node (lf 46734412161093) (lf 1103512761596231716) (lf 46734412161093) (lf 46734412161093)) (lf 17114734831) (lf 14630715403))) (node (node (node (lf 1409359877) (lf 1026943867054456856) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 8486511192379956658252) (lf 11745468587) (lf 11745468587)) (node (lf 990906280989769868) (lf 909828289194442764) (lf 990906280989769868) (lf 990906280989769868)) (lf 3260687)) (node (node (lf 1187979) (lf 1035913684256079900) (lf 1187979) (lf 1187979)) (node (lf 12282405043) (lf 139653413552230) (lf 12282405043) (lf 12282405043)) (lf 6510256201) (lf 3457383)) (node (node (lf 100066162565254) (lf 864790090139303988) (lf 100066162565254) (lf 100066162565254)) (node (lf 35738356211743) (lf 1103475377126588436) (lf 35738356211743) (lf 35738356211743)) (lf 134155788370116) (lf 918833285130780683)) (node (node (lf 123705863954589) (lf 119859653017664) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026930679425286276) (lf 1103492971191943216) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 62129856716849) (lf 17046790264))) (node (node (node (lf 13221798021) (lf 6715389547731715719196) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 131948912230484) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 936849887495585812) (lf 13893198023) (lf 13893198023)) (lf 3309867)) (node (node (lf 2214731785) (lf 819749698234925100) (lf 2214731785) (lf 2214731785)) (node (lf 103916265447573) (lf 139653278531684) (lf 103916265447573) (lf 103916265447573)) (lf 999920078253867210) (lf 3449251)) (node (node (lf 120407060603027) (lf 1008905279020630068) (lf 120407060603027) (lf 120407060603027)) (node (lf 9371810785588483047582) (lf 1103478675795738646) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 131407143297191) (lf 119859652853771)) (node (node (lf 11476967587) (lf 1026926276210622528) (lf 11476967587) (lf 11476967587)) (node (lf 5436416071) (lf 134702925938750) (lf 5436416071) (lf 5436416071)) (lf 2023651) (lf 94566053412888))) (node (node (node (lf 13490069641) (lf 8486313007608072929308) (lf 13490069641) (lf 13490069641)) (node (lf 11879702699) (lf 125352379449428) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595529) (lf 909834889216999492) (lf 132505178595529) (lf 132505178595529)) (lf 3522869)) (node (node (lf 1204243) (lf 1008900880974118956) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 1103469878763061256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 140202833862815) (lf 123154362794008)) (node (node (lf 88521223348365) (lf 119858848006196) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 1103492970118201376) (lf 1597507) (lf 1597507)) (lf 66528037642313) (lf 125351037141003)) (node (node (lf 15369412773) (lf 1008916274136924232) (lf 15369412773) (lf 15369412773)) (node (lf 110514274869385) (lf 134704133898320) (lf 110514274869385) (lf 110514274869385)) (lf 1810621) (lf 1080969471201902616)))) (node (node (node (node (lf 1335429) (lf 14630436888) (lf 1335429) (lf 1335429)) (node (lf 12416589989) (lf 139651399483464) (lf 12416589989) (lf 12416589989)) (node (lf 44535388921869) (lf 7674737322161552801800) (lf 44535388921869) (lf 44535388921869)) (lf 3178761)) (node (node (lf 112711552868493) (lf 85769960734748) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607919) (lf 126451891093590) (lf 132504104607919) (lf 132504104607919)) (lf 6376054807) (lf 3391821)) (node (node (lf 85771907383428) (lf 1026915281094344748) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581245) (lf 1103478675124649996) (lf 1581245) (lf 1581245)) (lf 15369789635) (lf 918828887084204043)) (node (node (lf 14966579355) (lf 1026940574022533174) (lf 14966579355) (lf 14966579355)) (node (lf 55530505150469) (lf 1103490771497566246) (lf 55530505150469) (lf 55530505150469)) (lf 140203907735759) (lf 123154362990688))) (node (node (node (lf 2483134469) (lf 139653009899544) (lf 2483134469) (lf 2483134469)) (node (lf 1433771) (lf 8486529206778466173004) (lf 1433771) (lf 1433771)) (node (lf 5436465223) (lf 909804097522712588) (lf 5436465223) (lf 5436465223)) (lf 3277083)) (node (node (lf 1302667) (lf 139648446693404) (lf 1302667) (lf 1302667)) (node (lf 1499315) (lf 8855464099248444571744) (lf 1499315) (lf 1499315)) (lf 5704851481) (lf 3342697)) (node (node (lf 1677910037) (lf 981894682009731124) (lf 1677910037) (lf 1677910037)) (node (lf 12953575583) (lf 12349243412) (lf 12953575583) (lf 12953575583)) (lf 1892455) (lf 119858847449099)) (node (node (lf 123708011454621) (lf 1080969471202066496) (lf 123708011454621) (lf 123708011454621)) (node (lf 98530627489893313900199942) (lf 134701986414640) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1657386792661942320) (lf 918820090991050776))) (node (node (node (lf 581639) (lf 8412490002516081475612) (lf 581639) (lf 581639)) (node (lf 846773498580123812) (lf 125358956118100) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040714439) (lf 720658410730946582) (lf 16040714439) (lf 16040714439)) (lf 3522861)) (node (node (lf 5436088337) (lf 981890283426283564) (lf 5436088337) (lf 5436088337)) (node (lf 9002857884217955877012) (lf 139654083838064) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15101305051) (lf 3187075)) (node (node (lf 14698111123) (lf 98964100251700) (lf 14698111123) (lf 14698111123)) (node (lf 175926223028256) (lf 1103490770423824406) (lf 175926223028256) (lf 175926223028256)) (lf 1071983720075411622) (lf 109960491614280)) (node (node (lf 29140078338083) (lf 8855355999663247949896) (lf 29140078338083) (lf 29140078338083)) (node (lf 4899528713) (lf 134703328591940) (lf 4899528713) (lf 4899528713)) (lf 1859763) (lf 98961818288152))) (node (node (node (lf 221195) (lf 981884784794320924) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 139653412601940) (lf 11745452199) (lf 11745452199)) (node (lf 114912724066449) (lf 1071965575314260038) (lf 114912724066449) (lf 114912724066449)) (lf 3350935)) (node (node (lf 12013707411) (lf 139649520140332) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 134702523547656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9371954918371161129118) (lf 9060679704)) (node (node (lf 8117414157133615939732) (lf 1008905280631341108) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13356277955) (lf 1103473179177041956) (lf 13356277955) (lf 13356277955)) (lf 16040878283) (lf 8053751819)) (node (node (lf 1368103) (lf 109959216545864) (lf 1368103) (lf 1368103)) (node (lf 936859236700815496) (lf 134706147213416) (lf 936859236700815496) (lf 936859236700815496)) (lf 140204310257855) (lf 109956934729752)))) (node (node (node (node (lf 1335435) (lf 131948912230424) (lf 1335435) (lf 1335435)) (node (lf 96768164659336) (lf 112158239785036) (lf 96768164659336) (lf 96768164659336)) (node (lf 1495237412451287052) (lf 6493947545257412608012) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3293449)) (node (node (lf 112711552966797) (lf 8855446047466539712540) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751766673) (lf 1026943874973335648) (lf 106114751766673) (lf 106114751766673)) (lf 5839167561) (lf 3490133)) (node (node (lf 98966516703364) (lf 1080958476622889004) (lf 98966516703364) (lf 98966516703364)) (node (lf 12953559221) (lf 1103492968776024076) (lf 12953559221) (lf 12953559221)) (lf 15504007331) (lf 1008900880973791243)) (node (node (lf 35736342732825) (lf 1026920778652483638) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907571876035) (lf 1103512761730449446) (lf 125907571876035) (lf 125907571876035)) (lf 17114718415) (lf 125353654681700))) (node (node (node (lf 10000343173) (lf 139653278367768) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 1035940072535146572) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 675621314945531924) (lf 6375989323) (lf 6375989323)) (lf 3244321)) (node (node (lf 1433759) (lf 981883686356418604) (lf 1433759) (lf 1433759)) (node (lf 1466515) (lf 1080987063925211232) (lf 1466515) (lf 1466515)) (lf 8120967193) (lf 3441009)) (node (node (lf 18143619751945) (lf 981896881033019444) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200686117023) (lf 1103492969312894996) (lf 140200686117023) (lf 140200686117023)) (lf 61029808136231) (lf 139650056749067)) (node (node (lf 1008911880453079196) (lf 1026926274868330560) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 927851487757353094) (lf 13557497930) (lf 927851487757353094) (lf 927851487757353094)) (lf 16175186096) (lf 85769960259608))) (node (node (node (lf 1630343) (lf 1144008873821437980) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 17047437396) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418129) (lf 8781587010278994346006) (lf 62127843418129) (lf 62127843418129)) (lf 3260721)) (node (node (lf 11879456909) (lf 981894681472860204) (lf 11879456909) (lf 11879456909)) (node (lf 170428463505446) (lf 16443113520) (lf 170428463505446) (lf 170428463505446)) (lf 15101304989) (lf 85771235328024)) (node (node (lf 1279039888305635340) (lf 1035926877187522612) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691323553) (lf 1103492969715548186) (lf 106115691323553) (lf 106115691323553)) (lf 66527500755045) (lf 112155823800331)) (node (node (lf 11611185315) (lf 119860189888584) (lf 11611185315) (lf 11611185315)) (node (lf 7047028805) (lf 1103496271203270726) (lf 7047028805) (lf 7047028805)) (lf 2007221) (lf 1080962874132037656))) (node (node (node (lf 1269899) (lf 900805695434719260) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 125358956118102) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353737) (lf 122058139566174) (lf 132506252353737) (lf 132506252353737)) (lf 3473729)) (node (node (lf 12013756563) (lf 1080958476085805100) (lf 12013756563) (lf 12013756563)) (node (lf 12953526453) (lf 1103492968507588616) (lf 12953526453) (lf 12953526453)) (lf 6510338081) (lf 819740903416971292)) (node (node (lf 1302559) (lf 1026919679140855860) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 12349374500) (lf 13624729795) (lf 13624729795)) (lf 15973761226) (lf 125351037157387)) (node (node (lf 11745419427) (lf 1080983770759037000) (lf 11745419427) (lf 11745419427)) (node (lf 12175202411205714526218) (lf 828743704423596040) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 140204243140798) (lf 112155823800344)))) (node (node (node (node (lf 1597603) (lf 125358956118040) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1080976068271849548) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 7453232280287582666764) (lf 112713566560397) (lf 112713566560397)) (lf 3244301)) (node (node (lf 7527046286980976582794) (lf 8855464061865049227292) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174817457) (lf 125358956281956) (lf 16174817457) (lf 16174817457)) (lf 6510272537) (lf 3391845)) (node (node (lf 84023517546408279848181766) (lf 8264961099116549947444) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12685058205) (lf 1103464382010146836) (lf 12685058205) (lf 12685058205)) (lf 57731139018789) (lf 139649519812619)) (node (node (lf 87046200935750735069642768) (lf 918839882737614912) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907571875973) (lf 1103512761998884906) (lf 125907571875973) (lf 125907571875973)) (lf 9372026984762097385646) (lf 131949449314311))) (node (node (node (lf 11074117765) (lf 131949449314328) (lf 11074117765) (lf 11074117765)) (node (lf 1351106279510458404) (lf 14630436948) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448523) (lf 828755799856988180) (lf 14027448523) (lf 14027448523)) (lf 3309863)) (node (node (lf 1187857) (lf 810742498980167724) (lf 1187857) (lf 1187857)) (node (lf 169328347742228) (lf 1035953266674679908) (lf 169328347742228) (lf 169328347742228)) (lf 122610245066955) (lf 3252619)) (node (node (lf 1270031589404983306) (lf 918833288083767348) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 17114325167) (lf 1103512760522489876) (lf 17114325167) (lf 17114325167)) (lf 131407143526567) (lf 1026920777309929483)) (node (node (lf 2617548835) (lf 1080983770222166080) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 16443179112) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2023669) (lf 94563771711512))) (node (node (node (lf 9740205138888510980100) (lf 810733700471226396) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 123153356161108) (lf 3154468903) (lf 3154468903)) (node (lf 114912858317001) (lf 1071957877524906022) (lf 114912858317001) (lf 114912858317001)) (lf 3391797)) (node (node (lf 11879587985) (lf 918828890037256236) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091735) (lf 2007144) (lf 105015777091735) (lf 105015777091735)) (lf 123710025195727) (lf 9060401176)) (node (node (lf 88521223397517) (lf 1008926175378800692) (lf 88521223397517) (lf 88521223397517)) (node (lf 869299194305118368) (lf 134702523744288) (lf 869299194305118368) (lf 869299194305118368)) (lf 66527500755017) (lf 9328836692)) (node (node (lf 12148121765) (lf 1080973869248577608) (lf 12148121765) (lf 12148121765)) (node (lf 5436416009) (lf 1103512763877933126) (lf 5436416009) (lf 5436416009)) (lf 139654554501302) (lf 105558753935384))) (node (node (node (lf 42333143965709) (lf 918820093944234012) (lf 42333143965709) (lf 42333143965709)) (node (lf 11216124826914795126800) (lf 17047437398) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 8265082710607389065360) (lf 3178821)) (node (node (lf 29139004465171) (lf 1026940573351444524) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819259547) (lf 81373255860236) (lf 12819259547) (lf 12819259547)) (lf 123710025113761) (lf 119857236639755)) (node (node (lf 4228112407) (lf 1144040761269731380) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 1103492970386636836) (lf 15235375299) (lf 15235375299)) (lf 1957999) (lf 8053768203)) (node (node (lf 15503646887) (lf 8486529204579442917448) (lf 15503646887) (lf 15503646887)) (node (lf 13758980291) (lf 828744803935240200) (lf 13758980291) (lf 13758980291)) (lf 3187075) (lf 5772050456))))))
set_option maxRecDepth 524288 in
private def p19718 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f269fc07501aa02f269ec4d1099934ee020809a9a730db41e88d37876234d635e805e99df06240708cee9a6700ac06483db00bd34c628985769a5f135c0ba4d2d806a026a009c07709ca138405e801302a134ae0bf82d50235191611a81c10c8934a60c881249a4f00a402f4d098a3634222a1c44309e114f629e85430ba5349613582a486f7061c0d9437986f60de42e94d23863e0b2a2c7c58f0be534860c2835b036519c6338834c9a3f165c2f94d1d8a1a149a68dc5870af533d61a383151a35014e0298cf480b70304012805a9a370abc1854d19865e02f268bc26b032633ca68ac1931941344e2cf8d118a2615f2687c589017930be2288c2e9a1b11341df4ca184ee3282676c50d0af930be2f88cec876f11041db4c2d985a14d46174cf18576197c339834c876f0dbc1db4ced84ee167a675c01b03d933962be850d0a3607b266ec36f077d097e02f8cbd04bd336e227836f0771332e2eb82f88da711041df46d188ee16f2367c46d0b79191612b864504411afe06c842301391aee1b783a686eb0dd41b985d285df03ac09242e785ce172c17746b380da332a2ffc04f0bfd1ac60658cf08d5f10c466d46ad84b63372217c42f19d51aae0368cec80bf012402f405b8092016a030c04900c10176024805c83e301340f8408780da021a09fc06f027d0ec602783b0810701b404143af809e0eba0fac04d03e90476025811c823f012c08f411b8096046a1fbc07307ed02160368084844701c4111468f8da61a3a324c6d30c9118c636986308c071afc301469d8d7e1aaa345c6cf19c919f6367868a8cf719f433d46678cfa199a327c67d0c9d1a6e34e869a8d2f1a7434b46a78d761a9a350c6bb0d4119be33786b28d3319bc35746938cde1a4a340c6990d5918e635886388c031b4430046078da21a02004c6070011181630280088c07180c00446018c02002212fc04d04bd33160c38cc4881301ec20440a180ea028204ec075013914a62ea8528859f175c167420180aa08021dcc057077104a6029812880d30144034409b80ea026a04cc0750131027e03a809e824b014c09245278baa149a296c5d50a5914ae2ea852a859b175c16642d18bae0b42165c5d70595320603b8c8082a301dc0a843bb80ae0eea1dec0570779329e2eb8ca6994b0ddc65241c980aa0722685c13d033d33060c280531981342628c80208c9b198c35d864c82db0c64127412780a6049a091c053030a048a0b5c16d0bce05aa683c25b019a0d2c13e4d0580a6061409343bf80ae0efa681c313061134062c385f88cdb1a643364cff8bce0d7267ec5c90bed33ee03680c5047600bc0414cf9803a0ea267bc055030a0b8c0914cf5830a02f2313c01f0751037601d80dc83e701340f940a58c4e0292679c0e319df110c05e4cbb851602f2146c28d01791af6341860e8d1b1af433e867b06a5097e12f8cba8d0b1b44346462580f2099c05e429b853602f2310c0a50c42189436786bf0c1e1a1467783ae99e30f5422c4cef8006017a676c025010d33ae02483cb076133a606b85bc8c5718ac0524ce7814a1884367860f00bd339631080a499bf012466f4ce38c261952670c131018e018e024806299bf00a402d4cdd86960a0266dc4f908b533660a9819e8c8f1a6432346898cde1a22311c6230149335e13685b48c3f184c30f422180e20882343c07501ae093434346c78cea1b1636386c48c5318a40524cd582560af2669c5571911334622280bc8c77034c31d4cc586aa036c0d946438d9e190a31ec6bf0c7918de31b86138d7e184a65ac2bb0ca732d42f046458c8a194c13f4ca9806e32a230ec6d10c391946328827e8d0f00fc04c463f818a08ec13f463b80ea00d404c4609806a00dc0b945ff8c7618fc2ff86090c1e1a1c6624ccf8c4a0292662ccc500bd33360c8805305be049a665c08304fa332630e86538da2194a663c43f017919663048658998b000c1d8462d8d9e18b235cc05b014a1ae4307462f8d6218ba65eccbd0c75330e367863a8d071b3c3414cc181d6048a65fc62d197b1b3c3074cbb838607c265cc27d0ca3029432886b98d9e1882306c60d0d7132de2c685f4996b1b0c32fc6d30cbd0a9e2eb82a68c171b14305867506991b5613c834c854f0a9c16646718ce219a636a8668869f066c1a746618cc20d3c3058674996713442f44cb188ea16e234ac6330d8e1a52657c1af0a1132b63198c8d8d8e1982147c2a3051e02f233fc5c1191917f618d85e887230e44004867f0d9e17f264ac4d108021092609c00d003a0e92607c331060d28de1bb8c94945f28bc60785550ac228da607ca3b0aae28d2517ca331462156c51743dd87ba304c1e68c0e99570c4c1854c11863217a21eec3dd078e30421dbc057076d32a602880db00d1329e18882a9059502d605980b50041329602b8447076d328e2da85bd04da328622880bc993f03c42434c9d89aa109a64dc18909d906f626a842a836f06f405481b6993302dc0dc4c9784da167a64ac07b088e1022649c189036a13f42f44c9180f60dc464840dd80a203741f580689923106421f8408991f0c842f44c8d8636322e26c85e8991317842918c878d861a7e369869e990b13542f44c8388ca11e405e4c8181f20542540cc8114ba12645404c81893a12a45234c7f84f616c20e4c1c904de080263ec27b047d) (ReplayFast.packedGroup 6 0xdc471e4e219c4217da735c2af06760c12734c305031a0542733c09504a1392618c8e489ccb02e41a3446f88de02f2731c4710a01398624a8a8a9cb7007400881128d4703840b84697851216e2245c48b0d2e1a8a1bfc37f1cb5397e24c84ad13d939761cd8dcc9cb70dc42934e37866238da72cc5610b5938ee1cd8e3a9caf1a5c2454e55820e04143dc4dc39b861b0a33ac1070ce932b664f85d28f5b041c08287ac8ceb066c15e867506a5056e656815a9ca70d4c363c6c70bc139462df85e89c9f112c2dc4e4d852e0952725c0b70375392614882549c8f11c42de4e45808e10aa721c3a103d614aa720c8ab020e29c271fc183017938f60f1852a9c77078c2964e3983c614a23d5c19d0f5538de2b985f89c6b066c4e44e33894e12a424a89ee9c6312743ff4e2f85260952714c4a9092a256a6bec5551ad91ace06286b29a1703446be4ca1818e342a009c18f0025021e03a8ca0805f00bc04340c3809a030a6e7c4d11b9d281e2ab8a069b3309ac6cc46af819e1aba356c0cd0d5938362698e2887ef10b41fb4e05831e38326fdc18f1bf5021606b8e04805b00b40424d7789b235da00cc4d5003138b62aa85229a43037c69046ab81821aaa607c30f181d38ae01f81ec83e714dc0f94e298292132a713c4c90ba20c2a712c4511c4709cc05e4cad995a0af2710c5cb0609387e13c83609c3b074c1214e1b8ab61782362c6c50bc138660d78dd69c2f01c403681d31c2b090c709c64b1c23323415d4e0f855e0ba255fc333129128262e882ec8de30aa418883068c0f036404f41f38c0e07ca370c451032617c427746dd808604522aec6f10dba126437043df8ac615742b38abe87bb142c2a543cf87ba0f3c1ef4a018aaa158c2b08a0893ff280c50089fe994301440698ca09a5b034c69645178a2e00821fbc36b081a0fda706c449098613ba705c51907fe15da704c4d7191d07160e282009c0f08b41274c3d98822fdc1088c3c9c0b0924701c0410131380624d849f094a297a6ffc5571bfb37842f04de98a6e37a26fdc4c302a1186e30d867d07ed19e634d86789a6f10d469b411d8302124c08e4df984f60d4a300c20f0a51070e2688426810b055404240c380e2070c300408581860212043c23b010d06fe0df81f09bef0c540a846538ca60af263dc5d70bd10f7e1ef83e318f537d61648d8a8aa7142c2944421884217a22a7c5530b8e153a35cc0250d7137ce20085769aef025c21540558bb2015269bc36d07ed181e00380011a6d0e4e1c986070c2135b66b6852299c7338c13f4c4d82562ffa61ccc39026204dc61a4c39987204b46264057864235da02ac05700aa16342a94df186620c3c1b04def89a617a26f6c2af05e117fe28585508aeb15cc2ba854a83e717fc0f94deb86260c1a6f4c26303e5379e01a80d300d137962c985130a95378e20f8c8b86e210224a4c5db0be9220e18a8c8a90cb01141d447d3836211cc28247b18fa621943d8810511052196080810710091f4e3e98865020625226f0cd690d851a5604086949bbf0c3c2f44ddd8b1a376e2ec85f28da70fc436983f49bb3199c15f4dd789ae14126eac5db066617da6e9c1871b0d37461c58d689b9f10042144dcd8a16149a6b7c5290a4e011c6b74dcb8642025c1284dc9872e0e7c010469582b61a542454cf9801a33e26e3c0410141344603d80791a21371613c85ac9adb35b43524dc38cbe0afa6e0c07b00f233b26dfc5d90b2217d26dec4dd09f532de2ec8cb69b770c8c2fa4db980f601dc26984ca9b4713546d14dad83a60afa00cc07b00f233b403a8019001636b26dbc38d0a4136d626c84269b670a7c2de4db189da17e26d7c5850b6d1bf626786fc9b5b10a4213846b074d36ae2b08c889b530c6403a8079053209426d3c10105791b6618d807500ee1b626d2c1d31911368e03d807508e2109a37ec07b00ee138426546d989ae06bc0b846d78dae1bf436c81070db91bf608181010e551b5e36b86f5020a1bf26cec31900ea01e46ce4da1804a34e621a8d389b3f01ec03c8d1a9b3b0a441284d618bae35826cdc5870b71366606f8d97830e02f26cac0df1b27062405e4d91889e0ef2503c5650ac2281a500c55b0abe155c5004c87990e17826c7cd87017a01dc1854d8d8b5a183436446458b4e19126c5c0430225362630f80829b0f01e413880bc9b0b011c0104d838a2a36062ee85d284430a5c18c808f04a1070612b81c1046a08826bfc43b0a620ec26bec5a7050135ee0c580f302510eae22383aa9af3035c04e4675991a19d26bbc4d9012e05d2165c69f0a45045e0ef82ca8223045c00681109aeb0e6c29343b984e20d1a1d5c37707710e8e1d18011075535ce32486b49ae3036404e4d6f86e20e926b6c667057535ae154830a9ad31a7c2904417871a105a6b3c14902e5359614f85b69947037c28081891945358e23b85089ac30c5c2f44d5f845a32aa6aec50d0aed356e0d7835e9aa713446a94d5989a605242644d578a220082287c3830a410a6e288850f00410a26144829a9aab0c4c2f4479b835a069c05e477984f609023b4c7790ed1056608381588ef31de424c879a9aa710042634d51845a15e26a7c50d0a51353611683049a97161c2da4d4780e601b46a34d4985220d726a3c455082935162f783069a8701bc03681578336055a6a0c44308fa)) (q (ReplayFast.packedGroup 6 0x12943734f69853216da6a6c3131a993cf66a8822d1d71342e12e8d0a9e4f025c79e4e0789a63c9a043c193010d03161898e06805f0314017414789a6051a7a5c3111e950a1e14b8287017919be2678f688aa7078c2a945838c5619bc2c14117863a045a2cec5d90b3a17d27bac1fd0a993dce7888cb68d8b149c2888dc88d6f1b1435b4f71863a17a2668c0e119a13dbe2fa82731d9a0c2407b815086a309ec1a84f6d84da36527b5c337066a02f27b4c4e10a093b3e1878ece9c9b02347264f6780ea01ec2144f6580ee01ec26642eb85d608141784f638b92172c07d43a187423b9a2fec4d90baa17f27b0c0d3013936860608da09ebf0c6c4fe4bfd826e04ac5fe45458a8a174a23fc43f08fd129e2ea8f55094d392e0558e4a9b1705d40b880ed1b153d76022811282d7061c0b54f5b8042051476d4f59830e0ee2172c2e50ba53d5e2c582670b713b662c58578989b3b644854c399872300c6268bf69eab0c544fe4f538b0a15e27a8c07700f20c2a7a4c07b1e91389e0c98306828f051c7134f4f89e2132a133c26704da15e27a6c18b02493d2e15482cc9e930dc40104f478a1a15e42be858906fe1022694c29904a90df61be840885d30bb469482e88287050c2644f2f8b7a3cbc2db4f458bba3b8c2e94ed5804e01724f3ced513cd301e1e483e1180d0ab6084802085570aac15680209dc70ac477146bf80821afa797c44508fd3b8e15980208fd33cbc3f449fd89ae17a2253c4a713fa3b8a507c0971b69129e5078a75094e2aea4fec4ad095227f27a1c5df0ba53d0607780f10ba53cfe05680b903753cf626c84289e6f143471c4e3d811a05c2713c485099133d6190850d045a15e479b8e3d0292134c713830904ee17c40c98cf49c7b38f479dc22d0642025c0f182529e7317b42e94f378baa3cdc71e85d509b2304271ec22d0a1a15f42bc844b1c7a102268cc32d1a313cde2698c109e6b05041844f3389ae3042798c321011a0a5c12847e98fd226c2797ca3f09321f8651f84b10fc12006400880f893212c440747f593e2126c3fa4f2d894a202251fc9a5094a1f7a400c801094a28fa251c4a31e5a12bc24d89ee9e4329c441f849b15251fa64dc849b0fd11ffe25684b90ffd36ae00a8f2091c7238c24c84b10f7d238e47184a50f7923560e98daa91a7234c256849911a9234e47184a111a5275e4eb84ad093227924ebca3f0942275a251ca491016128c4f04f2d8fe6125c40c4f2b91da23e424d87c69c23074c11fce110c9608fa794c5570ac225ea793c14909993c9605580a9068d0eee1b783ba959315645644f2384d60d1a749cddd196e3a4c19f8d409d2737742c68cb709ca16ec19f8e929e3b0e3478e4f218016044c7684691922e074c4c0464f8c9e0912342c6850d213c7e18a834102820c1a78ec38b13a13b3619f8ecd060911ce23984610179145e28a85169e3712944174ea185ea3a8278cc49d0952238a78bc1d903ca008278ac6490ce53c4e2b08ee49e2316346ee85b71a2e16d2787c0d10b4e09743284f0d854211ec2dd4f0b896212644084ec39d8602f24e7c38d0716273a784c1d31af933ae0218cea9e0f379c10b464f8c9e1a92346c68d0b6119de13d8c7f0cee0d32276c44909d911be22f846e9e0b16f410883ee9e0705bc0b8803d02253b7676e84cc8cef183433b4f018172120277fc27b11c93bf602081729df737242934ef9840a15421dcc30b07720c1a77bc27b0b593bd61cf852a9de7099c1824ef1815a13c2777c29d06c1286e24c8a1a942312745084eed82de05cc06a809c9dd7003c00f83a49dd300ec10b4d818baa142c6c04ee783d214b2772c27b0c153a6e2548e9a9dc7298425989e29dc33b4c1824e339dc238cc76a880b1c022922770cee31d363b82771ca4114be12844ec4ee193f6125c5414edd889213c24aacedd0fa212944aa4edf86be083c1b04edd896e12743e74edb860e0c2403c8ed29db31f1c24f88f89daf01dc03c83089937114464d4ed5896e127425987ee93cf1fc425284b913cd1fc63f884a110213b4e15a82b700413b4603b807502e539ce7398ec69d9f0cc41af4ecd84e617d2765c4510be93b262b885d29d8f0cc42fb4ec58baa17a2761c1ab06c13b0619186618cc20aea75fc3230bf13af6157833d060d3aa608382bc961302045844e37861e38dc7544cf184f6074c6784ebb82ba0542729c19b1ca53ae62e783048a2314440ed85289d6f14440ee85289d6b32942a74eb3855e0ce4182460b8c161782758c34706093abe157830c9d5b011c1d34d69871a35a23edc1030fb53aae2df85c10a95398e26a8e629d530cc47104ea7829a0d0467e84c89d4b074c6694ea3854216f26abc52d0a520e846ab46d586461b52750c29f06b93a7e0cd835299af335c2de4e9d8bba0bb274dc499095a279a74cc4c50ba53a5e05b81b29d2b0a7c3674e93854202f2740c31502923a02748c4710a090a36150828c9d1f066c0cb87d09d1b11b42da4e8b88e216d2744c03f01413a1e0e982ba8ccb074c1c6866505813a1610485b69d0711dc2da4e81899239fe2e185e89cfb0c3c157832b060d39ee01f809a9bb337643524e79852a093a727c43f1c9d39de242814f099139d61c68e6e9ce7172c6074e718aae1782737c1071caf0af4332ce570cc939b619e85db0bed39867308ab09c7b) (q (ReplayFast.packedGroup 6 0xac1ea80ca9aff00a402f860f0c8607022a4c3d11afd07c67bc800103e1151616a81f08a8315042a485d28a7f14fc2a24ec98bda3b227f1c5f30b8e15da344c43304ca333a172c2b301ea0b9202ec0c7027a0172320c64119861a2430783b1000601827f0c44f077d361618e82a6997b037c02941f5997a07d21bac3751b09032e065805e8343341c1a5817b03413f7e2c385f4989b12c425b8a58838b071410e4c31826a04ec09e8c3090db0c4c436492b936221cc083892a8f7b3e3c62647bb8fb620323d4c7a90f76212c08288448f77040408188b48f531ef43d481070f75050e26981429cab1364212411f8262047a5a1cb4316fa39545914f8d89ca163a7a7cbef17b614dc5ca4e5589221d3269dc04707512f7e02085d517bd0456022811497bf0dc469d46278baa003c3134b4f9e9e094a247cb4f166a123c3a64b8f971e14cc29a8bde971f2e5c2988b8e9ac701046b14885829a1bc21d7c5851f19001600283ae90db32ac0c683048f671ecc442810510cd1f6e72a87db10d93f7614a81cd018935be6b783a28ebf0f94293455d80f601e403b8309061a179c2e884cc84d709ac3af855c9e9f002c00b8f4e9fb70d543d3475f894a12c43af4f4f852a07b2057c0b3015e01ec03b8f4e9fb30c3c7a84fd7852a16da7eac07500f20942689cd130af53f4e03c8077055e32aa135cdc104d53a6e10685509ad701ec03c857c9a930c646a44d0380f201dc68147a780f201dc3d0c30f06111e7603c8077062235aa3cbc5d90a263a6a135cd110f3a1e5c2aa87a11b3e1e9a124c313049209ac185818d01793b0e1908ec29fa300840a78eda9f9f0fe426f84c69f9b143400e822d056e35446768cab0896053c2044fcb845a0c4c7e4c0c504a6035c04d4fc7863a077c12740ff81fe0af27e1cafb1f862f9a355c61f0d551f462eb89810fa229c27dcc3cb07aa3ee27e2c5c50bca3d427dccfb917b53f0e1e58bda92e73ca44b9855b12e918de06580c91751068e02e863703453b0e1438ec29f83034413e4fbf89621f3a7dec1af0a053eee0e98d6c9f732f3c0238d6287b30f645e7474d8e9a2b7a35ec6bd00c134ee20f83a881a70fc41f980d3084634ea7b9c3e5179d3b662ea85d712ee041c4504ed18b823b62739c899020e297a6b1c5d50d75328e2ea8a6714e2158c4f04c658baa27aa62ec83114db156c4194a6394b612dc4034829895212c441449ed9112041443546d781fa178c2f285d71da21b5a4f5ca6714e21554536482b8baa20ac4adc55b0ac2298a415c5d5102329942ab8a6a8fe312a4443474f914e1554455474d8bae1d344ad8a49020a20623a6c5d5105612b43f8874d0e9e27a42b0855713da27ac7b989f08fe320ac25885d50fe2204c2b088168fe320ac25884a91022157436f87f090571754521875f0eba15842ab8a47148a3dcc52547f18bc61fc240ecf6d0b691fc623b86d11946358a3f1c4b110251f46082883e81a7036406983f2891f12442478bd88f87144c2bc46e99baa3db455f46e798ba314c16a8c648dcb06240c18e728b07164429787f1104e1b9c415881d105a160c7bb87c28b07158437286e91b4a1f4417982f70fba1f8c13d85e10d921b34306867b1bf231fc2d6834d02f6033c21983250b053ede19e82af1d7a1ee4178481d905a3edc3e885911a62144c2bc87f1104e1b9c41585610bb23ee43f185f31ac212ec40e4fb9843e17843618649045a329c3e181cd18f93ede2c885130af21fc441386e7105615846d2822d0f853ed60ff8fb38b22144c2ec854c9f630c641998d489f4f0cc41ae4dbb869a15fc6dd4e9b8b22152a375c03d01411b9e37386eb1ee5200e0e68c888fe31fc44018e5d1d3620b23f8c50b0fe217642c8854b1a623e9c51b47f18fe220b2785cf0b10053ebe2f08fad8d86197c7d5c2bb1f5307346a74fa78a16175437586e70a4e1b141cf8397090a3b4c2e94fa581b606d27b6c4511ed93e8e2008e0c9c4f063c7134fa1862a0c2c16182b702253e7e2b0889c9f3b133c26b81509ec300d47b04e99807e35c26fdce99061503de1168309060a173c07b8dfb0af93d4e2898f529f37107401e8d709f3316146984f4d80f209cc6684a8f8bca178c0b74393951e20ec24d8a6c83e710ec0f9436b80560dac208839319e7030402f4c3782f6033c31543bd88820ef2619cf6b0bed2ff61c485208e3b140407085028d6f1adc2d846578f2e1c740e987348343068431c865697eb14341338cf2938b0c6c0b84875826230da3f5cc3317fa2fd23dcc0f31e990dde01b811285b7111c1bb83be809b01344e287eb033221d2026c04d1136065c417404d833a066c3dc404b8096013416d4f97899e13842644f958192338c02f4f9384ea0712167c311059d3e4622484089f1f3e3c3e184a90f793e3e25b84b111cd3cae4718f2a9f1b144c2a64e4f9c9e16242bb4f8b852203127c4c407098d3e1e2a383f09f0b011c7a44f838a6e14cc6364cc7830601dc0708cc699cf0124673465b8d26196a7c0c43506da0eba27bc4f702fa3282619c137026230ca7bfc50d0af13df62c385b69ef7161c2bc4f798192017a7bbc5131aa135162e585c90292356418a8d449cb30c541834d3d880234f2602c31b1bdd1dd671b84c68dcf1b9c3ba478f8ac21adc72c412b825a04ac60242ed8b9e171c17646e78f1e) (ReplayFast.packedGroup 6 0x104c5a68119033d3bbe36d84690eaa40542fc84e71ddd405636d84691a3e171c6a888d7096a26744fc85d913ea1d5419183411dca3bbe05e89f708fb11f42da44699a3e171c6a888d7096a26744fc85d913ea13942fc83231dca27dc23485b49dcb156c7724d1f9f8e3bbc2728d1e9f8f0cfc2cc85f49ddf27e436d87551dde27dc2c38fdf0be60d046a085b49ddf3bbc2ad89f50b221e5c6528d309ddf1b6c25a899d0eaa1784366867b13ae15fc2f985f503260c8c05e834d04f209ec46b822d1f9e35442bd808f1c3f14647c849d78bc21b2430684b5133a363477b827911ae08b40628fc7039a32d449744b58db60c3c19887a713ae12d427084e709ca27e477785f51fbe15fc2c8859913ee27d405e855b1b1a06c470f4eef8db6275c25a84e509ce0cc43d3830f0b963ec411780bd03623bba809c4370aed1fce2688dde896b1fcc25a4dc5843e3712808c9f913ea34042ad89f693af275c71949f393e6279424e89f893af3c544eb89f89e2b3b1c2e484cf0ee9376e2c38d649ac313842814c0b8b22376a601c1670221046e064811a855b1b6c08582ac8ddf135c6b046db8db61bba3aec4d51ac11b7e0828e5689f3300c60584f91811091604082448db71d7436f84990db5330e6fc8f1518f91df6661860f1ef11db60f38d4e8ddf1df43b6849b0ddd403e26b831f18f51d7625884a50eb940366f985cd1aa514862aa8520a0170c446424e3d835638f2804c5d11ffe401e118830a9dfb011477e50059abe17142f4435f861e0cc476b835e9c7f01dc71f45018bc6140260cc06d00e6306225fc4bf08920df2531c2af14c5400e1898304905b290441650018ba63ffe242848300413ff628481890a013fee2fb850304c214027fccfe708963542549ca81156e2a4c24a8a709fef2ae45678ff5895229ca115c51b045615e27f8c1c90af13f3e189822d04a1298e531830c9e5b12647964e2580f23892671c0c919c634ca7d8c331061e0c127b2c5c70af125764ae849912a127ee7b285cd1ad51f5e20289fa8f6b29243da81070fad2b365668acf0aaa2b1a489c913122e155448749fb899e137c26549e78bea3db42fb47f393ce27ec24f87f29f030cc45034f6f89aa11c47adc5bd084e035c70149ef845a3dfa25ac9e7103227bc25a8a829c07109c70184248cdf114c3374bfd8896322a2acc55917f933262ed84e10bed313e1a1859c8b6311542d84c3b805e332431f4c13873634725f8c95f09522512445c44b08111f6e0998bf08f771f6c3dd888b020225420ebc1d703c200824f6cc1302291c7638e81b30a05202e40589ed020604044a7480b90161edc08387d8945b30ec0958c4e943328b42548a189e2308341784e35956e38d445545458392080413a8f7e84c303847f8417984c2151208fc179023d3c3e19887a681ef0c4c07b40638192018a726c31b1c99015602a8cb680a301447c04a0181c62802753c4cf1f9d319617a8fb0905720ac632416d853205b2679c02519e51f4e26a87d28137059c04d4e81867e3dba733c3151eb5388e2198f0e80ab01547884d29819234e23f6c3191a51128e3f684a28d6313ac753468589a63a021dbcca5076e109a276c5770afa113c71141c5838a086a21bc4c309d90fde21b840d09f20fdc34286b09413172450444c18ba2172476384c1181d0c0e1818e671da5163e274858e9fe70fd466e83f29b1b36342f04caf89ae32ba7dec4d71f793fc62228a0c9d2313547484695871a040c34a46b980da012406086b89fdf13ac7f14fed8b2234c27f5c31509a605247764a4b8a1a35d425349d5949612c440d47ff8afa15dc3f7c2730b3d1fb63f684a10ffd1fb63f684a5096227523f6c7ed09321fba40ec81d0b793e9e17981108377037c0dd41cb8462072a6eccdd91c590d7e198835f1d8d3bee1878fa69b7b15fc2d38dbd0bf50b2e0e982ca9dd73aec2e68d3c9d2f34242be49cf939e277c1c48a148dc30a741b244f3832617c43708e9708a205242794e97862a05c2370c4d309ae1b82158c5cf05660ac477d487182020414438459b8bb213942cd85f286bf0d7c1ae8f6d0be9355e0558e968fab006c00f8eeb1aae0e9a28bc10b0212145a3d9c7b31fd6040c08387d49fd7201c080894a9f03036c6e94de38bb217da69ac43f081105ce021803f02e52b2669a8f80957b03b40a8409b81aa00f404d49ff8afa094c2258de287bf27fc1ef8ac90aca157c55e4ac987be2b24561414389c6050a564c51d07be2b227f4c4011a35193e28d8eba8a47193c2914ee7845a0c4c12946c588aa16aa14dc6c50a220a6c6e48ee69e1716147bb4d0f8b16343a77ac50b1de937de149821694c737dc1824a499492040c08288689493221c080894c91bf245c485845511bd29067008a49096212dc52048299052298a6c9c07b0892364a524ce0114922a0a0dec46b0379292670084ab149138c6187835e905b38c4416880b092a2062276c18f09d92ffe7858c3502762ffa785c135025e2fda718cf0b095238c26adc31b1ab53dc626885d71ee137162bf8f7e8f871f0c127857f1b893f9e116857c9d7710042be4d9781b2026266fc1831e9603b475d4a0d84ee365a503c31b06c105ae0c6816a940309b42d982a493ff27fc5038a01141932fe2cf844b0af90b3e15482ce8237046c65f8cde934b127425489a49fcb)))) (q (q (ReplayFast.packedGroup 6 0x290a07dc387146103d607d85db075e1754135850d1a9e347428882b10566174c07a833d05d50ac62ea82b09bdb1ee46f64dd78f720baa537c3211d890f3e1e7812894133dfc676883d8b2e10222ffcf41021d0dd610e82dd042d03ee07d855b06ea17fc2588a6e8bff0ebc6a781e90a22143468e85d504d617740ff85ff06de3b4c7a4880086eb03ec2ad883d075e353c0f485110a1a34742ea826b0bba07fc2ff836f1da63d2441240fb81f60dd42588a7286eb03ec42042b1855e0dd2090c51103d2008207dc3af0eda0ebc41684a30da20a8423b8e8304d60a6c1588d4f0b12343c107820302422824173818d141a064c07d8dd7022139ee27185049b8f3f841f74a1b8952286a548ce7b04a129a6147836088c711d423180bc940702b405c81b8875f3ffc50183ae868b176c1a28f6c875f0ebc53447e3a00a1f8c5214a459b8e3d841fa4807a02629142528806875f155c1d78a6f0aae126454850138962126440a50118abe04a2501c26b0b0e280a7dfc2950189209e41384a910092ad655a84b710793a86187832b1d4128165058a050abe2b02505c5570aca282a7b5c5cd098d13be05480ad09dd3bc60548ef09dd316142da4e6388ce11ec05e4343868602f219cc339067602f240ec26b08e2398c40e8f6a9287011c77447cd9f7e1f3425289429f7f12647df4f1b852a1b424eac9d5093212944064a859e362a1425b881a9e37127478d43af9ffe17740ff83ae9fff3ffc2b09011102f205c2588a46a0233ffc2b08f2ca01715940944dd59baa114455f5009896221021b1c1b105ea0a741b14635899e18d2718c32b1c614016252849910091f9625287e49fff3ffc800ca89094a20ca7ffcfff0ab62a1c2ad84a510613ffe7da8a689ff7139c6414a6994d212c441b4ec388a23b0a78bc5131e2d37de0338df69fa312dc4194f3d86263cf2370c1b10dc13e6e076810e9f13101c7f34f85839a3e2a4f4c5851ac9276e4f489da9ed711c426a85089e2b0c8404b84d902e1281e0d78a069bcb041c3294d098b26165405e44478b2637942238d3099631ee43784c9981022c12638c5871fbe34042e585c720260c1a151c2a3196131a62728d0898cf3c547b54c2984f20312613c285052602f2611c0ab1931279e05680b9036510460a08286881f0d5c4f3440d8822309c207840d1845309e6338413184d10466148c71082231a27b6c4e70bed326e2fb8c9b0be91dd62b08676898313043ba4f6b86620bdc66f8efb1d9e221414e81b499770a7465d4f1599be3a4e2708f1499bf0cc437882f719be3b3a6eecddd09ce3a4a7a6c0d7013d1b6e36d90089c4b1b6c7124e3f8db638fa7a4c6db20013d1636d8ffe86bf1b6c1af49e78db6279a0ebc6db03ad13b636d84ec84c31b6c130481d8db62072181c6db06050a3636d828c9d2f1b6c74b42b18db60ac26c9c6db1b251f5636d87d48a2f1b6c28b4d0f8db6343a1bac6db06e93c7636d8f84941b1b6c50642498db60922761c6db1d853c5e36d8f449ddf1b6c7e84cbb8db632ea374c6db0dd130ce36d8c3297eb1b6c5fa4eed8db63d32770c6db1dc10a1e36d82869dcb1b6c7b54cd18db63342663c6db198d3b8e36d8f6c85371b6c14d4e678db6399a76dc6db1e91346636d8d189d271b6c74942ab8db60aaa239c6db08e53b4e36d8ee288df1b6c2374eb98db63c5a71ec6db1da5387e36d8eda9b931b6c6e44dd38db6374a312c6db0c49365636d8d949b0f1b6c6c34d8f8db6363a6ccc6db1b310a2636d82889a7f1b6c69f479b8db61e6a677c6db19dd345636d8d149a2f1b6c68b428f8db60a3a05ec6db0179320e36d8c8280431b6c0104d598b0e08b46ac4def8b0e354411685cf0b8e346c65584370be5359e2eb900a9ab3321c2f94d53833637e26a0c68b1aa119be6fc8c7f032a19ba4e2c4e11aa5163e36d831b09a6161c6cf85e90b7e17042c78fdf0be615dc7b584c3054606ac5478e3d138a3e6c2dc4d1f8b0e13840cf87551a0217247bd83011f2d342636d8da308e2139c1448d9a8d2f1b6c7c68d410d2d321e68d8e1f1ef5280e7be8a030b692d3636d85870b6a3df46cf8fe30aee345c2e38fde94071b6c2ed89491a2e17ca4f4c49913d127de189900493eb1b6c69e814f1aa610041808e970af6345423a808b038527ce1168eb91fcd27c60508dc7007e14b24f1c9f10932278a4f2cc871b6d27864f083011a7927862008ebb0af6144c61747f59aa617344c341298252278c09487f489e31144278417389a605ca4ebc081163905ce36d8311029205cc6ac810b2011267618a8dee930f13442008ebb0602132a38ec9e11e3a280a094c1291c6512d636d8fff1f1200820b9c2cf05520c440a48fa302e6357c7764129825212d427084cf0d621a1438e4755899e13842e685c7098e15bc0cf471d899e138438e4753862a359a3a8c5d30d171b6c68446358db6138437e8ffb033d18ae2eb8581899e17a2234c5911eed067e27085f2825327cc68f85d913f204a42bf85eb0b0e17b480889d713ed04a668f85c7025208bc2bc41298db6347c2e38d5111ae12d44ce89f90bb6261c2ec89f513ca13d43a987510eaa11a480a85f909ce02f405f8eef0ab609ec77289d70bc21adc13283270b021b0c366862b0d16192433d86930c6a0d4c22c840b0aee15e46458409043e007412081290102) (ReplayFast.packedGroup 6 0x144c2a7854d07663ae47b1814b0af208bc64140458de2175c28982a9002a0b3c3ce8cb1040a083c10981cd0622128c17b882d1e561fa423584d507e60fd41d983b51d7201142a68d310af23d8c20f821f045e052c05e80e5032a330c66f40458a7a03e41dc830b015215cc701401597f2011400a810b0de20b0c16484a30bae1e7423f82ad0766120c028820d1da60fc464883730a7e319a028c4a3002a1e7437882c9058611fc15683b30216175c2898045058e0bdc2a785510b920144500806707d61f5c1c081410ae63e82028c3b30a2615442e4854f0b263b4c03387d70282389c7d0830700a2100a022c0150de20b1c56640158de2011410a82c905ee0054696831d00cb2754563401589460054235882c802b1bc4251804500ca043c00a820d00ce0b1c161809907ce1b847cd83071c4e3314201c50710590266251804500ca019c5fc8099037a20b2022c6f1058e175c2a0804518e6100c21083a888ff144c73244038a8201145fc85130946175c639847f1f360ea42e48d3d08060fca2a0c4a307e2128c41686f1058e0b0c5fc879d05920bdc2eb83b31b22114c2358e8f042e07f42a08c83193e22141918677158e3afe3f18eb18ac2205a33bcf2b0fd219dc66fc8171e412b1e42188af1232272c0cb8ac688071bc416382c305920bdc2eb8c9f0a82085c2018cde9d47077c16745d1850a174218ec31d04a93a3e0718d251de60a92732c1fb03952fe6154879d0a26077c0628d51045a0a4c4368d089403085c500854e90eb0254010412b90ea04ac5fc4cdf957a0ee24fecd0f051909a60078268939f00ec06e8ea300d11bc618886f0816b146c05a45ff84ce0a9205ac68b016a01e42ff46f18bae1bc4266c9fd10590e561ca83ff08d63952241c14909a6120c20384cc81f7273c07d4c678a3215da05dc0bb1cc92b3626c8c7a8a2b02ac056859e816b1a2c2b880b101690e0628a8380959709b41524775895a295a1c3c775070e299a532c5851d0528ce4088a7084d308741348218870f0e1c1c58a328eeb0e241c58a168de30bdc251882d0552329c7a581e51f361bc418380b91c4e299465381e51e96043c51687751559299665381e51e9631cc08781e708ee359c7748cf91e091dd6653818706460aa408b81e705ee141c2298f2b0fd2205c3ba87e2945b133c73b46ef8dde2b32419c555107d1f5e28c86e11e851d762b08a808de30aa47a58f9b077114ce29985670aca20ca201c0b701520a9218bc597080615da17bc31705ee1d74378835e8ebb319c18b46f19a8a337a1aec91706ba20fa377ca6515951b86684854e86cb0a7c368431785ee0c5c7a5435d947629c4455869515850b9e1ae820305cd0c5e41686ef105a28b43ce81e503ce077c18b82f70dc2043c07686f104220d741b281951a321d743eb89d51232208c563ca3d158e29d434a88ae8de328b40f3882d0f3a0c5c162875d0946079408780ed061608bc3788c8319f236461fa84a29af308447f940b58a3217fc05a859e9ac30ffc2be4d57889215ea64ccedd09912a0e48c88af1506326451e4ccd8ac231be2ad8a9a9583120476946f1865e1bc2532c55b0ac22b02516c2f7194d03ee07d8a648ac7243c2b1891690eb28b409b8874980300741d3412b8256300262fce7d06561ee41734c5b994a36446ae4533907e158c41a45318a6214cc29a8c6e8a63316c2988c5e999332fc2bc4cb1999a32c22ffc5790af601ec345447f808a17fa20dc41b08fd31ce00e8011021d290e013802515fd0f2e5218c0d18e60f2c6364a8390862aec0cc88ae903320645418199111d31e60708480969f31bc62f853518f1292619e8cc8948f0e0c6f04a11899e3582129c07900ea094a4efc07900ea2d3c12849db8a1635e2438ca1114251f7e52384a113bd0ac615889da851b0a342dc47ad8f5a21c43ef47b58f6a29244044d3f9aae34fa134c26904013a0673185bc9b730be45e047ab9d1e1eaa60cc57f09c23afa603c4cf180d05ce6dc817283e3005c0f848078782201a17fc5cb05fd1d4e269875293e70c4c4f949ff80de3062310c04f0c410c0e4ff857885fb0bf4181424980ea09223eac0b71d0107c600787d4834309640f840cd819a0682403c3e11f7115762ae8eee84c7201c1c941f384c607ca5facdc117e9218e76b8ee08f571eac43145d186261742717c08f1c5d0e061c085c90aa117464368eb085ff174417f8f9693c71e6c0b7481b93c6128425c881a9b771b3433d86c90c1a09ec6dd8ef68b0712cc25c85829e5b14244164d8f86820cfc6c74d798bb23d22565cac50aae2b2a126c24d1af13bd67e8855b1f3d378e0f48ef4902f3cb440b46358bb218d24c4c3311bc51f763ee84a913113f464528557113d262624e8988955f2acc2ab8fd1155d3c161df8f049a2f345c2f94f6d845e02f2769c3f307ea0ecc1d44e7b829a348c26585d11c4d348e0a684cc98d7389c1dc4c098d0215a24c5c2f90389209e0d28e628fbb1f74258898a89c720a42ab82d1989a209a166c4e305190aae15581e503b20b32155c31f1a460b4408582aa859b0c7c15682ab0599301e0d48e7a948b181c5224a31810228c2548ca91049d27764ee855b13bd2ace53584a915650bfe27082ff0bed290e6038c0907a231aa518c10315fd0ebe2ea8c8485d7044457f42b3895a04a2158c4a1095a)) (q (ReplayFast.packedGroup 6 0x3c3c05e462b91c61f8c6d287cc8b1b36944b4416d82da35942c6862a82db0a7c34b816d0fda3c6c0e48f068d2f0a7c36880151a9e04a425c84a10f9e1efc4098ea510290c5e28c83168d2b14646b046778d4a149231dc4d713c50bf64fa89e10fe901de03b82fc8c6b03246bf424981ae0922315c29f0da2206a303c7c910ae369c46045ff845a03dc71045fb985216c22f7c38d12a1104611689f30f423cf422584108bd708b46a8886d1a1233222e8c3230afe3cf22cecda511c116566d285168b2724ec1c6894a8a2f243425488ee897f1f2425888ee88df36944a8443791d222e4754884e880701dc03d84ca87973d3430385bc87670b8c10e41f9943a127451341cb83f2072a1cfc4a111e50de62bb84bf0bf50dce1cf83971ccd0d762cd85910bb23fb40cf8c8a868f161c7bf431f861e0cc463843118362343a181c95f096624ba17bc331061e1434767860106c10bce189822d0605016e355805a85d33f2c0208ee6859f063c05e42c3917a214c6d387c4855b133c26442ab81523c02154c08d0d450a9e23783f2851b37040f3424d886e38da0fbc5ef0be21a5a0cbc22d032e35620f3c5990b2e02f2085c03f0499042619a859c81e33984533405191f20204510401581e20c44154801505e617740ff8e9d054e03ac174404594be0e34515401581e2005415483110f3a175c02281e70a2e042c02885d701e200542ec82a9008a1e740f385170ba6042424382a901e2175c0fb41e7802a079c416863501e1079e02280f1002a176415485d718e60d1a022c2cf002a3d2c02280f083cb11cc64e4173845a05ca078c5d7076603c20ecc5871b3e118c14641418b0e3a2a08bc9cf042d040e69285f881e3040c08b80f106e60aac556411781e20aa4081831f194e100c7a5837303ce03f415582ad0bae3d5416140a7814e01a2087c3cb025103c608180f1194e079c154811706e60bdc56340f181e2040c65381e503b21e741bc882c81e30dcc556859309b6128c0818ca70552045c7a5831103ca079c1b982f70bae05cc07e8f9b021e0c1c0788ec91d061fa40a0835c8b270c4463d454f870e1c722a0c44b0be514fe504837119d9106e24d8a6686bb0d7441f42c791da285c0408888855b2aa40a0c141154a077e2aa8a9e820720b480782ad0206077c25a42ad9d46040e17980150bae040c3b682ad058e14fc63988650b0e3df45a68d1f0bd216d410a82a105b60fc420d453f855a0bcc00a810318e6161c5a685079a6a16d2156c10305e6005415682ce832f171c7bd410385e614f41b9853f032e29042838103058e18aa283c2f706e6040c29f87e905e614f40cb835d0a0e28bc2a0854e8a7f040c1648d4e82070dcc179853d0eda065c520837305e614f43b68103032f20fc3e387fb107620d43db855513ad040e3b682f30a7a0bdc1b980150a7e0d743ce82cf196207640f28213041e0de40818a2f0a9e065c3f5827b10a9153e44a8905153e1a5452a4103967a22540818a5486bb22ac0cb835c8a83065c4538555114114fe4688873134628c44d8453d9d123d3431d809f0142085c055800f040112ae53384ab1561141e07e8141944a2a7c0a08a54899b15e42bd8519081112d67e5803d1dcd122e7e4857d0af2004441e44838bd63e442bb447f9a1e15e2210c021080e3a5a032c58700c9107e72f87de85571e7424182aa8807176c75e833d1bad0fd61c1845319290ee61c18dfc87670c44642882c872b13843aa89c5130e33f21c0cd1f10010de627084cf145a12d21b9c5d7062220b42c08800868f144c65642c3802a0c4463883410f3a0cfc2c385b51cc638ca156c20f1ef907de28c85d90b220de42a540519a8a052436d85d2808b08147d9401583ee175c00a8311099900563b68051059e0ab4744801505861bc410786d105ee06dc541801505861bc402882cf041e1b440e68045068e334c55a434780a20b3c00a82c30de2083c36882d0855b1bc400a82c300a20b3c10786ce80a3005416182ad008a1bc463980511ace1b4423b821510ca371a028c2f7036e01441a386eb15050d1e02883110bae32cc556405185ee06dc02284e300a10b0e18885d71c661604556877502510ab600a806580ca128a0b9c30b01322af2022c0150b0a0114032ce831059011637880150b0a3e647428eb4802b1db417b81f700ca011400a8aac82830e342458db6808b0aa4188814918d605ca00ac015008a0b3c0e686ef19122a82022c01503ee019415483110f3a128c17b86f10bae0b2408581090d1605041568aa105861784361869f068e0e54022434785861784361869f11060b44022c04514ad0c7640684a9105d0b0e6668aa30aae2a720fbc2a905ee077c11685d1018905060e5823103ee0392032c2f70282359c0324141802a0bdc0db86ef00a301345b640459b6e12c43fe401597f2005416781e5008a175c17b86f109460c7c3ce88830552084c7698e9900a2165416183070282320c41642c382d60d1a028c5d705ee1bc42518015008a1e7416781d903ca220c1098ed3196208142a7805107660ed45608f251ccd01165fc80448297038c2ff40e5860a02641a3404585ee1bc400a82cf04260aa40f2879d196201144168205039a0c442518ed308a611e4028857f1a12026410f8f2b0fd2337c13d8c7d1ae616ba04cc305031a0c2a028c2cf0f3a) (q (ReplayFast.packedGroup 6 0x740a8407f80fe0634084856102ae002403f818d0212155c1c781f8831b01fc00481090ac2164c2b28557031a14f203fc07f06860e1400481cd19121584540838f839a3224135805515090e1600481cd191215845578009039a334c644856502520aec33186a10a4a0e0c55a8f7d169a0b6c10883f0868700240e6807f191215941a181cd070a1cac64443859912158466988a51cea20421a1c009031a002409486d11d06162423b8d7880ff04241a1847f00fd0d0e08485650012073466983430e563ca21a1c009031a0fca17fcff515710a161b28128831b36bc5328f990b0a080c75a41099006002600a8d4f00120b440048d4f050a0d0c1c2838f094a042441b881f09c2302c62e4109850a0d0c6a78009070a129440f81091a9e00241428343070a0e3c25288370d8e0bfc6a780090bc21b2430686c30cbe40040c6866f086d0e3e1428343070a12946a78009106e347c40f43859a9e0024546838515120e3c2ad8a871816138453b438f9a9e0024329810110250e1668f8a768687353c004810912f20d0c4ba838512e6302c2708960870b353c00485e10d8e1b244b0860d05fe063433788b88687347c4b04285821200246a788a3050a0d0c77a8c0b09c2224a1a1c8a30e0637742c3889d1d064042142c0091a9e178436386c91126183468f82ff113e0634337884e8213353c08480090fca26da09fc3450bb6079c2f9894909ca0d0a004c015082604fc00480f514320abc19e8d4d070a0e3c1424413827e002407a82af031a0e14245838f9b4a194c08388d8870b1bc442e418d9dce3f2c6af8d4d018a0924006818d02a23e747fc84df080a3daa1a7cd4d0daa031209fc015027d06de22a86b6827f06dc00480f51b4a04fc19e82af1a9a03d42ce41b7801204fc07a81091bfa0e34493885f067a176c07a8fdf129a0d3c0db8947149225121a7c27904f6031445a413f801203d409f80f50dd509c6433897b1176354c4b541b783361154346413f8bde37f204fc9271b4a232a004c271013e002409f856102af28a425b87f8827f0024138809f002a04fc6d281570ca606dc1a784a91ca609e406288d8869f21f442480c504f21e3c2e8860a836f21ec0838a1282af04244d084a9133d04fe0848925127224f442e819b0bc21b3433d83531bf209e406288b2801309c404f80150012353c2b281290ac201fc0ab813f036e39d47fb8a3308d223aa0dbcef5115a11a4429413f827e1fc20abc561112e39d452e413f8466291438e407f8ac2012e4b6849d12b100260848271013e00546fe8c89071e0e341c287550bc21b24360860d0cd2012c0db8da503a21db422b85fb0bc21b3433d86cb0d361b2430686c30cbe18c407f8e530336350c1a780090c0a180c19383250cb218bc09f815700fe18fc2098ccf0d8a10f427d45fb909617ec44344579b4a1784361865f14ba22043b188e701fe031430182790f1e1adc3058457064e1a223b6c9a9135e17ec46541b78212249c0db82f90f562d823aac2710fb9027e138809f0eaa09ac2ab8a1900aa07e23aac271013e00541428da50bc21b3433d875514323df413c829506a623740cd88488eab04247df88c8850b24e424e8934813f0a142b2826b04e211fc09487550b0a0154786809f1fae145a04fc233013e1c7444d849d11211d562ab87550eda3df414a8909093a23d23b6cfbf12291d56084801503a60be45bb447f8aae09ac00a847f00aa25ac24e895688ff00543704285802a04246dc427184e20a1423f85610b27285424c8a1e88ff164c142c285002a11fc395c5610d461cac53985910bb2067c529472b9cea126444646a3929a12644ac447f9bfa0a1400a838d0bc21b24306847f08d20c4c11687c314e50a166a78285145e164e2f086c30cbe122c329859310f2369c3fb45938962041c3d7448b802a24cc25887ca850b00546a782850ac225cc77a8e7514650a1600a828509161ecc329448b8b2637f2142c015021217846ff86cd071a19ec23f86a30ca61eb41168313018a09e4142834d064627cc79e90030ade32fc17f848a8d4700544a889450e56031426787550d620a4c0f38d5088ff042423f8da50b3b1ea4329447f8d92183423f89268b0736ec45b447f92a2253445a89451e26306477b427184e209ac2ab856508fe14f4532805513a514f651c83cb139911fe2b2847f14ca04a223fc5650aae0fcc7df853d02523a0c2c3876c87e700544bf89310797161c74142719f7e09c400a83cb0b3a347c6d288da8797250468f893684e33efc1388477079637f458e841317d109c6094816d871237f205bc0b704e211fa084cd4f02da0b4435187bf0f3a05b42c1812905220c6408485d90662262476b85f506c21b9467781b501b637dc2a383f28f3b05b435187bf0f921d743ce47c9866232da3dfcf8b0d4600543ce80f50ac2155c29e8ddb122225ec51a871d11491e763ce816d0f6f36943de479d82da00544aa477589d210147f1476d9152245438ec1d316111bc66d288488dc325c425489508d4705b46a786e10d462a042b082d08dc305b46a786e10d471a8c00a86eb8f76194a370cd650b0a138a351c0150f9905b60b682f501ea2f02165c599157d05b60b68d4f1d7e1a8a161c65f05960b0a36dc65311de041c42b46ab866236fa25fcda5097d1a8e7c580151a9e18aa34bc29d0516) (ReplayFast.packedGroup 6 0x6f2196c38b0712267a147c0df1c7d006600c882d103a0a3a0b4c1a7035a05a2147c04b02ae20b400a82f9177e3d52138cd0f0b6905a60b48db500f60fec4fe405b89b2024c722401980960e3c04b828f0816006423581290aca12e402d4019803200546bb8a0f07f6015c0d3832c80af025c19084d900ae09c40b843958252159425c84a111a636943e7438f8a3a3afc00a851d0c550cb63cd8c27044e372a192c1ed038e3392147c0150eba0a3a18ec3ff00410b0e30f8cf2851f055c6dc405b84663f3c773820f0422016a142c4d9062a39fc161405b981a016c6154157802a01fe0ab807f0aca0a14147415780fe155c0ab89e910510a3e758807e82af1d7403f40999b26150203fc04b00fe055c04c84d91b3a0c6c7288c110b8a0c6c1988f1f1d9a3b1c76185f4813302641474311889a113c2fc427181da3d720abc51d009601fc1388157063613646d581ab034a025c1488e491b96089c05e83fb1e4e283c22f8cd11c163ab20abc04b00fe09c404b84d902ad0c0e2088fce84e301fc025867f04e10b0e2008e06851f1ef46d2895484e30264025831b00fe09c4483809900fe012c18d858d04e313642008df31f4639ec278414181d63c0a04cc07f0282012c26c831b0bd216fc13884e509ce1a5c04c42718db238643e9846118650506025807f09b2050404b81af02af0c6c6c58e48828301fc0258caf08d604a425689511b4a23ba03fc07f009620b40d78fbd09ca139c34b8f80816f079c79e4099835e3e0203fca85009602641488a0700fe0cb436c8f33045a17142e08f310bd5026625f895c80ff376c28e804b063602644ef8299016e05042de8f6908f6162c687807f034a0c8c370831d02ae178436186c10cbe19a416c831d19aa2db20abc4b1131905060258299045a3cc479740b785320c6c26b81af140e38242e08e4f016e39340468d8a816f135c05b80bd0326140a04cc81b06ca1654370407f853e0c6c3d3882706c1012e00a804b013215842ab807f0282055c1388469154509c6161827100fe012c04c814102ae15841478fb303de0c0c47b84a50f890c0e743865d0cd20bf61c282d6858701fc02580990282055c2b0896484e301fc02580990282055c2b0899082af0e541f94141809602642b0900914e50266025856500fe0264072c3430251026603f80990b0a144c7858f531d1637cc10f80e508da16ec13c89691c22145a072d00b00950266025855704d601fc04c8aa708da134420081f91eb502be6748e028133282c025c07f015e039402580990bc232d40e680750282055c32981011b4a1f020abc6c90c1a0bf20a0c07f01ca012c65a81cd00ea178436180af058502662f08da5196a1b0c36481cd0d3e183403a8853109a10041388fed07061484428404b8132055c05785e101ca01fc0a0804b12ca1784366867b0d9218342058c89039a01d4494872f0e5a22dc7898ef718fe37e41928433019e066c61b869308b212844a942ff856e075a025c6c90c1a0e5402582fd948e09c620084d1192a373c7b3845301b216ac2bf900d1fde15ec2748f6c8283055c05785e10d9a19ec364860d01ca01fc42d88610dea21a41ca840103f23fb4422827118fe0fd46ff409982823694072807f05fa32240e682ff118a01d6189822d1dce0254047869500ea38f443180991b1e079c1fd857a85ff01fc2688da50ca637f408383831ece07e446142fd80fe211c37b81f910dd0506057815701ca01fc48d87211242050445881f91239050613d891d10b20e54729891e81cb02bc0ab807f01ca369465a81cd0db602ee189822d018a3b9c34a8075012a38f443180bb049103964c18739125a03941c788c081cb1784364860d0d861a7c2c68c7f09a21004229850f084902be03f8141015e0c4c11685ff1a360d0419f83fb03b102be0a080af01ca25a2151c279018a073465a40e59fba32d2057c0e500fe02bc0a040e580fe055c0a084d5062608b46aa8ed10b8a03920c6c22d01c9050603f818d02820a8c1a1812909660e7a151c07f031a050415185871d1a369418142a39b3e161c6f985cd0b8e0bf47ef4141831a050403f418d80fe0a8c236818d07723252151c2a30bc21b0c28b846f1ba204a2151c07f054606362f086c30cbe16343034157802a01fc18885610aca055c13582ff0252104c21b8513045a063434a82b71c7a02540eb8ee6886f155c2b08ab288270c641198349081613d426a846b0bd204443da8b3905222ca406882830cb6117217fc2990d9e04a20abc07f0622055c17f807f07e71594094875d0687161c74642ff84d60212147c5570ac22a8a0abc157062215942b0807f051e0bfa0abc3110ac201fc28e8157155611c47748e951409055e03f8157102d0c4600a831106863e1465a40af89a202bc0fc438f83f225a21c2c3231b7d0c4618887b706870c4403f86e11bfa0e0c5f8830f06623b5c26886b1098232546e787f309d203642e285bf1d9a02f2188c30f00fe135456f85e8810b0c3c26a85e90b7e17141988c0f1f623b3476385f5031e004c2b9847303620794212808506c10a3e74a812882af0c3c64285c31b4611c41478c071d4e0bf40ab8a68854710047b7428f88e2301c6d184d5054616e470183f9051d07e62008fe713e6173417e418d845a35347fc82211a3101fe28e801500fd055e0d483108213))))) (q (q (q (ReplayFast.packedGroup 6 0x143423885e91b82149c1d085b502d20e641388f5b030e060c090408f8a1a00e426a84711b823a4404782950a4e0e842da82a10732352c1388d151496063c7ad81218ae60ab2047ce47007300e436884a2807314346e08039011e3a0c2938477024216245fe8d99099e14141508d14811f071c01ccf991aba1624286852719ba353c2be82470072042c10181cd0b0e09e400a860102222e243dd8aff189630f4622832b1885022e047808a838717a42e283048117134420089fb1dd6193c7f4857d0af60ffc0a685cd0b16343c23184c70116079208ec11d132d023e200808e815f17942e9408f811e0a240e1408f89a2023c057899d0452380c144c46d094508a606b84750b7902be03c84d10b8617942e285bf1a46131c0578229038502be2e184d1098e348c2df85c50bca01e4057822988e2118c7668542815f170c703808f09a202ba047c4d10626100c1148e7b1d8a3dc44ef829505120954127808f044a389423185b8851308a426883130bd23b147b889df1cf6100c1448225049611ea144c2950b8a0c4c4ef82512006023c68a85b68453100c18984d109860fe414485e90626171414a8e271bd60c2c6c3808f08ea08a2144c40307fa0fe4261807b09a20c4c00d800d056e1574713830b1b0e0a24112808f04aa109c2688ec50d9e3ab2201c4d1080607e2114c31304a2095421582291e3913966848f7685d7202c17544cd9bce051a1aec4c5190107ae2868fe703ba07ac7e684070041058e1ae8d1c821b00f4076816302190ec619e8a62803f007c00881ec868f25cc1d8423f94c200544a38a5f047e239c116846914b6133452c82cd068e073452e84df8ab632d211fc23f13520c3426f8a5d047e26a43b284e514be055c2ad856714b2296c4ec85d51bc60a6c28882b7149a276c54244e594be08fc4d48015128e055c65a8fa914b108fe52f8015128e137c52e827b14c2139411f88d514b113962bf85911b1a156c52d423f9efe087c6a781cd047d137e00a894714be08cc3b28a610b0e015452d84cd14b214342da8d5d0a4e106407144cd899a297426f855714bd137e5308def1f76239a266ca4d14c23c24473833314be088402544c189aa135c00444bf8f3609de270819f04ee17da242cb891f062d3a1cec9550739114622880bc806f03ac01b8484858b0b1436e44b3896629b441a44b38aae20ca253c0eb1eb9122e00a8110890b0054089447f967617a223dc4630385119e07a8da4887729c44e48981115619d455b44219c822602110c4d3029227da07bca4b1e8d01de18c8d4d045a3cf44f980f70d2a172c1848221089630cc64b807688130c641168f3d13e603dc71b844b0a2a325c54843ff829e10820ccc1010332056a0d1c0c703450fce6888d0887bb09d40e48cc887630fcc4bb437781ea055c17c4007887614dc3208de9000e000435e83b0810f021c279407f933201fc4ca430d855e3f6400a829e85f70ffc45f405b80b614a208dc0e9023507960e181e509dd0bce6ae8a3707b90ba60d78ede859b143467a822d0a5a0bcc75d82e8851f384c63e422f867a17d20dfc59b068a313c05e40a78016029a090c07b045e0dfc0908409015a02e4138412185f60b3425e828f037e38141bf807b1cee048217dc22f0a5215bc2da42cd8a1a14a4286837f00f60c342f382cd05f50c361bf8527008e387a17dc4c9090a0482166c4c31a9e08bc2da856f0ae601ec2938371008e0ab671e830c851f08bc03d85bd0b6a335c225856f0a4e14a46458047055a133c261828f0a090ab616682ad03b63d12117c50d1a3a20b423b8d6e838f34742868d6e837f34042c384491a3a16d42db8c8b09d62fd20b8c259037d051e0ba817101da0dda02dc4a3007211b402d8c1308fd00e60a3847f008600fc3a984a3002200e4023848b1f321b4a0b5c46704e1051e2ea8f55094617540e380791a3a14341cb8dc905f63a6423d8467045e0dcc731833902d6064c7a081470916129c2d98d5c894f3df46d785de85f7128c68e81c700f20dcc6a582fb1d8a134c5428aac891715cc283447f838e00540f640e38b0e367c5a68f7d1a96038c21f847f09163dec2e38d171fbd122e31284eb0682340223fcb4d1a9610fc7be80e3002a161c69a84cd003e00441bf862503da0d04004831518e10c0e1898331060617fa239c39b094d10e665283bd077610920c6c3130baa07e428689ef045a390c34a88631c7a09dc6af886d031a320479c411d83a6005449140058c5a1a0c2498439000a0472237cc3108de04bc09c8bfa88df30c43ed8bf288c33d646f5445f801a300222ec4450b3d0cae29a8da0853f0a7c173c2f505ce353a14fc2f518be20b417a829f022206bc718429f86560a7a165c41b15150a7e17a8d5b05960a7c07a87bb18950a7e17a8d5b03fe0b2c405845d053e1bbc625445d85ea2cb467f8dde88b3134c64c4457803600340f6444f9442125c4e8443d888a1ffa21bc4d7086d0b9e73e832b061e1ee417344378baa377a213c4630855104e76d842682e714647c4817288230c4c75e43ff90aa04043e343f592161f1c0cc885487e726042aa897c87730abc6a643b7807e365a1cfcca5076e10a21cec96f1c52253a1b1ca3d071a29d2199c2af067a3532165c3331baa0d141b182cb01790e3e50d88708713010c0f641cb855e072a0dec095073a) (ReplayFast.packedGroup 6 0x1c438c875b0ef21e0c045879480e71a3c32480a100e601b40388169031a070c6a787190ef209043ca841504f2114c6cd87988387197c32481cd0486005415d8708831b102c0e181cd0319070e1128d4f001208843c1418d8816197c00a82bb00d61cc40f5872e82d31a3c112831f031a05a405841ad8e22387423a418d8d1e0c7c11280f508ea1dc46d283330e2105a63b880990ec1059600a872e8293353c0e681e30e3603de03680711c2902862138225031a10ac0ab80f7061e02843ca85d50b021e3424e877a814308940a480a11c361da2050c225031a10ac0ab80a10eee129437640a1831a0c3c2ea85811c66353c0ed806b03d23d142a9830f00de01b472e81ad053638f42ae814f06560cbc18584590142306c4ff84050ae632ec60e85a5182d03de112818d01ee052409481650abe27a43b440f7831a3a5400a818d01ee01ac14f40f7831a08940ab80f706ca1e2c25b86ec82cb178411240f79e6e03da0a4c18d0d8605240b281c3057a0054318816904510c7e039806d082d05a60b48224845301bc03687310ece05641148700857b08943c18ea102ad070e11281690f29059600a86c30cbe0b9c0b28f370cbe03dc0458fab0e5d03de28680f70baa377c037806d00e227c40e1837f057a114425e8c14857b070c2b98d64838703dc4f88d4f0a1a3e642bb87691f2634741c78db30ebe336a07bc039063e03da0b2cfab0e6505260c6842b02920af418c806b06620c0c11685ff0f4205940e142bd844a055c3cc80151f5a1cda121c06d00e2090a0a4c22502ae052438c87150d861a3c15e870f1a8e1c5c04c871e857b17543f94149829200542414149844a055c361864900da01c412181cd09161284324807100da090c0e6822502ae1a3c32f80091a9e0c6c269875b057a05246a380fd02de06bc3c544a18d861924038806d0486073411281570cbe353c15e82850e020404376448b9a9e1e0a241c22502ae1b0c324806d00e2120c398442b861a0636215818d09421c2c11280f500da01c46d2874909161b0c324848289430634199874a891708941d0818d885601b4038818d0e16385c3a483210c96120e7d48242831b01ac241874919ea06340cf87468907089402582210e8d11ee00a870888eb00543944467802a1cda231c19f0eb5112616d8484883b10746b8442b802a1c8a05ac0b51fcd08963d2822501321e1a213c7730dc6126c3b0438f80e601b46168c1e84530524269831b00d601bc039806d00e2377c34285c516aa2d5c5818449084e15cc06b80d90b7108963c8877f092a1dba058c157044a08a4058838f0932232a1c7c04b02ae126411089a6863b0054493422982ae089402580b1119a08844da4225844a15842ab826b009602c41148499063a23d447b805511f50c761108a7f08d229e2114c019009602c4114822114ae11a4528422991de038c4754225809602c41128dfd19121b1c1c681cd047e3c64110809114ad089600c838e8167012c4018091845a0c540628ee7069e094c13c80d701220adc305822906463cd2058c0b11509024e26c8e550856024c18e40b1802a0e74058875d1b4902c611980b10032038a058c01508ce0e7203dcb391652169c59f407980f201ec05880b31a25042619f822510c6042418440a9815602a4740431d80f60c72228c579111615f221dcb2d0bd106260c484508863020461244279a320c1a0ccc081033110262bf8578880704a42508a7687fb0fe400a8347020a0ff21ffc74f11410ff6519895b13d50fe6259883910620a862b0839282bf0a840af89e6874303d42f04321991a3eaa162c1cd1d81067e6e0819e8543060c15041cb8a36072a154c321055103be07782c4845f176c11743998d4626021bcc5c906f107de27381f6872f171c241432b8baa276a180cc4d095502d628980b482e300a43be817085f303f47f542cd9d6e0ab62868dc11fce33d478e818d1f9901de03b840885130ce41dc42778ab609c62f086c30d921924306824798fa371477b41ad872e373207bc5d50a1a016c60280f6833f07ac166410f802a10ea04cc4e11816026205fc8bf11da39bc42a409981322842028c051111d026637e84e1099e02fc08781ad02ba3e5c26585c904ee026425f410f891602fa081c0f5068e040c087839283031f1c45f810511d9043e08284b2820703d44f540bf9492067c05f84e10bf217dc2e48f9703061bf40f340bf833e13842fb85c91f2e35ec2fc84cf098e15cc16d80150206091c74980bf035a038406d80d505f2043c1e0826d15fe311c61f8c4117ee30d46248c4300da10c412b818109261882136c80b00961ec20cfc247033e02ac138419f830e3a4c37e84e1033e09b4506419f833e17247cb83011eca067a123ce930dfa037c12381871b320a240cf8d4503650a260c38e9309c209b62258e0d0365091e06f84e1099e17dc2fc85c904da131c225824682073a4c27084cf00720a2406f810306263b12081cacb02050a2627084cf0512132c26385c90bee0c04676428989c20a242fc819f0b923e5c1808f7e8543057c69f428988961664123827181b60054749898a848f1bf42708e3f141a33f47cb422983ce350208ec11d118d07962058008838f32d43e687d882d30c340ab41219046295425789f8811f005417c4039807211c42de8295011e037c01c84d50baa)) (q (ReplayFast.packedGroup 6 0x1544d9410986220efa080c5910a160abc19e83791b0103fe2c38d9f08fa04fa07ec0f51969016e02d8ce681c7016c71140cf80b61942059c05b1971029661c8070811b01c408081531032056a016c82114f6126c52940138386004c0168aa90386004c016812914aa0f2c54c849514f900b60468ddb00590286187833105d1022e5278de5112500b6045802d014238ec09440a1811600b40948343044a2a72045c02d002a022c094834301232a740d6807c811700b46098128805b00b4094808b011b29ec24c8a528117161c74180e280fb25944818da5153900b6016833308d2065c5518a9d137e155c36380b2805b0ccc6a781dd055a3472009c02d1e6e070c016807d011607ac094808d0122158440184c10ac2004c199809280270c4c004804b037a0d142088e6d021238bc0094093811e2efc6474091937611a454d855b196a1b1c0e6807501220022046c1eb011a2a5c0498a2308d22a6c2ad82a3036d024e03a8469039a137c54d408d866602c2045c5a10662340c03b407d805a070c03e87890b4201de198808b08d201da03ec1c3005a07ac4e0807d039a3cdc54f822d08d203141c982790aaa0234352869f0cf61ad41a785ad0b9e1022046c4690726155403a8a251b6e295203ec2bb1e6e2a7c33186a11c5a11a41c9402d838607ac114802d13f2270403e8093120a02347bf40939382024c2868ced1a3a35d45fe4093920a023610f8fa9051d01f648289c103d62a7c6788f0906460232016c1c3045207ac04988d5025201f42bf80a1137609ec01680f51b1900b646a89bb131e1644637802c8143353c0e6850d1a3a16446ba853f043e028203ec22f11aa02944dd898f04f600b42ad8a9b1f6607bc1c2867105ad00b602d827b11aa1e0465a860b0ca617846c686b7039e099419380fd0d861b3421986490cf637e40ca80cf0c52188c323861d04461de403e8155005a224c0db83151a5e2a5a052cd4f0a1a35747bf81cd1aea28dc10f879701430c8465a864b0ab631f44de4093838607ac46b809311fe3ebc2ad8d1d12020e6c2ec859105e5024e0e18229119e15840508093003208dc46d40938ac2178436486a70bb60abc19e8093068a25242bf80a51c1e0bc47db8ded024a1794757857105c902960f781ff0a762402049c33d055e176c2b085e10d961a6c364860d03d632240e881d5039a23f47da89011bfe0e0c0e580a51cb205140498dbd033a1f02049c6c50b56236c2298092814b016c47e85e10d961a6c36486a70d86197c38981eb109a07940cd80ff095236f41c883690a7102862b086c706a60d3402d817b0ac21c4c6c686b704ca10cc0678629014a19b431c832905a6028425888e4846f2794472422983d604a40e1822906620c3c6a781db1dbe08dc11cc6e5066217542868ddf1aea136c27e81b1051a17e211bc7a706e63472114c1c304522a7c40f84a514ed08a61148157120a074c6be86ab072508a617a85db06bd07ae00a81eb12cd0896199801883d700544a984991289070e4128a7f0936295a0d6c0f50031063e0c7823904762e620c7cb71046e2dca0c6c5e506c2332a0b4cf03022105960c28eec82b337d41648cea82930fe454984e3060215541c940f7901603d413640e581ca318c2d48c7481cb168c2d28c60817717e46ae84bb0bd10286058804b09ea336204bc443059d02366df839281170cc418d8303045a388479e808d0612063c0f340719046210c037c099105901b649f886b010222fa035c111012e362a02dc22500de1b0c1d0806f0d86089402d85e10ab6159c3b4806b00da01c4234870d1cba058c7c7407180da01ac79b871e80db01ac02d822500de1b0c2f0855b0ed2158438c84690f3101ae02d8225014201bc36185e10ab61da42b0867304f60d34191806b1b7e1e62035c225014201bc339805b04f60d3419186c300da01c43bc864b0bc2156c3b483211b7e119a02dc06f0d860894035805b0e82022c39f8e710ed201543a1408b80b61d0411280390e7a127439d405b844a01bc36185e100b61da4738855f0176022c3cc80e502523df41e5829501c5022e05083491a9e34741668039044a03dc045871f0e1a0d0c07140f7844a119c00a8d4b01c611b4392408b8116353a05dc22500de1b0c02d87691ce200543ca81490d45022e0e680f680b701bc335805b0f463ecc0f782fc80b7144c050806b1e163d4c02a871f08ce385c3cc803900b60c843c987070c66350a039c075017501be0358073011601bc3ab81f90ec201be039808b0c620894037806d00e205940c681690f0600543978159045a006437f80f5012e30820c6c06f0c6201b43ac80150e4e056411086f882cb022c0b2851d08c61d620b2c06f0c6201b479d816902ca056437f416980d607e2045c1691a9e07340d6818d00de01b4050864900e21de40e6823d002a09e432f863103d2022c393875902b20b0417c86f88117076c0f4806f0c6201ac036808b0f0a1ccc2008f4502b2381c382408b80de1434318806d0072149c7be8473011605641ce408b81161bfa0d6c1690a1a192431880a100da01c43ab87110ef208f43b58279007208fc2938d431efa11cc37d41698c9201b40388169035a05a432480a1044a01b4038818d1c3a1de400a87270e5e022c351418d8e1e11ec03787150c6201b40ac82850de505a632480a100da) (q (ReplayFast.packedGroup 6 0xf7a00ec01d066600b200ec01d003e135c049802d8702007c04c801d010a004c046807d0bc21b0c0168039011601546e888fe80ab007404c85e111aa36ec4dd40398132005401c402d803a026400f8381005a023403e80550bc101f600f8381011a005404c808b00f9023604c80130ace159454e808b8baa3d52016c099011602341c0802c811b02141d080f5013200746dd809f0026125c4da408b8026239424b88f08073160c494401f803e03fc01c401f810a00e400e80a1067a17d42bf83a10d92183407a8099003e027c4728ef714a5007e00f808d0565007e01c80f5002a026400f808b12c1007e050803901ea0e8400f8099012215fc1174091803a0054364860d1bc2004c048838b0b5a3bfc04f4039813205b401c804b056100e60468039083e026400985670bc212b404c80130ace028400e8055810a01546dd88e4811b304c00fc009039a005400e80a1013202ac00f808d00720e64057892904e222da057c01500720e6404c85670025023602580ba803f02ac00480a1011a0d1404c8085067a007c2fa408d839a026400e801500720e64080808c803f0abc042801508ae007c1d88151090e15c40578ebc815700240e680fd0132203c0258099149e00240e68099007232d40b180d481430ccc04c808501423f7c7c68d9f0b0e17cc27381f718d2321c0558d868143026479b8469014205b41ef40a18096005404c896100960264045408d814224a2042c08d105a021404c801512cd02ee00a89608143258c13b88b6811b0234042c085105a0264407408d811a353c416809902da20b404680a103c6021400a85bf1a3a0e0c7aa89ed13e202ec0838aff017e020422740bb911e125c43b40a1811a171c6ba84a2811b20b42e3808d0b0e15dc05084d508e20fec7ab8ffd03b102860468587105a3a0c2ec808d0b8e161c2bb82db01420e4c094854f07460eb45e5408d8bb202341ef80bb0a9e0e8c5e840bb814217641c9808d02520eb41ef882d09aa10e45ee40a1905a026453e4085905a026452a80a1105a021401c8099002a176c2ec801d00aa353c0e680bb01ab05b44ee90110ace29aa05dc5e10d861b24324860d196a22d41238398814302142e38e38810b20b404c8a550bb620b42df8015010a012c26b8c8f072a0236416809902d902164168099149d01460058df0802f171c2e58d4d0bda3542005c6ab003a002c7ed8355002e01440d281e70bea02146a28a7c810b002c17a801d00e201440d78085093e264a042c01d00a206bc0428a2b092a285a042c00b003a01c408c82f5072601440d78355002e3f6c0d281e70bea16fc2fc808d010a34141ac835b01aa134c27480bb02b631e40508c5118ae03842d28c5481c3127c55b40a191be028424d8a7081ab002c02881af06aa005c7ed81a503ce065a050c4551e122ac2046c58f032d021600a839c80a3005c005835906aa3f6c02881a903ce17d42fc85bf1925014600b86e50369005e00a81b1073a002c1ad80e11b3603540d581b1003a3f6c03b8017003a0054038849b058e0baa00bc88f00a20232005c00b1a9e005c1088efa802f005400e807100160b9c28885451a3a0e4c6ed821b053a341400b8597051a06940d482ab17fe3fcc4f6401788923572005c01d0726002c18c8c6505223f546a48335066e071406d8ee503ce08ac100848505b60652005cefb010a007400a83570016316432b86e9081e04742e5801703923ec200bcd050dcd002e0428015003e080c0858c2b0142005c00581ec81430d5c145829d003a0e4c084801d18da12142cb8ee303ce32f463b81a518a6124c0284085803a0e4c6ed801507be3bec1ab8085003e080c1088b890a6a028405c81a905560efc1fe83ef10ca310a050c29d04d6079c65d83110a6102161358efb0dd20a7400e8ddb1226021404e8f6104d1021613586e906ae0a2c14e801d072602140e48b89043214d405084850bf20c446ca40a19bb60f7c517826b003a079c2b981a503520aac20683ff07ce10c2042c26b081e172c7d8406f9c560e2457f401d8142055c6e085fd010a0cc400e806f19360bda050c157003a0cc43d38ec70bea02847e382f703560622050c1571a9e02842ea806f09b6377a050c01d066206b476387a702ae0c3c03780a109ce1f5405e81b105ed007600e82f702ad00760b081a9035e172c03781b7003a054460741b78372055c0db8d4f03d2171c1d285268373055c0b081af00de08e20dbc15702c20c3c1d7416182ae05842e58c0f049a35740378fb10bb20bdc37282391f4a3bb462d83ce82c3055c2ea831b0bd2172c607816105ed06b676585f6832f17d42fc8db1062e0e5a0cac44d1fc5055e037815702db0f040094157861a055c037840282b7367472881e71dca17d20aacf3f00a505160c38f22824b0c4c6118a031c7e06e4230833b060d027e51f89b080ab01544d781251356027c4cd89b10ace00640b6899e824b0c744d88055135e027c4cd85671f5d027e4d8809f00aa26bc3a28d4f039a005414d81e903b6249c65a855b134e26b44d982b70655027e4d989b1135602c404c89a680ab015411f89a51361015604f8f1b133626c401c89ab00aa26b40928019065a37fa092c0391356027c78d899b052a01544d689b107421b0c34f85591c8e267a04fc039136200544d58055135a155c04f40558e8a) (ReplayFast.packedGroup 6 0xf0413580550baa102c2358423054e020c0bb80ab174a2dcc0148d391526155404240ab810602ac5be8b07086a009402d8d291592097412d852f091a2e1c5bc8c2f170502ae0148f790c1e184433e861d005e34dc58a407d80c202fc1e0800500aa01f4205841908462dfc5d380ab162d01f6030800515be02fc1f280af01660f0413580550baa01f406c80d317be01040a98bd516fe2e9c1d480291ef20d9c30786150d0618e42a48be5088a120405e84f50f3605dc6508b6680fb175467c8061000a02fc1f280af01660f0402a85e50bae095405d8115001203040668b73161e2ca4163806d00fa0bea066ca43000a002402a85e504aa175c1758adf000a002405780bf078201542eb82c700da08740618b43164633dc3a6813b05f610840838b59092a09ec0d140c38baa16fc2eb863504760bec4898575164d030602a85e504aa175c5bf8ba7162e2cdc11d82fa8177020c02a815301762dfc5d38b171a4e187c67d40bb8bc617542f28371017621940604061800a02bc05985e30baa17940308af706e22f7c20c80bb10ca030c060cefd198e05d2059c275016501860608adf00aa2bb405f83e500c209ac2f180d501b2034c35f8481017a054c11984f50f362b9c28180cd03262bc206ac00515d2015457685e504aa2b8411d8f2a81872ba402a8aed15c208ec2f282550baa33e42eb811500120bec57140c1817e0f9457a836d086a0014574805515da102c2118ae10c3600ba05fcadf0baa04a42998129097204a456f84af194502e6574851f15e5022e02a818f161e2c1c11a8b0c801f09d456f800500aa17542e085bf0bca117410e801d0bee0b740e48201049e15f40078913083a063c587808b160d02ce2e0826f0af102be002804e80c3170421f84450aed01761e080550bae017c02e806101062d7409d8c031651026e02a80c901062e9404d848d0e9a2ca2055c2c3005d022e57086351619020e02a80c901822c3a027c055042d00ce0558af300662ba2002c0550baa17042df85d715b2001402380b9017608142a88083072602b42228d6b064a15f43ff8233044e02bc5ed8be315f62ebc5ca804f086a032412c808b0bee2f1c6778b6b02f60d2c059408b95b2001410285bf0b82011c05c855101060e4c05685d70baa35ac05d83250afa02bc57d824b16362e5402a8baf04b22f6c5f18435185e09845f68b6b02fa022c35c40af870620ac2eb85d5068e0e4c36f84b2815b2e3c7a7408395b2001410285bf0b82011c05c8551017600742e0843d0aed00c61028ad8800f2cd429a8b24800b001413580ad15b217541f884410126001c579803115c612243a683fd025e04e470084a515ca2b9c682846b08f2299c0df83628063015457685e30baa16fc2e285e50bae08146fa815902222bac07580ed0466054c12c8ae5055204cc573816715c2094401886b31ba60d24178808e800f024c1e080550baa04d404182051bea05640758233168e2d1412c80068107024c09e813b026a0f042f185d50b862ccc58f8b2100560614041882d19be1ee468284ff0992077c057408381ea049a031c3770fc5001e00386550c26018c69981351695001e064826b0b7e171413e827f0692169404780f505e201c409a813d16a609845a0400595b207342f185e50bae2bec002847f1bea03ac5a88135038e01c2002c0ad000a2bec09d8f73091207342ea8805191201c2002c0ad07822b6402a85e30bca2bec5d78bcf17b600ac1b4800708fe00145a88205010618447bc408380aa2ebc0648bdb0bc617542e085bf0bca175c2a88b9503e62fbc0418b9d04be030c16980e7024635ec781826c810711143f78165003a2dac09b8070800f01545d780c90baa175c102815902222e546fa823302a63de40738611018618745ce808304962c6a002cbdb017e00141028b94800b04b402a8baf01923b54307800517da18b407480071a562fbc6178bc6817f17042df8ef8815f015459482d305c602bc59240ad825202fc0568afa817f02fc1eb8128817f04a40568af2817717541b88419075102e62ea83e50d7502be12c81f51ef102b61f183d880ab015425140ab805600a45bd40a197ae0f445f3409187b60f4c57c408d8252178c2ea8be715f60f0c5e783a308be07c401d841280ab3f1402a408585a203c201cc039011901562ea85d7010a2b6410a80a100aa024408880f7164204f45714091810a2b6410a80a101562b9c04887b90159024656c82150156021457380a1151e0244056c13315c902ae0428ad9014202ac0568091026a2d02056c5e30bca2c840b7812d0f722d02055cad9027a0282048c5e30bca175c3dc814080ab178c2f285d716d62bec02a813716a211fc3dc809081432b7c049c071003a175c2ea8377106d00e65778b5f0bc617942eb8039026e062c21d809181d605a2046cb5f0bc617945778039026e0bbc21d408595b2037c2e085c504120d6c047808d0122099c09f80850f35024606f85bf0b8a06ec7258155030e0bc2046c35b011e037c2df85c51a420dec1784085810a17ac152408b8bc617942eb8afb16d604dc098847f094e2d42042c0b9015a05aa03ec1d31db100e601c8b4880ab04c410a8afa80732bbc0988b5e805b2f9c57d81291f86336c1ea8bce803b0074416401f856a401a00ec01f09ae00b453783810132004c1e0801d08d2)))) (q (q (ReplayFast.packedGroup 6 0x48c58f403980aa18dc14186550c2618f4679805f0002009c018803316620b546828b1e8067175c0888cc102ce2c040bc8b128063175c5858c03164900b602a8003042e00bc00185d5005a2e5401882331996056407a87d1164900c60178003005a2e54002805515a218dc00885d7199603d43e88b250222054c0b38b0b004a3624679402d805e01540028ad10c6e00440078259006209fc32a86130c7a00b40d04031805e175c2ea823308ae00c40198df50fa22b4a019c5d5003a014c56240318bae0e640e68cb50baa2b0c2eb8fbb073100be02a8003043500b61698cca8033389412740118006015410b83c10baa004400c8af3000a2be4756836f15ea0f2457d4019800a004457c83d315f50046002801100322f340488be68033001400883c101421754001805512861aea008c8070006013a004c5d50746178c004400f80aa2b5a004cd63073d000e001800500aa17542eb800f17522f9c1a38093003200cc00481d3046a2b0c5cd827b03920bd44e3400980aa00140048637000617540078be707be0f0400c80331a4e185c32c8205175217942eb801104aa093c0e4837502062f1459c8d070222059c5b44019800a2ee4007c0550012000c2f185c50bca175c018800f003208cc01681c905a60bd41ba82e3060e00bc5d78b85178e2d4411d817f163604340af847f0256046a017c0550baa175c049810307f200bc5a38b29026204440ae8b5c805f17542eb85a9158627243488b7916460d2c088815d16b100b60168ad500aa024c2ea85d7068e074c56185a915ad00b602a8baf170a08d45ce4019801e00c402a8005001218dc00185e500320d2417a81c9049e00445d78b85173a00a412b8fc10caa184c02f8fe507823f0c1dd8bce8033003c01880550012000c2ea85e50bae00640e4837505c600b4049801102060fe412a80390b5200bc4e48b2316f20d2c7d3816716b100e602a8b29168e3e9c0b3813116b900be01483e10b523e5412d8ada805b0154002863700922ebc5c28bc716a200a412d817f01c62fbc2b9802d17c60f04216805a803300c402a8005001218dc00185e5049e00445d78b85173a00641e0802d0c8a2fba00cc05500061794018824f00222ebc5ce80090c6a2e12008c5d50126244a007c03100aa0872004c009040a2bba004c00315f6024c2ea805515da001457c85a915861e7c2eb834701a2179410e8ae901721a440e98255049e2f7c0e48af706ea0b8c2168af115ca096c0bf80ce80072b7c02a8ad70a5e001400780030b4a16a45f58547177200145eb83d102520fbc02a86370baa179410280330052349c69c861117c218741b88bdf163209540178cfb0816054c43280088007003c297800500220f0400c825d0072081402e80550c6e14bc35486990d06186402f8d27000600cc5c3842f0a8e2df201cc01904ba14bc007800500220f040ff81fd177200e45e186a90d32151c3418619176a032c001842e803314bc007800500220f040fd81ff03fa175c1cc80550c6e175400c8033008e087401c869d0d32195430c827f019633cc119802700dd00e61e0826b0a5e16fc2b4856d003a012c05884470f3600e442040478782015431b804700bb15b42b480538bae0dda023c69d0caa0a041a4808e80672e041028bb8803300a47bc8f950c2e074c60440118baa04a404883d107c22f5c5e686bb0a8e0e8c6b1804717d6102c58c8b8104ba30ea007c00515f216a466f400580aa17540028adf017e014c0088aed0172085c0078f8715fa16948008ac2801f001402a8adf017e014c0088aed0172085c1e0826b0baa024c56185a515fa09d4007845d1ff60522008cadf017e014c1f880050066015400c8b731746147c02e86170d02087410b806100aa2dcc28f8441078217542f282db077e02145d3801108d611e41b58b0f00fa093c04e40618782175429780968033001402a8217017e0f0400280530066032456f805f0c2e1a041f885d500c214bc7c380190b4a2e1c5e9851f012f1f8c2b540198a5e0f0413585c10b8615b42b48a8103fa07fc00c804b190615dc0a18a3680c302fc1e0800500a600cc56f85d50bae0d1c04980610b4a09745618f9503a62b52049c5c1003a03d41ee8ff080c300140308ad481071554150407d905617540e480f50126126c545406195be001402a85d5043a02fc1e080530066032402f860f0c860fc422085c50bca0704030826f03920b74171814901260c1c23c8135027a38fc5a04061817e0f042e285e5173e09d422e800f0be20c12004c0090185014e56f80bf07ca02bc059826b00aa018403e80ab0c4e014c05d80c716ba33bc04d8bac80a701542f2800501061afc1278adf017e0f94069815301b217540558cf900fa018405780b3078209ac2e085bf019203340148f790182185431c80d5012e2f6424784f716ca014c0b284650a96052204bc443012e18ec24040d58bae3d72066c0c907ca175c5be80c1004e3d7459140838156189c03e8061000a2b7c05f83e5010602ec0668b7d160e009406040cd810601542f282550baa33e41e085d700523de4308861d01822c5411d8cfb02a6045400482fb166903061e085d51a522b24297882b093612ca05dc00515be02bc05980bf078201545d28b7300522b2469c84910a5e2d1c1d98200815701f4030800515be02fc1f280af0166) (ReplayFast.packedGroup 6 0x1e411685cf0a32026e655814f03ad00ae03c8fe7080e00ac25e82ff1abd01360268093812601c424f809a809b02640334033845a0c4c73c80331bde00540198323015207340e1805500d61984110804c80670c4c01940a9863202a4019c033000d02a6719822d01520c6414c86cf00962a42054cda9053202a200ec01d1ce500e600e803880db007403640a5803a0292038c01d00e102e600e810e8167007417540b1803a0d8a057c01d07e9011600e8044815b007471a40ab803a24aa053c01d0e69028e00e89c2814300744e4409d803a285a04dc01d1441025e00e8a3a812700745154091803a21fa047c01d1131023600e88aa8117007442a4087803a23b2042c01d122d01fe00e890a80fb0074468407b803a2462037c01d156d01ae00e89ca80d300745674067803a28f2031c01d1529018600e8aba80bf007453a405d803a21ca02dc01d115d016600e88f880af00744444055803a2612029c407000d013e1898297050e3464016c14d0611009e0138ff91fce0df4014c3131fce08b4016400180520002025c221000d01262008006808f131c003403b89a6001a01cca8b083601c2017c30f005d00de3f089b88003000478b403380021602018c0010ea100be0008c84805b00046fd402b80023552014c0011b05009e00085d2804b074c6ec4023800217a200ec01d13a9007e7e983b9045a0a2468a8d568037134400340198132001a009c0011ebd004600083190b02001a007cdc103f2067a004c20f1655001e009880107820482002c57f0b5d000e28d801b04620ad400f8ebb1cd100060038001000600141f48eab00aa16dc66f8263015a08345e18ba10b4a2efa001c0070012178c2f285d7000604446d583ed00220ed40078f2d0f3620b2008c009000e000c1f685d71cb620b4686850080070004003800500aa16e466f807b0dae20b428085e31ffa019c00485d507da113405e800f07fa2fbc0018bae80130004003800507ce3aac02a85b707d6337c13180ad041a03945df4007800a00042ea8011000e00ec1d18e0b074d001e0048005000217542e085bf000e008c1ef4007801200040038129000a17042df8bcf078a2f6c01183bc800f002400280010b8216fc00c8007004708342a64019800a01542dc81290baa3aac1ef8bdb078e2f9a004c12900122ed41e68bbe801304a40048bb107ae2efa008c0050021003e00285c10b7e3dd2003c0090252001402a85b90bc617541ef83ab17de2ebc5f38bcf084a169c07d400580022b641098007000a009c00080550bc617542f285d7001e008c1f483e7170a2f3c244894f14ce074c41688ed00ce14047fe80188047001c3a6800f000a009c00080550baa17942eb8071101620b409c849b129e299c0338b8500462dac0e981a700320602007c02515b200042e085bf1d3600a400385d5001e0ff2014c007004a2b6402a85d50b8216fc2de80290aa20ff2014c20d000100960038005004e00041f483e7005201542de8489004a29c45b985a9170100a602a85bd004e2e8c5e685a90fa100962ea84890a3e299a003c005000201542f185e50bae001c12a80250222051c033882d1e56069c0458eed1c4a1402012c0550bca001c12a80291e55001e01380710baa001c015802d004a2c8c28f82ca804b00042f185d70222300c01b80250a0620b2016c0010bc617942eb847f180600dc5b5813316a1001e00085e30bca175c06e800708fe300c796402b8002175c5998c03006e2d8c0998b4a800f000456c820d000a009c02a85e30baa17042df85d701ba0f9c2de855102920e4c2848c03000d00a602a8b23165208ec57f4005805604a40138ad9000201542f185d50bca175c1098de7099a0954405800505d62c8c594823b041a00a423f81170ac500ae094802715b2000402c80550bc617542e085e50bae036c1098ca900d2029c6f3803b04aa00a40c0880b011618241398573030613b42148d0f07e633441c383df011a2f22014c0550bca09542f185d508fe2c8c5948b3315fe147c11d890e804f2b6456f85d50bae018a012cad9000201542df85c5010e3c440c6402397da2f6c246874c802301542db40058bae0442000c0050002003e41684770945001600080550b79000e2d38be680030014000800f15be16a456e400180aa000c10d80010bae0e6402a800515a218dc008800f000617542f2802304b200941a482f506c20a0403f83230caa184c693805f004e00ac15f865d0cd20b646708b5916422d8c72d811102b2015c69d4025801e0014001801115a2000401182590bae0e6466582d302e200a401289c9013e1f9c1d081051b8500a62f185d50bca175c5ac8b6b01ea1f445908e5b02b208cc0358ce31a762d8a012c81700e2067455b8aa901322b3a011c0550c6e2e445ad80250046017c30786170c5a19643568b8b19960b4c16f8b450262047c0388499101100965ad80550bca0d241b08fc50046017c30b86190cb21a4c1408d0b0d5e028c5cb8b9308b634542f884f51de1008e2ea85d70046009c015802500522c945c68b0b16de044c088810d02b23c5467c400180aa001456886370022003c00185d50bae00bc016834905ea0d5403f8039046600045c5825b050219543098cf300be009c01840018baa175c12c82810caa184c31e8d2719e6017c000802700662c8c598845705aa)) (q (ReplayFast.packedGroup 5 0x1e00a8003001e00e46b681cd018a12d413c809b167a007405580550b62115435a868d0d3e066c6db8056800736740264001800200cc189822d13e60c24189806100450006025802b055e357c0008ee7000603b40218020800700047e78ee7041e00047e7822d062600ac7598ee704220abc03c8003014a037c2f5820305d9000e0008ee700560abc6af804b01e60784010400180560abc6af822d06263acc73583b900f23cdc01c804b005a000c6c2800f0002003401a80950082022419c801f0bd6001c2e6857b008e11147ce803b024a13e45de8bb316c22eec1fb8bb68003012c0158003005a0abc6af822d06263acc03c802101f203cc0008cc905da009c0af80a4804f082c10380c480430abc6af822d06263acc73580790d1602d4664835d0001000e1578d5f045a0c4c759807901da00a401e80210d16000c66485dd004d00b601582af1abe0ee403c82e1005a03b401e803100d602d2016c02b055e357c03c804f045a012c189802d00061a5443a402d80960abc189822d1cd60ee416f82e1004e34b4345808900e206cc237402b805600b4792804b045a01e41898073018a2a4401f80030d2a38f4010804f1abd01ce015804b1e6e00e400a8687001e01cc02d805f1cea019a015c02d009608b47738fcf00563c8c43681910422083c07780a4805b012c116831313e63cf4184844b010a08b4189830900f2014c03b822d1e7a27cc2258313005a325c0248a9080a708b480189f30112014c71e40859f9e325c1498077005901f602b838d012101be15c807d0156199404f4069803601242124055813a041c0484045802602340378097014e021201dc03b047e00740228e56805f353c01c4013862a00ec0114011802200bc02a801900ce016c0098055005e006403d8081002a27c40594055886e004e00c801500aa00bc01c801300f6074c6d68667016219da012c07b004a01a2009c015002600643dd40a98c9a0912053c19900e1026e13c8295052202e204cc39d00320152003c405000d01de0a6800680d713140034061897a001a027c14f000d01360328076805b3444272402b86ae0512014c31302e5003e053805500ca0e64003809903f2003a00bc5910bb2302c2fa84dd064613ec33c8350801f0c4c1168017018a3b9c12980d7001e00a405b81e7067e1dd405e4029868200b2007c0171dce0c4c1298221018a09e400a822d001e3fe4027805b00aa018402f867500d5003e0268279001e00e411685cf0a2635340418249080a15ec2bf85ad0d6a35a402f40178056005c04d8d6b1fce00a420382fe813708b418985cf0a323d4404d402b8152168401540a98b42) (q (ReplayFast.packedGroup 4 0x9ec1c1800d000e019a00bcd4f0026003c00a800500060ae400580390f7601ec00b80b1004a09ec1c1826316ea01a4289814a801f001400a800f1f5200e40e9807a801f00140004003802a00640e6805f000601d400780868033006c00a801300ae017c15d865f003219cc74f823e8037005413c827b010e000406284691e6e07341318d7d0071005600a8098802f39bc009805a8017002c03880650936018a005c06500bd001e024850d003614ac034842900260eda002c0191059000e00c800300ca004c002800b00a20bdc3558f4d0072098c003804501063c240578b6c800f019400a806d068e2c72002c019002a0e7400380190026000c00e80050146023c03f827b002e003605482ba800b000c00e800700261154006808b00ba001401c81d30576199c03e8676800b09ec6a781cd05760a3c331821f0c1a00147bf4017839a003e0e9802e801b000c0068059092a021a006c003003a001c009800d0072074c00b800e803b00640328044802f066c040845504f6148c00b8082801f01bc01c400d801a00dc24a809e801b143400c8013000627c4003808100ca066c0228b11160a115413d8601140631e45d540078032024a001cf370072006403280150026003c1898469045a000c003826b0106026c05680a115223f3c06282c500a5) (ReplayFast.packedGroup 1 0x41680110002002c66f40018fd200140008017002a0ae4009800308ae1b7400287bb00f609ec0048b2e8007003c0028003002a004c02d807b1cde))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19718 : (runProg 6 (evenMask 217) (s19718,get4 s19718 0) p19718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h61 h64 h76 h84 h93 h106 h107 h116 h117 h118 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have good : Claims4 f s19718 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4860 u45 45) u76 76) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z969,Z5695,Z969,Z969⟩,⟨(R u117 Z1905 117),(R Z6762 u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3319⟩,⟨⟨Z267,(R Z5014 u106 106),Z267,Z267⟩,⟨(R Z1207 u20 20),(R Z5799 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2080,Z3633⟩,⟨⟨Z452,(R Z5287 u45 45),Z452,Z452⟩,⟨(R u93 Z1487 93),Z6034,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2501 u108 108) u128 128),Z4099⟩,⟨⟨(R u7 Z723 7),(R Z5415 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,Z6382,Z1706,Z1706⟩,Z2831,(R Z4625 u45 45)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4880 u45 45) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1044 u29 29),(R (R Z5723 u107 107) u124 124),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1961,(R Z6980 u116 116),Z1961,Z1961⟩,Z3382⟩,⟨⟨Z298,(R Z5045 u124 124),Z298,Z298⟩,⟨(R u84 Z1227 84),(R (R Z5827 u45 45) u63 63),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u44 Z2250 44),Z3780⟩,⟨⟨Z531,Z5324,Z531,Z531⟩,⟨(R u126 Z1546 126),Z6110,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R Z2581 u49 49) u54 54) u58 58),Z4256⟩,⟨⟨Z782,Z5601,Z782,Z782⟩,⟨Z1757,(R Z6494 u28 28),Z1757,Z1757⟩,Z2878,(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4902 u63 63) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5754 u106 106) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R Z7118 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3506⟩,⟨⟨(R u7 Z335 7),(R Z5207 u63 63),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5856 u63 63),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2334,Z3858⟩,⟨⟨(R u93 Z628 93),(R Z5372 u63 63),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1595 93),Z6174,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2655,Z4359⟩,⟨⟨(R u1 Z817 1),(R (R Z5630 u45 45) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,(R (R u61 (R Z6563 u28 28) 61) u116 116),Z1818,Z1818⟩,(R u121 Z2951 121),(R (R Z4776 u45 45) u76 76)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4944 u45 45),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1146 7),(R (R Z5773 u63 63) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2058,(R Z7692 u28 28),Z2058,Z2058⟩,Z3566⟩,⟨⟨(R u71 Z369 71),(R Z5267 u63 63),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1374,Z5954,Z1374,Z1374⟩,Z2430,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨Z682,(R Z5391 u45 45),Z682,Z682⟩,⟨(R Z1656 u128 128),(R u61 (R Z6311 u28 28) 61),(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2677,(R (R Z4559 u45 45) u106 106)⟩,⟨⟨(R u84 Z902 84),(R (R Z5670 u106 106) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1837,Z6654,Z1837,Z1837⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R Z4829 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4865 u76 76) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1001 84),(R Z5700 u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1919,(R Z6843 u28 28),Z1919,Z1919⟩,Z3326⟩,⟨⟨Z285,(R (R Z5019 u106 106) u124 124),Z285,Z285⟩,⟨Z1212,(R Z5804 u107 107),Z1212,Z1212⟩,(R u44 Z2151 44),Z3651⟩,⟨⟨Z472,Z5293,Z472,Z472⟩,⟨(R (R u93 Z1497 93) u125 125),(R u61 Z6047 61),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R (R Z2506 u108 108) u128 128),Z4191⟩,⟨⟨(R u71 Z740 71),(R (R Z5464 u106 106) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1724,(R u61 (R Z6411 u28 28) 61),Z1724,Z1724⟩,(R u117 Z2854 117),(R (R Z4644 u45 45) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4884 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1054 93),Z5735,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1975 u118 118),(R Z6996 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3388⟩,⟨⟨(R u71 Z320 71),(R Z5050 u63 63),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5835 u45 45) u124 124),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,(R u44 Z2254 44),Z3793⟩,⟨⟨(R Z545 u107 107),(R Z5344 u45 45),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1579 u29 29) u63 63),Z6126,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,(R (R Z2608 u116 116) u118 118),(R Z4275 u106 106)⟩,⟨⟨Z794,(R Z5610 u106 106),Z794,Z794⟩,⟨(R Z1763 u106 106),Z6514,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2897,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4926,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R (R (R Z5759 u106 106) u107 107) u124 124),Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R Z7134 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3528⟩,⟨⟨(R u7 Z340 7),Z5236,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1328,(R Z5866 u124 124),Z1328,Z1328⟩,(R Z2344 u125 125),Z3862⟩,⟨⟨(R u93 Z635 93),(R Z5376 u106 106),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1606,(R Z6194 u28 28),Z1606,Z1606⟩,Z2659,Z4447⟩,⟨⟨(R u65 Z849 65),(R Z5650 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,Z6602,Z1824,Z1824⟩,(R u121 Z2956 121),(R (R Z4783 u63 63) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4949,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1161 71),(R (R Z5778 u63 63) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2064,(R Z7743 u28 28),Z2064,Z2064⟩,Z3572⟩,⟨⟨(R u1 Z389 1),(R Z5271 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,Z5974,Z1389,Z1389⟩,Z2441,(R Z4023 u76 76)⟩,⟨⟨Z692,(R (R Z5396 u45 45) u63 63),Z692,Z692⟩,⟨(R u1 Z1663 1),Z6330,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2689 u20 20),(R Z4571 u106 106)⟩,⟨⟨(R u84 Z906 84),(R Z5674 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1851,(R (R u61 Z6683 61) u116 116),Z1851,Z1851⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z4836 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4869 u76 76) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1008 84),(R (R Z5708 u106 106) u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1931,(R Z6867 u116 116),Z1931,Z1931⟩,Z3352⟩,⟨⟨Z290,(R (R Z5028 u63 63) u107 107),Z290,Z290⟩,⟨(R u84 Z1219 84),(R (R Z5810 u63 63) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u44 Z2198 44),Z3690⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z5304,(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R u61 (R Z6063 u28 28) 61),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u121 Z2542 121),(R Z4215 u106 106)⟩,⟨⟨(R u71 Z748 71),(R Z5485 u45 45),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1734,Z6430,Z1734,Z1734⟩,(R u117 Z2862 117),(R Z4667 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4889 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 (R u93 Z1067 93) 117),Z5740,(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨(R u7 Z1986 7),Z7038,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3452⟩,⟨⟨(R u71 Z325 71),Z5193,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),(R Z5841 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u44 Z2258 44),Z3823⟩,⟨⟨Z551,Z5358,Z551,Z551⟩,⟨(R u93 Z1583 93),Z6134,(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2619,Z4291⟩,⟨⟨Z804,(R (R Z5615 u106 106) u124 124),Z804,Z804⟩,⟨Z1788,(R Z6538 u28 28),Z1788,Z1788⟩,(R (R Z2904 u54 54) u64 64),(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4932,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u118 118),(R (R Z5763 u45 45) u106 106),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2023 71),Z7243,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3545⟩,⟨⟨(R u7 Z344 7),(R Z5245 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1340,(R u61 Z5875 61),Z1340,Z1340⟩,(R u126 Z2382 126),Z3868⟩,⟨⟨Z647,(R (R Z5381 u63 63) u106 106),Z647,Z647⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6226 u116 116),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R Z2663 u116 116),(R Z4481 u45 45)⟩,⟨⟨Z873,(R Z5661 u124 124),Z873,Z873⟩,⟨Z1828,(R (R u61 Z6623 61) u116 116),Z1828,Z1828⟩,(R u121 Z2963 121),(R Z4792 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4981 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5786 u106 106) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2070,(R Z7754 u28 28),Z2070,Z2070⟩,Z3614⟩,⟨⟨(R u65 Z422 65),(R (R Z5277 u45 45) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,Z5994,Z1393,Z1393⟩,(R Z2452 u107 107),(R (R Z4044 u76 76) u124 124)⟩,⟨⟨Z702,(R Z5402 u63 63),Z702,Z702⟩,⟨(R u65 Z1692 65),Z6354,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2758 117),(R (R Z4587 u63 63) u106 106)⟩,⟨⟨(R Z938 u20 20),(R (R Z5679 u63 63) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6731,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z3257,(R Z4842 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4874 u76 76) u107 107) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5716 u63 63) u106 106),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1951,Z6926,Z1951,Z1951⟩,Z3359⟩,⟨⟨Z294,(R Z5040 u124 124),Z294,Z294⟩,⟨Z1223,(R (R Z5821 u45 45) u124 124),Z1223,Z1223⟩,(R u44 Z2245 44),Z3756⟩,⟨⟨Z503,(R (R Z5312 u63 63) u124 124),Z503,Z503⟩,⟨(R u126 Z1541 126),Z6082,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 (R u117 Z2550 117) 121),Z4231⟩,⟨⟨Z771,(R Z5506 u124 124),Z771,Z771⟩,⟨Z1744,Z6450,Z1744,Z1744⟩,(R u117 Z2866 117),(R Z4691 u63 63)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4895 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R Z5746 u63 63),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R Z7072 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3472⟩,⟨⟨(R u71 Z331 71),Z5202,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1288,(R Z5851 u63 63),Z1288,Z1288⟩,(R u44 Z2262 44),Z3829⟩,⟨⟨(R u44 Z559 44),Z5366,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u93 Z1590 93),Z6150,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2634 u49 49) u59 59),(R Z4312 u63 63)⟩,⟨⟨Z808,(R (R Z5623 u107 107) u124 124),Z808,Z808⟩,⟨Z1814,(R Z6550 u28 28),Z1814,Z1814⟩,(R (R Z2928 u118 118) u128 128),(R (R Z4750 u63 63) u76 76)⟩⟩,⟨⟨⟨Z141,Z4937,Z141,Z141⟩,⟨(R u7 Z1135 7),(R Z5768 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,(R (R Z7529 u28 28) u116 116),Z2052,Z2052⟩,Z3550⟩,⟨⟨(R u71 Z364 71),(R Z5258 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R u61 (R Z5915 u28 28) 61),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,(R u126 Z2394 126),(R Z3988 u76 76)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5387 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1644,Z6294,Z1644,Z1644⟩,Z2669,(R Z4523 u45 45)⟩,⟨⟨(R u84 Z892 84),(R Z5665 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u44 Z1833 44),Z6642,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u121 Z3055 121),(R (R Z4797 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5002 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R (R Z5791 u45 45) u107 107),Z1182,Z1182⟩,⟨Z2074,(R (R Z7768 u28 28) u116 116),Z2074,Z2074⟩,Z3618⟩,⟨⟨(R u65 Z431 65),(R (R Z5283 u107 107) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1443 u76 76) u124 124),Z6010,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,Z2463,Z4079⟩,⟨⟨(R u7 Z710 7),(R Z5407 u63 63),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z6366,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4603 u107 107)⟩,⟨⟨(R u84 Z945 84),(R (R Z5685 u45 45) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1899,(R Z6746 u116 116),Z1899,Z1899⟩,(R (R Z3261 u125 125) u128 128),(R Z4856 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4861 u76 76) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z997 84),(R Z5696 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u117 Z1909 117),(R Z6783 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3321⟩,⟨⟨Z268,(R Z5015 u106 106),Z268,Z268⟩,⟨(R Z1208 u20 20),(R (R Z5800 u107 107) u124 124),(R Z1208 u20 20),(R Z1208 u20 20)⟩,(R u121 Z2126 121),Z3642⟩,⟨⟨Z453,(R Z5289 u45 45),Z453,Z453⟩,⟨(R u93 Z1490 93),Z6038,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2503 u108 108) u128 128),Z4100⟩,⟨⟨(R u71 Z733 71),(R Z5416 u63 63),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,Z6390,Z1712,Z1712⟩,(R (R Z2851 u53 53) u63 63),(R Z4627 u45 45)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4881 u45 45) u76 76) u124 124),Z35,Z35⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z5726 u45 45),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1963,(R Z6993 u28 28),Z1963,Z1963⟩,Z3384⟩,⟨⟨(R u7 Z316 7),(R Z5046 u63 63),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1228,(R Z5829 u45 45),Z1228,Z1228⟩,(R u44 Z2251 44),Z3782⟩,⟨⟨(R Z540 u76 76),(R Z5325 u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1553,Z6114,Z1553,Z1553⟩,(R (R (R Z2582 u49 49) u54 54) u58 58),Z4263⟩,⟨⟨Z784,(R Z5606 u124 124),Z784,Z784⟩,⟨(R Z1759 u106 106),Z6502,(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2884,(R Z4727 u63 63)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4903 u63 63) u76 76) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5755 u106 106) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R Z7130 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3517⟩,⟨⟨(R u7 Z336 7),(R Z5212 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1317,(R Z5860 u124 124),Z1317,Z1317⟩,Z2336,Z3859⟩,⟨⟨Z629,(R (R Z5373 u106 106) u107 107),Z629,Z629⟩,⟨Z1597,Z6178,Z1597,Z1597⟩,Z2656,(R Z4367 u63 63)⟩,⟨⟨(R u1 Z823 1),(R Z5636 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,(R Z6566 u28 28),Z1819,Z1819⟩,(R u121 Z2952 121),(R Z4777 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4945,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1148 7),(R Z5774 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2059,(R Z7696 u28 28),Z2059,Z2059⟩,Z3568⟩,⟨⟨(R u71 Z370 71),(R (R Z5268 u106 106) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1375,Z5958,Z1375,Z1375⟩,Z2431,(R (R Z4019 u45 45) u76 76)⟩,⟨⟨Z683,(R Z5392 u45 45),Z683,Z683⟩,⟨(R Z1657 u128 128),Z6318,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2678,(R Z4563 u106 106)⟩,⟨⟨(R u84 Z903 84),(R (R Z5671 u63 63) u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u44 Z1838 44),(R Z6666 u116 116),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u126 Z3205 126),(R Z4831 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4866 u76 76) u106 106) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1002 84),(R Z5701 u63 63),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1924,(R Z6845 u28 28),Z1924,Z1924⟩,Z3333⟩,⟨⟨Z286,(R (R Z5020 u63 63) u106 106),Z286,Z286⟩,⟨(R u84 Z1213 84),(R (R Z5805 u107 107) u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R (R Z2161 u41 41) u46 46) u58 58),Z3661⟩,⟨⟨Z483,(R Z5296 u124 124),Z483,Z483⟩,⟨(R (R u93 Z1498 93) u125 125),Z6050,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R u121 Z2535 121),Z4203⟩,⟨⟨(R u71 Z742 71),(R Z5466 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,Z6414,Z1726,Z1726⟩,(R u117 Z2855 117),Z4651⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4886 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1056 117),(R Z5736 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1976 u118 118),(R (R Z6999 u28 28) u116 116),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3390⟩,⟨⟨(R u71 Z321 71),(R Z5054 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1270 121),(R (R Z5836 u45 45) u63 63),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u44 Z2255 44),Z3795⟩,⟨⟨Z547,(R Z5350 u124 124),Z547,Z547⟩,⟨(R u93 Z1580 93),(R u61 Z6127 61),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2611 u118 118),(R Z4276 u106 106)⟩,⟨⟨Z798,(R Z5611 u106 106),Z798,Z798⟩,⟨(R Z1764 u106 106),(R u61 Z6515 61),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R (R Z2899 u54 54) u64 64),(R Z4735 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4927 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R (R (R Z5760 u63 63) u106 106) u107 107),Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R (R Z7135 u28 28) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3530⟩,⟨⟨(R u7 Z341 7),(R Z5237 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1336,(R Z5867 u63 63),Z1336,Z1336⟩,(R Z2345 u125 125),Z3863⟩,⟨⟨(R u93 Z637 93),(R Z5377 u106 106),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1614,Z6202,Z1614,Z1614⟩,(R Z2660 u116 116),(R Z4467 u63 63)⟩,⟨⟨Z859,(R (R Z5652 u63 63) u124 124),Z859,Z859⟩,⟨Z1825,(R u61 Z6603 61),Z1825,Z1825⟩,(R u121 Z2957 121),(R Z4788 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4950 u124 124),Z194,Z194⟩,⟨(R u71 Z1163 71),(R Z5780 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2067,(R Z7749 u28 28),Z2067,Z2067⟩,Z3574⟩,⟨⟨(R u65 Z415 65),(R Z5274 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,Z5978,Z1390,Z1390⟩,Z2443,(R Z4024 u76 76)⟩,⟨⟨Z699,Z5398,Z699,Z699⟩,⟨(R u1 Z1666 1),(R Z6342 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2690 u20 20),(R Z4579 u106 106)⟩,⟨⟨Z909,(R Z5675 u107 107),Z909,Z909⟩,⟨Z1857,Z6686,Z1857,Z1857⟩,Z3254,(R (R Z4837 u63 63) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4870 u76 76) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1010 84),(R Z5710 u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1937,(R Z6876 u116 116),Z1937,Z1937⟩,Z3353⟩,⟨⟨Z291,(R Z5030 u45 45),Z291,Z291⟩,⟨(R u84 Z1220 84),(R (R Z5814 u107 107) u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2207,Z3696⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z5305 u124 124),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6066,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u121 (R u117 Z2544 117) 121),(R Z4221 u45 45)⟩,⟨⟨(R u71 Z751 71),(R Z5492 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1735,Z6438,Z1735,Z1735⟩,(R u117 Z2863 117),(R Z4671 u63 63)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4891 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R Z5741 u124 124),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z7042,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3454⟩,⟨⟨(R u71 Z326 71),Z5197,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),Z5844,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u44 Z2259 44),Z3825⟩,⟨⟨(R u44 Z553 44),(R Z5363 u106 106),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1586,Z6138,Z1586,Z1586⟩,Z2620,Z4303⟩,⟨⟨(R Z805 u76 76),(R (R Z5616 u63 63) u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1794,(R u61 (R Z6539 u28 28) 61),Z1794,Z1794⟩,Z2914,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4934,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u118 118),(R (R Z5765 u45 45) u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2030,(R (R Z7255 u28 28) u116 116),Z2030,Z2030⟩,Z3546⟩,⟨⟨(R u71 Z361 71),(R Z5248 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,(R u61 Z5883 61),Z1341,Z1341⟩,(R u126 Z2384 126),Z3875⟩,⟨⟨Z652,(R (R Z5382 u45 45) u107 107),Z652,Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6230,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2664 u116 116),(R Z4483 u45 45)⟩,⟨⟨Z882,(R Z5662 u63 63),Z882,Z882⟩,⟨Z1830,Z6626,Z1830,Z1830⟩,(R (R u121 Z2964 121) u125 125),(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4989 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5787 u63 63) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2071,(R (R Z7761 u28 28) u116 116),Z2071,Z2071⟩,Z3615⟩,⟨⟨(R u65 Z424 65),(R Z5278 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1422 84),Z5998,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2453 u107 107),Z4055⟩,⟨⟨Z703,Z5403,Z703,Z703⟩,⟨(R u65 Z1694 65),Z6358,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2761 117),(R (R Z4591 u45 45) u107 107)⟩,⟨⟨(R Z940 u20 20),(R Z5680 u45 45),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6733,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R (R Z3258 u125 125) u128 128),(R (R Z4847 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4875 u63 63) u76 76) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5718 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1952,(R Z6930 u116 116),Z1952,Z1952⟩,Z3372⟩,⟨⟨Z295,(R Z5041 u63 63),Z295,Z295⟩,⟨Z1224,(R Z5823 u45 45),Z1224,Z1224⟩,(R u44 Z2246 44),Z3762⟩,⟨⟨Z514,Z5314,Z514,Z514⟩,⟨(R u126 Z1542 126),(R Z6094 u116 116),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 (R u117 Z2551 117) 121),Z4243⟩,⟨⟨Z774,(R Z5588 u106 106),Z774,Z774⟩,⟨Z1750,Z6474,Z1750,Z1750⟩,Z2868,(R Z4703 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4896 u76 76) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R Z5750 u124 124),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z7080 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3498⟩,⟨⟨(R u71 Z332 71),Z5203,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R Z5852 u63 63) u124 124),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,Z2323,Z3830⟩,⟨⟨(R u44 Z561 44),Z5368,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u93 Z1591 93),(R Z6162 u116 116),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2635 u49 49) u59 59),(R Z4335 u107 107)⟩,⟨⟨(R Z809 u76 76),(R Z5626 u45 45),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1815 u107 107),(R u61 (R Z6551 u28 28) 61),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R Z2929 u116 116) u128 128),(R Z4768 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4939,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1137 7),(R Z5769 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2055,(R Z7590 u28 28),Z2055,Z2055⟩,Z3551⟩,⟨⟨(R u71 Z365 71),(R Z5260 u45 45),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R u61 Z5919 61),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,(R Z2396 u106 106),(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5388 u107 107) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1649,Z6298,Z1649,Z1649⟩,Z2671,Z4531⟩,⟨⟨(R u84 Z894 84),(R Z5666 u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1834,(R Z6646 u116 116),Z1834,Z1834⟩,(R u121 Z3057 121),(R (R Z4798 u63 63) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5005,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1197,(R (R Z5793 u45 45) u107 107),Z1197,Z1197⟩,⟨Z2075,(R Z7825 u116 116),Z2075,Z2075⟩,Z3619⟩,⟨⟨Z436,(R (R Z5284 u63 63) u107 107),Z436,Z436⟩,⟨(R u93 Z1475 93),(R Z6022 u116 116),(R u93 Z1475 93),(R u93 Z1475 93)⟩,(R (R Z2478 u46 46) u64 64),(R Z4083 u106 106)⟩,⟨⟨(R u7 Z713 7),Z5409,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),Z6370,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4611 u107 107)⟩,⟨⟨(R u84 Z947 84),(R Z5691 u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u117 Z1900 117),Z6749,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R Z3263 u125 125),(R (R Z4857 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4862 u76 76) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z998 84),(R Z5697 u63 63),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u117 Z1911 117),(R Z6791 u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3323⟩,⟨⟨Z269,(R Z5016 u106 106),Z269,Z269⟩,⟨(R u84 Z1209 84),(R (R Z5801 u63 63) u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u121 Z2128 121),Z3645⟩,⟨⟨Z456,(R (R Z5290 u45 45) u124 124),Z456,Z456⟩,⟨(R (R u93 Z1495 93) u125 125),(R u61 Z6043 61),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,(R Z2504 u128 128),Z4111⟩,⟨⟨(R u71 Z736 71),(R (R Z5417 u63 63) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1718,(R Z6394 u116 116),Z1718,Z1718⟩,(R u117 Z2852 117),(R Z4639 u45 45)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4882 u45 45) u63 63) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1051 93),(R (R Z5730 u45 45) u124 124),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1971 u118 118),(R Z6994 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3385⟩,⟨⟨(R u7 Z317 7),Z5048,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1232,(R (R Z5830 u45 45) u124 124),Z1232,Z1232⟩,(R u44 Z2252 44),Z3783⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5341,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1558,Z6118,Z1558,Z1558⟩,(R (R (R Z2585 u49 49) u54 54) u58 58),Z4267⟩,⟨⟨Z787,(R (R Z5608 u106 106) u107 107),Z787,Z787⟩,⟨(R Z1760 u106 106),Z6506,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2885,(R (R Z4731 u63 63) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4921,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5756 u106 106) u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),(R Z7131 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3519⟩,⟨⟨(R u7 Z337 7),(R Z5214 u45 45),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1322,(R Z5861 u63 63),Z1322,Z1322⟩,Z2339,Z3860⟩,⟨⟨(R u93 Z631 93),(R (R Z5374 u45 45) u106 106),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1598,Z6182,Z1598,Z1598⟩,Z2657,(R Z4432 u106 106)⟩,⟨⟨(R u65 Z840 65),(R Z5637 u63 63),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u44 Z1820 44),Z6582,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u121 Z2953 121),(R Z4781 u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4946,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1149 7),(R Z5776 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2061,(R (R Z7739 u28 28) u116 116),Z2061,Z2061⟩,Z3569⟩,⟨⟨Z386,(R (R Z5269 u45 45) u106 106),Z386,Z386⟩,⟨Z1377,Z5962,Z1377,Z1377⟩,Z2435,(R Z4021 u76 76)⟩,⟨⟨Z687,(R Z5394 u45 45),Z687,Z687⟩,⟨(R Z1658 u128 128),Z6322,(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2680,(R Z4564 u106 106)⟩,⟨⟨(R u84 Z904 84),(R (R Z5672 u45 45) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1845,Z6670,Z1845,Z1845⟩,(R u126 Z3206 126),(R Z4832 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4867 u63 63) u76 76) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1004 84),(R Z5705 u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1925,(R (R Z6846 u28 28) u116 116),Z1925,Z1925⟩,Z3335⟩,⟨⟨Z287,(R Z5026 u107 107),Z287,Z287⟩,⟨(R u84 Z1215 84),(R (R Z5806 u63 63) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u44 Z2194 44),Z3663⟩,⟨⟨(R Z487 u76 76),(R Z5297 u63 63),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6054,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u121 (R u117 Z2538 117) 121),Z4207⟩,⟨⟨(R u71 Z745 71),(R (R Z5472 u63 63) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,Z6418,Z1729,Z1729⟩,Z2856,Z4663⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4887 u76 76) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 (R u93 Z1058 93) 117),(R Z5737 u63 63),(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨(R u7 Z1981 7),Z7016,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3422⟩,⟨⟨(R u71 Z322 71),(R Z5055 u63 63),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z5837 u45 45) u63 63) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u44 Z2256 44),Z3799⟩,⟨⟨Z548,(R Z5351 u63 63),Z548,Z548⟩,⟨(R u93 Z1581 93),(R Z6130 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2612 u116 116) u118 118),(R Z4281 u45 45)⟩,⟨⟨Z799,(R Z5612 u106 106),Z799,Z799⟩,⟨Z1773,Z6522,Z1773,Z1773⟩,(R (R Z2900 u54 54) u64 64),(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4929 u45 45),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R (R Z5761 u45 45) u106 106),Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R Z7192 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3531⟩,⟨⟨(R u7 Z342 7),(R Z5238 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1337,(R (R Z5868 u63 63) u124 124),Z1337,Z1337⟩,(R Z2346 u125 125),Z3864⟩,⟨⟨(R u93 Z641 93),(R Z5379 u106 106),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u61 Z6203 61),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2661 u116 116),(R Z4478 u107 107)⟩,⟨⟨Z864,Z5658,Z864,Z864⟩,⟨(R u44 Z1826 44),Z6610,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u121 Z2961 121),(R (R Z4789 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4951 u63 63),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5781 u106 106) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2068,(R (R Z7752 u28 28) u116 116),Z2068,Z2068⟩,Z3611⟩,⟨⟨(R u65 Z418 65),(R (R Z5275 u106 106) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,Z5986,Z1391,Z1391⟩,(R Z2449 u107 107),(R Z4027 u76 76)⟩,⟨⟨Z700,Z5400,Z700,Z700⟩,⟨(R u1 Z1672 1),(R (R u61 Z6343 61) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2691 u20 20),(R (R Z4582 u106 106) u124 124)⟩,⟨⟨Z915,(R Z5677 u107 107),Z915,Z915⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6702 u116 116),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,Z3255,(R (R Z4839 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4871 u76 76) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1013 84),(R Z5714 u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6920,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3355⟩,⟨⟨Z292,(R (R Z5034 u45 45) u124 124),Z292,Z292⟩,⟨(R u84 Z1221 84),(R (R (R Z5816 u63 63) u107 107) u124 124),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u44 Z2243 44),Z3710⟩,⟨⟨(R Z491 u106 106),(R Z5306 u63 63),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6074,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u121 Z2547 121),(R Z4223 u45 45)⟩,⟨⟨Z758,Z5496,Z758,Z758⟩,⟨Z1739,(R Z6442 u116 116),Z1739,Z1739⟩,(R u117 Z2864 117),Z4683⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4892 u76 76) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,Z5744,Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R Z7043 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3469⟩,⟨⟨(R u71 Z329 71),(R Z5198 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5846 u63 63),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u44 Z2260 44),Z3827⟩,⟨⟨(R u44 Z555 44),(R Z5364 u107 107),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1588,Z6142,Z1588,Z1588⟩,Z2623,(R Z4308 u124 124)⟩,⟨⟨(R Z806 u76 76),(R (R Z5617 u45 45) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1797,(R Z6542 u28 28),Z1797,Z1797⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4935 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z5766 u45 45) u106 106) u124 124),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2044,(R Z7285 u116 116),Z2044,Z2044⟩,Z3547⟩,⟨⟨(R u71 Z362 71),(R Z5249 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,(R u61 Z5899 61),Z1358,Z1358⟩,(R u126 Z2388 126),Z3881⟩,⟨⟨Z663,(R Z5383 u107 107),Z663,Z663⟩,⟨Z1638,Z6246,Z1638,Z1638⟩,Z2667,(R Z4484 u45 45)⟩,⟨⟨Z884,(R (R Z5663 u106 106) u107 107),Z884,Z884⟩,⟨Z1831,Z6630,Z1831,Z1831⟩,(R u126 (R u121 Z2996 121) 126),(R Z4794 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4990 u63 63),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5788 u63 63) u106 106) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2072,(R Z7762 u28 28),Z2072,Z2072⟩,Z3616⟩,⟨⟨(R u65 Z428 65),(R Z5280 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1425 84),Z6002,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2454,Z4060⟩,⟨⟨Z704,Z5405,Z704,Z704⟩,⟨(R u65 Z1695 65),(R u61 Z6359 61),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u117 Z2764 117),(R Z4594 u107 107)⟩,⟨⟨(R Z942 u20 20),(R Z5682 u45 45),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6737,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R (R Z3259 u125 125) u128 128),(R (R Z4848 u63 63) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4876 u45 45) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5720 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1954,Z6931,Z1954,Z1954⟩,Z3373⟩,⟨⟨Z296,Z5042,Z296,Z296⟩,⟨(R u84 Z1225 84),(R Z5825 u45 45),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u44 Z2248 44),Z3763⟩,⟨⟨Z515,(R Z5319 u45 45),Z515,Z515⟩,⟨(R u126 Z1544 126),(R (R u61 Z6095 61) u116 116),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2560,(R Z4248 u124 124)⟩,⟨⟨Z777,(R Z5590 u45 45),Z777,Z777⟩,⟨Z1751,(R Z6486 u116 116),Z1751,Z1751⟩,Z2869,(R Z4704 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4897 u63 63) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1097 u30 30),(R (R Z5752 u63 63) u124 124),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1997 7),(R Z7085 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3501⟩,⟨⟨(R u71 Z333 71),Z5205,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z5854,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,Z2330,Z3832⟩,⟨⟨(R u44 Z564 44),Z5370,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u93 Z1592 93),(R (R u61 Z6163 61) u116 116),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2651,Z4343⟩,⟨⟨(R Z810 u76 76),(R Z5627 u45 45),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1816 u107 107),(R u61 (R Z6559 u28 28) 61),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z4774 u76 76) u106 106)⟩⟩,⟨⟨⟨Z163,Z4941,Z163,Z163⟩,⟨(R u7 Z1139 7),(R Z5771 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2056,(R (R Z7595 u28 28) u116 116),Z2056,Z2056⟩,Z3563⟩,⟨⟨(R u71 Z367 71),Z5261,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1372,(R u61 Z5935 61),Z1372,Z1372⟩,Z2401,(R (R Z4012 u76 76) u106 106)⟩,⟨⟨Z679,(R (R Z5389 u63 63) u107 107),Z679,Z679⟩,⟨(R Z1654 u128 128),Z6306,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2672,(R (R Z4554 u106 106) u107 107)⟩,⟨⟨Z897,(R Z5667 u106 106),Z897,Z897⟩,⟨(R u44 Z1835 44),(R (R u61 Z6647 61) u116 116),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u121 Z3059 121),(R Z4806 u76 76)⟩⟩,⟨⟨⟨Z247,Z5009,Z247,Z247⟩,⟨(R Z1203 u20 20),(R (R (R Z5794 u45 45) u107 107) u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2076,Z3620⟩,⟨⟨Z440,(R Z5285 u45 45),Z440,Z440⟩,⟨(R u93 Z1479 93),Z6026,(R u93 Z1479 93),(R u93 Z1479 93)⟩,Z2484,(R Z4084 u106 106)⟩,⟨⟨(R u7 Z714 7),(R Z5410 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z6374,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R u84 Z950 84),(R Z5692 u63 63),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1902,Z6753,Z1902,Z1902⟩,Z3317,(R (R Z4858 u63 63) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4863 u76 76) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z999 84),Z5699,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u117 Z1914 117),(R Z6841 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3325⟩,⟨⟨Z270,(R Z5018 u106 106),Z270,Z270⟩,⟨Z1210,(R Z5802 u107 107),Z1210,Z1210⟩,(R (R Z2131 u106 106) u107 107),Z3649⟩,⟨⟨Z459,(R (R Z5291 u45 45) u63 63),Z459,Z459⟩,⟨(R (R u93 Z1496 93) u125 125),Z6046,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R (R Z2505 u108 108) u128 128),(R Z4119 u63 63)⟩,⟨⟨(R u71 Z739 71),(R Z5446 u45 45),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1723,Z6398,Z1723,Z1723⟩,(R u117 Z2853 117),(R (R Z4643 u45 45) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4883 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1053 117),Z5733,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1974 u118 118),(R Z6995 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3386⟩,⟨⟨(R u71 Z318 71),(R Z5049 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1265 121),(R (R Z5831 u45 45) u63 63),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u44 Z2253 44),Z3789⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5342 u106 106),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1559,Z6122,Z1559,Z1559⟩,(R (R Z2607 u116 116) u118 118),Z4271⟩,⟨⟨Z788,(R (R Z5609 u45 45) u106 106),Z788,Z788⟩,⟨(R Z1762 u106 106),Z6510,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2888,(R (R Z4732 u63 63) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4922,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R (R Z5758 u106 106) u107 107),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R Z7132 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3524⟩,⟨⟨(R u7 Z339 7),(R Z5220 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1326,(R (R Z5862 u63 63) u124 124),Z1326,Z1326⟩,(R Z2342 u125 125),Z3861⟩,⟨⟨Z632,(R Z5375 u106 106),Z632,Z632⟩,⟨Z1604,Z6190,Z1604,Z1604⟩,Z2658,(R Z4439 u45 45)⟩,⟨⟨(R u65 Z843 65),(R Z5641 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u44 Z1823 44),(R Z6594 u116 116),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u121 Z2955 121),(R (R Z4782 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4947,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1158 71),(R (R Z5777 u106 106) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2062,(R Z7742 u28 28),Z2062,Z2062⟩,Z3570⟩,⟨⟨Z387,(R Z5270 u106 106),Z387,Z387⟩,⟨Z1388,Z5970,Z1388,Z1388⟩,Z2437,(R Z4022 u76 76)⟩,⟨⟨Z689,(R (R Z5395 u45 45) u124 124),Z689,Z689⟩,⟨Z1659,Z6326,Z1659,Z1659⟩,Z2683,(R Z4567 u106 106)⟩,⟨⟨(R u84 Z905 84),(R Z5673 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1848,(R Z6682 u116 116),Z1848,Z1848⟩,(R u126 Z3209 126),(R Z4835 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4868 u45 45) u76 76) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1007 84),(R (R Z5707 u63 63) u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1928,Z6864,Z1928,Z1928⟩,Z3351⟩,⟨⟨Z289,(R (R Z5027 u107 107) u124 124),Z289,Z289⟩,⟨Z1217,(R (R Z5809 u107 107) u124 124),Z1217,Z1217⟩,(R u44 Z2196 44),Z3672⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z5301 u124 124),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6058,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u121 Z2541 121),Z4211⟩,⟨⟨(R u71 Z746 71),(R Z5482 u45 45),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1731,Z6422,Z1731,Z1731⟩,Z2859,(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4888 u63 63) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 (R u93 Z1064 93) 117),Z5738,(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨(R u7 Z1984 7),(R Z7025 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3446⟩,⟨⟨(R u71 Z324 71),(R (R Z5056 u63 63) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5840,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u44 Z2257 44),Z3800⟩,⟨⟨(R u44 Z550 44),(R Z5355 u45 45),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u93 Z1582 93),(R u61 (R Z6131 u28 28) 61),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2613,(R Z4283 u45 45)⟩,⟨⟨Z800,(R Z5614 u106 106),Z800,Z800⟩,⟨Z1787,(R Z6526 u116 116),Z1787,Z1787⟩,(R (R Z2902 u54 54) u64 64),(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4931,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u118 118),(R (R Z5762 u45 45) u106 106),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2022 71),(R Z7200 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3534⟩,⟨⟨(R u7 Z343 7),(R Z5239 u45 45),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1339,(R (R Z5872 u63 63) u124 124),Z1339,Z1339⟩,(R u126 Z2377 126),Z3866⟩,⟨⟨(R u93 Z644 93),(R (R Z5380 u106 106) u124 124),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6206,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2662 u116 116),(R Z4480 u107 107)⟩,⟨⟨Z869,Z5660,Z869,Z869⟩,⟨(R u44 Z1827 44),(R Z6622 u116 116),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u121 Z2962 121),(R (R Z4790 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4958 u45 45),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5782 u63 63) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2069,(R Z7753 u28 28),Z2069,Z2069⟩,Z3613⟩,⟨⟨(R u65 Z421 65),(R (R Z5276 u63 63) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R Z5990 u28 28),Z1392,Z1392⟩,Z2451,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨Z701,(R Z5401 u124 124),Z701,Z701⟩,⟨(R u65 Z1689 65),Z6350,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2757 117),(R (R Z4583 u106 106) u124 124)⟩,⟨⟨Z917,(R (R Z5678 u107 107) u124 124),Z917,Z917⟩,⟨(R Z1867 u116 116),(R Z6710 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3256,(R (R Z4840 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4873 u76 76) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5715 u106 106) u124 124),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6921,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3357⟩,⟨⟨Z293,Z5039,Z293,Z293⟩,⟨Z1222,(R Z5817 u45 45),Z1222,Z1222⟩,(R u44 Z2244 44),Z3713⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z5310 u124 124),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R u126 Z1539 126),Z6078,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u121 Z2548 121),Z4227⟩,⟨⟨Z770,(R Z5497 u124 124),Z770,Z770⟩,⟨Z1741,Z6446,Z1741,Z1741⟩,(R u117 Z2865 117),(R Z4688 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4893 u63 63) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R Z5745 u124 124),Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R Z7051 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3471⟩,⟨⟨(R u71 Z330 71),(R Z5200 u45 45),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5850 u124 124),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u44 Z2261 44),Z3828⟩,⟨⟨Z557,(R Z5365 u45 45),Z557,Z557⟩,⟨Z1589,Z6146,Z1589,Z1589⟩,Z2632,(R Z4311 u63 63)⟩,⟨⟨(R Z807 u76 76),(R Z5619 u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1813 u107 107),(R u61 (R Z6547 u28 28) 61),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z4749 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4936 u63 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5767 u45 45) u63 63) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2046,Z7286,Z2046,Z2046⟩,Z3548⟩,⟨⟨(R u71 Z363 71),(R Z5250 u45 45),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R u61 Z5911 61),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,(R u126 Z2390 126),(R Z3976 u76 76)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5385 u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1640,Z6270,Z1640,Z1640⟩,Z2668,(R Z4515 u106 106)⟩,⟨⟨(R u84 Z891 84),(R (R Z5664 u45 45) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u44 Z1832 44),Z6634,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4796 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5000 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5790 u45 45) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2073,(R (R Z7766 u28 28) u116 116),Z2073,Z2073⟩,Z3617⟩,⟨⟨(R u65 Z430 65),(R Z5282 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1431 84),Z6006,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u44 Z2461 44),Z4064⟩,⟨⟨Z705,(R Z5406 u124 124),Z705,Z705⟩,⟨(R u65 Z1698 65),(R u61 (R Z6363 u28 28) 61),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4599 u107 107)⟩,⟨⟨(R u84 Z944 84),(R Z5684 u45 45),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1893 u45 45),(R Z6738 u28 28),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R (R Z3260 u125 125) u128 128),(R (R Z4849 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4877 u45 45) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z5722 u107 107),Z1023,Z1023⟩,⟨Z1957,Z6965,Z1957,Z1957⟩,Z3375⟩,⟨⟨Z297,Z5044,Z297,Z297⟩,⟨(R u84 Z1226 84),(R (R Z5826 u45 45) u124 124),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u44 Z2249 44),Z3776⟩,⟨⟨Z518,Z5320,Z518,Z518⟩,⟨(R u126 Z1545 126),Z6102,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2576,(R Z4251 u63 63)⟩,⟨⟨Z780,(R Z5598 u106 106),Z780,Z780⟩,⟨Z1754,Z6490,Z1754,Z1754⟩,Z2876,(R Z4721 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4901 u76 76) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5753 u45 45) u106 106) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z7108 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3505⟩,⟨⟨Z334,(R Z5206 u124 124),Z334,Z334⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5855 u124 124),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,Z2332,Z3854⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z5371 u124 124),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u93 Z1594 93),Z6166,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2652,Z4347⟩,⟨⟨(R u1 Z814 1),(R Z5629 u45 45),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),(R (R Z6562 u28 28) u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z2949 121),(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4942 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1141 7),(R (R Z5772 u106 106) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2057,(R Z7596 u28 28),Z2057,Z2057⟩,Z3564⟩,⟨⟨(R u71 Z368 71),(R Z5266 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1373,(R (R u61 Z5947 61) u116 116),Z1373,Z1373⟩,Z2429,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z680,(R Z5390 u45 45),Z680,Z680⟩,⟨(R Z1655 u128 128),(R Z6310 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2674,(R (R Z4556 u106 106) u107 107)⟩,⟨⟨(R u84 Z901 84),(R Z5669 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u44 Z1836 44),Z6650,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R (R Z3069 u107 107) u124 124),(R (R Z4828 u76 76) u106 106)⟩⟩,⟨⟨⟨Z262,(R Z5010 u124 124),Z262,Z262⟩,⟨(R Z1205 u20 20),(R (R (R Z5795 u45 45) u63 63) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2078,Z3632⟩,⟨⟨Z446,(R Z5286 u45 45),Z446,Z446⟩,⟨(R u93 Z1485 93),(R u61 Z6031 61),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2489,(R Z4091 u45 45)⟩,⟨⟨(R u7 Z722 7),(R Z5411 u63 63),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z6378,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2825,(R (R Z4615 u107 107) u124 124)⟩,⟨⟨(R u84 Z952 84),Z5693,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u117 Z1903 117),(R Z6754 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3318,(R (R (R Z4859 u76 76) u106 106) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19718 ok19718)
