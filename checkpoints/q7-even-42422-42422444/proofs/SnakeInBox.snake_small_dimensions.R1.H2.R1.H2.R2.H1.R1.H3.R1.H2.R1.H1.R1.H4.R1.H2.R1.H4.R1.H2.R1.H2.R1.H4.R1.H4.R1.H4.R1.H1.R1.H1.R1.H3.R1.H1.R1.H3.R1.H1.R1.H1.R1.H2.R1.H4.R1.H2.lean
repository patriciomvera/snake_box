import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s30485 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6346382606463792283672) (lf 57349) (lf 57349)) (node (lf 88521156264080) (lf 125351037239350) (lf 88521156264080) (lf 88521156264080)) (node (lf 12027736546106338197510) (lf 7453277314084833198088) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1153054011597390000) (lf 891817192172601406) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 80999653353768227677749252) (lf 1116976278525394968) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053937981860438178) (lf 116554675732564) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5436465223) (lf 7231916387398939181068) (lf 5436465223) (lf 5436465223)) (lf 3195149)) (node (node (lf 1220629) (lf 9150666010240467468316) (lf 1220629) (lf 1220629)) (node (lf 16174686353) (lf 1103469879031496716) (lf 16174686353) (lf 16174686353)) (node (lf 16711884953) (lf 6493947550754970746902) (lf 16711884953) (lf 16711884953)) (lf 3178857)) (node (node (lf 101715631349897) (lf 9150503893848021368884) (lf 101715631349897) (lf 101715631349897)) (node (lf 11732412989545260630046) (lf 1103500669920936016) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1621357445551800420) (lf 909828290133966874) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 105557411676171))) (node (node (node (lf 1204359) (lf 810731499434704920) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 9150449853951027707962) (lf 15235113123) (lf 15235113123)) (node (lf 14564237449) (lf 7969903241739952013320) (lf 14564237449) (lf 14564237449)) (node (lf 2007269) (lf 909834883848290372) (lf 2007269) (lf 2007269))) (node (node (lf 918828892453707908) (lf 7822194192156302082076) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062946280693907596) (lf 8855491114249139077204) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16174948557) (lf 6272568606372032331796) (lf 16174948557) (lf 16174948557)) (lf 3277079)) (node (node (lf 86321931657349) (lf 9150422824656682041388) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557179412) (lf 1103500666028621846) (lf 3557179412) (lf 3557179412)) (node (lf 6510280736) (lf 6494019608349008805910) (lf 6510280736) (lf 6510280736)) (lf 83571943850008)) (node (node (lf 85232590957989897410068490) (lf 1053941275965521972) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197744817) (lf 5534689829625983565832) (lf 141300197744817) (lf 141300197744817)) (node (lf 1071986469458690250) (lf 7969786161343779700768) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 918836583665713163))) (node (node (node (lf 1122437) (lf 83569326604312) (lf 1122437) (lf 1122437)) (node (lf 15503515811) (lf 9150503900445091135552) (lf 15503515811) (lf 15503515811)) (node (lf 13691871426) (lf 7305577262904345001996) (lf 13691871426) (lf 13691871426)) (lf 1153058410180837560)) (node (node (lf 2214731785) (lf 1053928081825644572) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 1080989262411497568) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 8781343814799604269076) (lf 48933972254741) (lf 48933972254741)) (lf 3309863)) (node (node (lf 1237015) (lf 8486529189186280128556) (lf 1237015) (lf 1237015)) (node (lf 531454995955236886) (lf 1103500667102363686) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 15772442819) (lf 909828289865531414) (lf 15772442819) (lf 15772442819)) (lf 954848891969896476)) (node (node (lf 121506840682651) (lf 1035930175722176566) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161584323) (lf 6493929528659879837704) (lf 14161584323) (lf 14161584323)) (node (lf 1957999) (lf 7453250308979743342630) (lf 1957999) (lf 1957999)) (lf 1053954470104891403))) (node (node (node (lf 9739988966106397196292) (lf 9150449835259330035736) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58826892337187) (lf 9150639008433912496192) (lf 58826892337187) (lf 58826892337187)) (node (lf 121509793849541) (lf 6493947545257412608012) (lf 121509793849541) (lf 121509793849541)) (lf 17249018097)) (node (node (lf 7674638256168252833928) (lf 8486457122796149047324) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124835161333678096) (lf 1103464381204840456) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1777815) (lf 8781442893991406600212) (lf 1777815) (lf 1777815)) (lf 3277119)) (node (node (lf 48929945346057) (lf 837768493180338228) (lf 48929945346057) (lf 48929945346057)) (node (lf 34088820293658) (lf 134703463465030) (lf 34088820293658) (lf 34088820293658)) (node (lf 61029808365607) (lf 7231871359099246788634) (lf 61029808365607) (lf 61029808365607)) (lf 98959670804491)) (node (node (lf 4228112411) (lf 1053954470104891446) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 8781343808202534502408) (lf 117111747289283) (lf 117111747289283)) (node (lf 1080995317913796782) (lf 7453376411968333201450) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 125353386082400)))) (node (node (node (node (lf 548869) (lf 702645111196188696) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 136347495694390) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 855785093397463048) (lf 1630403) (lf 1630403)) (node (lf 811091) (lf 936856486981271620) (lf 811091) (lf 811091))) (node (node (lf 81000834017453136196747268) (lf 1080947480969609240) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 1026937269984690260) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 882806691430170636) (lf 7449731143) (lf 7449731143)) (lf 3162383)) (node (node (lf 46730922074117) (lf 8412526040109193527340) (lf 46730922074117) (lf 46730922074117)) (node (lf 3691421747) (lf 134699570495500) (lf 3691421747) (lf 3691421747)) (node (lf 50033349713947) (lf 6493974572352735019030) (lf 50033349713947) (lf 50033349713947)) (lf 3162479)) (node (node (lf 7969822186296669536392) (lf 8486457135990288580660) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819325103) (lf 134706147213416) (lf 12819325103) (lf 12819325103)) (node (lf 1925227) (lf 7674755346455666966554) (lf 1925227) (lf 1925227)) (lf 9060433974))) (node (node (node (lf 1597587) (lf 810731501850624024) (lf 1597587) (lf 1597587)) (node (lf 1482925) (lf 8486457139288823463994) (lf 1482925) (lf 1482925)) (node (lf 114362498449544) (lf 936823496263729160) (lf 114362498449544) (lf 114362498449544)) (node (lf 8121147447) (lf 8781623067663315697738) (lf 8121147447) (lf 8121147447))) (node (node (lf 385055) (lf 7822230220953321111580) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 128649974775898) (lf 4228259887) (lf 4228259887)) (node (lf 131955422757008) (lf 7453160227091591118868) (lf 131955422757008) (lf 131955422757008)) (lf 3244315)) (node (node (lf 117108257235077) (lf 954857685445673004) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973740181) (lf 134702523695130) (lf 101716973740181) (lf 101716973740181)) (node (lf 6913040483) (lf 7674611229068567592982) (lf 6913040483) (lf 6913040483)) (lf 954846689523597323)) (node (node (lf 12483526811) (lf 8634103146174271488052) (lf 12483526811) (lf 12483526811)) (node (lf 141300197630113) (lf 6493920521460625080328) (lf 141300197630113) (lf 141300197630113)) (node (lf 1071985919098699946) (lf 909828290536620064) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 918839882200645643))) (node (node (node (lf 1220741) (lf 1080947480969265176) (lf 1220741) (lf 1220741)) (node (lf 1515687) (lf 9150539929242110165056) (lf 1515687) (lf 1515687)) (node (lf 15705137346) (lf 666609717644263436) (lf 15705137346) (lf 15705137346)) (lf 2007277)) (node (node (lf 5436088337) (lf 8855274910680699322396) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 1080992560946430048) (lf 16040452263) (lf 16040452263)) (node (lf 48384216432660) (lf 7969714097152671875092) (lf 48384216432660) (lf 48384216432660)) (lf 3244331)) (node (node (lf 84022336846697872777953286) (lf 9150638997438796218412) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416622745) (lf 134702523826218) (lf 12416622745) (lf 12416622745)) (node (lf 57181383442500) (lf 7453340372176197894166) (lf 57181383442500) (lf 57181383442500)) (lf 810742499986800684)) (node (node (lf 121506840682645) (lf 954868679756480566) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235342531) (lf 7674521149379438624776) (lf 15235342531) (lf 15235342531)) (node (lf 110620845065368920025317422) (lf 891813892429758502) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 116554273030155))) (node (node (node (lf 1188963496839159814) (lf 8855355973274968883224) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 90068884532267570048622602) (lf 8855392030659290234956) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323589) (lf 7674539165976971395084) (lf 130306155323589) (lf 130306155323589)) (lf 3187075)) (node (node (lf 1812127763) (lf 85768350154780) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 1103478674856214536) (lf 132503030849709) (lf 132503030849709)) (node (lf 118761350283414) (lf 7453340371076686266388) (lf 118761350283414) (lf 118761350283414)) (lf 3211591)) (node (node (lf 48930482233353) (lf 7527136372163099492404) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015911211163) (lf 16443179112) (lf 105015911211163) (lf 105015911211163)) (node (lf 127008828350631) (lf 8781397861293667696666) (lf 127008828350631) (lf 127008828350631)) (lf 954862082686615563)) (node (node (lf 35736342732825) (lf 116554675683382) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369609413) (lf 7969714090555602108424) (lf 15369609413) (lf 15369609413)) (node (lf 62129454063665) (lf 8781559999676346351658) (lf 62129454063665) (lf 62129454063665)) (lf 131950455947360)))) (node (node (node (node (lf 548875) (lf 9150287705672744402968) (lf 548875) (lf 548875)) (node (lf 1368227) (lf 1117018059967332406) (lf 1368227) (lf 1368227)) (node (lf 14027382981) (lf 936849886690279432) (lf 14027382981) (lf 14027382981)) (node (lf 2007267) (lf 972888582535184458) (lf 2007267) (lf 2007267))) (node (node (lf 95118293049477) (lf 8855464059666025971736) (lf 95118293049477) (lf 95118293049477)) (node (lf 3020242956) (lf 1117009263874277460) (lf 3020242956) (lf 3020242956)) (node (lf 62127843434573) (lf 7453340366678639755276) (lf 62127843434573) (lf 62127843434573)) (lf 3293455)) (node (node (lf 83417800140907063963435012) (lf 954857684640120876) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 134702523645972) (lf 12550840499) (lf 12550840499)) (node (lf 50033282596890) (lf 720658410730946582) (lf 50033282596890) (lf 50033282596890)) (lf 3309935)) (node (node (lf 32437673631771) (lf 98962489688116) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362584112) (lf 6124949611188743929864) (lf 4362584112) (lf 4362584112)) (node (lf 60480320978986) (lf 8781587012478017601562) (lf 60480320978986) (lf 60480320978986)) (lf 125351036895239))) (node (node (node (lf 872488965) (lf 8633886957998994522136) (lf 872488965) (lf 872488965)) (node (lf 1876149) (lf 1035930175722487866) (lf 1876149) (lf 1876149)) (node (lf 1663051) (lf 5682263784414951669772) (lf 1663051) (lf 1663051)) (lf 66528373178456)) (node (node (lf 1433745) (lf 8633886960198017777692) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 1080989262411497562) (lf 7449468971) (lf 7449468971)) (node (lf 6107586579) (lf 8781325800401094754324) (lf 6107586579) (lf 6107586579)) (lf 3211553)) (node (node (lf 117110136348821) (lf 8855392013067104190508) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307680295) (lf 1103478676466827296) (lf 34638307680295) (lf 34638307680295)) (node (lf 7181459491) (lf 7453277321781414592534) (lf 7181459491) (lf 7181459491)) (lf 1026904284635267083)) (node (node (lf 18143888236557) (lf 8855473082258443518004) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620231053472) (lf 7674512142180183867400) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15906726061) (lf 7453376406470775062560) (lf 15906726061) (lf 15906726061)) (lf 105559156588555))) (node (node (node (lf 188423) (lf 8412553050711841521688) (lf 188423) (lf 188423)) (node (lf 12416508041) (lf 1035933474257371200) (lf 12416508041) (lf 12416508041)) (node (lf 42336231399437) (lf 6493929530858903093260) (lf 42336231399437) (lf 42336231399437)) (lf 2105583)) (node (node (lf 11879456909) (lf 8855301932278463594524) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 9150621013826612281444) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330671253) (lf 7969741118750436147220) (lf 121510330671253) (lf 121510330671253)) (lf 3211569)) (node (node (lf 10268893331) (lf 954862082686631988) (lf 10268893331) (lf 10268893331)) (node (lf 136902151184537) (lf 1103486374122078256) (lf 136902151184537) (lf 136902151184537)) (node (lf 15906676963) (lf 7674755344256643710998) (lf 15906676963) (lf 15906676963)) (lf 954857688062918700)) (node (node (lf 990879889489084564) (lf 1053947873035026486) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613893) (lf 6125012661583527231496) (lf 1613893) (lf 1613893)) (node (lf 132507192090855) (lf 7674755353052736733222) (lf 132507192090855) (lf 132507192090855)) (lf 1080980467862077524))) (node (node (node (lf 106507) (lf 8412670144302153367576) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 1117004865827766348) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 7969714092754625363980) (lf 130305886822541) (lf 130305886822541)) (lf 3318163)) (node (node (lf 12013707411) (lf 1080949679992864796) (lf 12013707411) (lf 12013707411)) (node (lf 12953460909) (lf 1103490769484300296) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865689) (lf 7453376399873705295892) (lf 66526426865689) (lf 66526426865689)) (lf 3162443)) (node (node (lf 88520954929289) (lf 8486367063997741006900) (lf 88520954929289) (lf 88520954929289)) (node (lf 104466155389082) (lf 1103500668712976446) (lf 104466155389082) (lf 104466155389082)) (node (lf 1071983720075411622) (lf 7674611231267590848538) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1026919680147488820)) (node (node (lf 87045020344130017658339344) (lf 1080980466318344246) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15369543813) (lf 828753600028393480) (lf 15369543813) (lf 15369543813)) (node (lf 132507192107185) (lf 7453340386469849055280) (lf 132507192107185) (lf 132507192107185)) (lf 1080989263955099748)))) (node (node (node (node (lf 1106053) (lf 774702705234247704) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 1080992560946430006) (lf 11476983971) (lf 11476983971)) (node (lf 14027382921) (lf 7453367386077380771848) (lf 14027382921) (lf 14027382921)) (node (lf 1859763) (lf 114361558171728) (lf 1859763) (lf 1859763))) (node (node (lf 774704907479523460) (lf 8855491081263790243864) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15906218155) (lf 9150611997831264501844) (lf 15906218155) (lf 15906218155)) (node (lf 12396644407632502292496) (lf 8781559983183671934988) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3277077)) (node (node (lf 117108257235091) (lf 1053936877918666796) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824083) (lf 1103512760522489876) (lf 12550824083) (lf 12550824083)) (node (lf 14832738461) (lf 7231871356900223533078) (lf 14832738461) (lf 14832738461)) (lf 3219847)) (node (node (lf 85231410240267290920763402) (lf 1080962874132348980) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389105) (lf 7453115184498247565320) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407411962059) (lf 7969741125347505913888) (lf 131407411962059) (lf 131407411962059)) (lf 131950455947318))) (node (node (node (lf 4630618117) (lf 864774695634255896) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 9150611983537613340730) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979607107) (lf 6493920523659648335884) (lf 58829979607107) (lf 58829979607107)) (lf 141303956054201)) (node (node (lf 1140957193) (lf 954848888547098652) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 1117021358502264922) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 828747003763834900) (lf 1728707) (lf 1728707)) (lf 3162407)) (node (node (lf 7822230220957885309074) (lf 1026915279752134700) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424633159703) (lf 1103478676869480486) (lf 65424633159703) (lf 65424633159703)) (node (lf 15369789603) (lf 8781442895090918227990) (lf 15369789603) (lf 15369789603)) (lf 1116976279532273688)) (node (node (lf 15944663597068) (lf 9150666023434607001652) (lf 15944663597068) (lf 15944663597068)) (node (lf 5033746499) (lf 5682272789415183171592) (lf 5033746499) (lf 5033746499)) (node (lf 15906676941) (lf 909815092638990368) (lf 15906676941) (lf 15906676941)) (lf 1035933476472012864))) (node (node (node (lf 1237127) (lf 864774697781821464) (lf 1237127) (lf 1237127)) (node (lf 12416589961) (lf 8855464081656258527296) (lf 12416589961) (lf 12416589961)) (node (lf 43985633050636) (lf 7969669056758351577100) (lf 43985633050636) (lf 43985633050636)) (lf 17181819070)) (node (node (lf 14026940553) (lf 9150503880653881835548) (lf 14026940553) (lf 14026940553)) (node (lf 62125695672337) (lf 9150639029324633423974) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002017000365523092) (lf 8781415872393642328084) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326257)) (node (node (lf 13745439023113) (lf 1035926877187260468) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576115739) (lf 1103500667773452336) (lf 34638576115739) (lf 34638576115739)) (node (lf 61029942616135) (lf 972859989864153110) (lf 61029942616135) (lf 61029942616135)) (lf 1053936877918584843)) (node (node (lf 2214846491) (lf 112156226453558) (lf 2214846491) (lf 2214846491)) (node (lf 11953940565910645915652) (lf 7231817306008113594376) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194287) (lf 855785095679164458) (lf 16175194287) (lf 16175194287)) (lf 6443188235))) (node (node (node (lf 1155085) (lf 9150539907251877609496) (lf 1155085) (lf 1155085)) (node (lf 129204361715875) (lf 8855473095452583051340) (lf 129204361715875) (lf 129204361715875)) (node (lf 8707854109071898132620) (lf 7453250294686092181516) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3260681)) (node (node (lf 14161207443) (lf 9150611967044938924060) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607917) (lf 134699302060040) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711885013) (lf 8781559987581718446100) (lf 16711885013) (lf 16711885013)) (lf 3293521)) (node (node (lf 119309428007063) (lf 918833286473154612) (lf 119309428007063) (lf 119309428007063)) (node (lf 34638576148527) (lf 134703462809670) (lf 34638576148527) (lf 34638576148527)) (node (lf 62129454243941) (lf 7453277323980437848090) (lf 62129454243941) (lf 62129454243941)) (lf 1116991671687872519)) (node (node (lf 106113677893785) (lf 126450683035702) (lf 106113677893785) (lf 106113677893785)) (node (lf 125908377182341) (lf 6494019600652427411464) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153054011731837104) (lf 909823888732012592) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1117019160485757030))))) (node (node (node (node (node (lf 90117) (lf 6641530511643681980440) (lf 90117) (lf 90117)) (node (lf 105563922071704) (lf 126450683084854) (lf 105563922071704) (lf 105563922071704)) (node (lf 1468229558381068294) (lf 7674638242969750470664) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 974947) (lf 909831590682116158) (lf 974947) (lf 974947))) (node (node (lf 81000833945388945089052676) (lf 1026904284635856920) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053944579064430763) (lf 1026937269984641108) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7449747535) (lf 7453277316283856453644) (lf 7449747535) (lf 7449747535)) (lf 3244301)) (node (node (lf 46730922074131) (lf 810742494550982700) (lf 46730922074131) (lf 46730922074131)) (node (lf 132504104607889) (lf 1103478675124649996) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711885013) (lf 7453178242589612261398) (lf 16711885013) (lf 16711885013)) (lf 3228009)) (node (node (lf 119309428072601) (lf 954862083089530932) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115691405487) (lf 134704133898320) (lf 106115691405487) (lf 106115691405487)) (node (lf 1621361843598311524) (lf 7453340374375221149722) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 112159246352438))) (node (node (node (lf 1335431) (lf 7084360455804573614104) (lf 1335431) (lf 1335431)) (node (lf 1417379) (lf 9150503897146556252218) (lf 1417379) (lf 1417379)) (node (lf 14564335753) (lf 909801898499457032) (lf 14564335753) (lf 14564335753)) (node (lf 2007253) (lf 936859780147445834) (lf 2007253) (lf 2007253))) (node (node (lf 253969) (lf 8412490002516081475612) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 9150639019429028773972) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 6493929535256949604372) (lf 14027432081) (lf 14027432081)) (lf 3293463)) (node (node (lf 99516339658901) (lf 9150449846254446313516) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557179412) (lf 134700241584150) (lf 3557179412) (lf 3557179412)) (node (lf 6510215200) (lf 828755799991205910) (lf 6510215200) (lf 6510215200)) (lf 83566507786251)) (node (node (lf 102814874558611) (lf 1080962874132398132) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197744801) (lf 5682263782215928414216) (lf 141300197744801) (lf 141300197744801)) (node (lf 1071986469458690218) (lf 855785095008075808) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 1026922976333217803))) (node (node (node (lf 10000375941) (lf 1026904284635512856) (lf 10000375941) (lf 10000375941)) (node (lf 15503581351) (lf 954868680561950784) (lf 15503581351) (lf 15503581351)) (node (lf 128656552321218) (lf 7453151215494289850380) (lf 128656552321218) (lf 128656552321218)) (lf 2105589)) (node (node (lf 3288473609) (lf 1080949679992520732) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 1117018059967332448) (lf 12819226795) (lf 12819226795)) (node (lf 48384216547396) (lf 6493974571253223391252) (lf 48384216547396) (lf 48384216547396)) (lf 3326247)) (node (node (lf 30238247673875) (lf 8855464070661142249516) (lf 30238247673875) (lf 30238247673875)) (node (lf 531458844581478422) (lf 134701315325990) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 15772442787) (lf 936849887629803542) (lf 15772442787) (lf 15772442787)) (lf 954848888546885643)) (node (node (lf 86322065875085) (lf 1080966172666970166) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 828744803935240200) (lf 15235326147) (lf 15235326147)) (node (lf 62129856929895) (lf 7453277330577507614758) (lf 62129856929895) (lf 62129856929895)) (lf 1080976068271767563))) (node (node (node (lf 9739988966106397196292) (lf 7822338305145354944536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 9150666030031676768320) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 828747003226963980) (lf 112713566560397) (lf 112713566560397)) (lf 17249018049)) (node (node (lf 1204243) (lf 8634031075386093895708) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333661712) (lf 1103469878763061256) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14564253847) (lf 909828289731313684) (lf 14564253847) (lf 14564253847)) (lf 3350935)) (node (node (lf 18143619751945) (lf 8412553066105004310580) (lf 18143619751945) (lf 18143619751945)) (node (lf 32438948806682) (lf 134703731900490) (lf 32438948806682) (lf 32438948806682)) (node (lf 61029808136231) (lf 7453232287984164061210) (lf 61029808136231) (lf 61029808136231)) (lf 864790093561856052)) (node (node (lf 4228112407) (lf 1080976068271767606) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 6493974564656153624584) (lf 125907840311491) (lf 125907840311491)) (node (lf 1974385) (lf 7674755355251759988778) (lf 1974385) (lf 1974385)) (lf 125351037239307)))) (node (node (node (node (lf 548871) (lf 8412417942723020161048) (lf 548871) (lf 548871)) (node (lf 2886000675) (lf 1035953265466703926) (lf 2886000675) (lf 2886000675)) (node (lf 15503777987) (lf 882806691161735176) (lf 15503777987) (lf 15503777987)) (node (lf 811059) (lf 107764488405060) (lf 811059) (lf 811059))) (node (node (lf 86321394720901) (lf 1116976278525444120) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055131661) (lf 1035944469373648980) (lf 26941055131661) (lf 26941055131661)) (node (lf 495439944778072134) (lf 909828289194442764) (lf 495439944778072134) (lf 495439944778072134)) (lf 3211535)) (node (node (lf 46732801155093) (lf 8633886968994110799916) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959857203) (lf 1103464382010146836) (lf 3959857203) (lf 3959857203)) (node (lf 6107578442) (lf 828750302432985110) (lf 6107578442) (lf 6107578442)) (lf 3211631)) (node (node (lf 7969822190145161576584) (lf 8634031088580233429044) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105565935583406) (lf 5460866824533992112136) (lf 105565935583406) (lf 105565935583406)) (node (lf 61030076801067) (lf 7969903251635556663322) (lf 61030076801067) (lf 61030076801067)) (lf 6040240139))) (node (node (node (lf 1597603) (lf 810731502253277208) (lf 1597603) (lf 1597603)) (node (lf 1417349) (lf 9150539925943575281722) (lf 1417349) (lf 1417349)) (node (lf 118760544960648) (lf 8781587002582412951560) (lf 118760544960648) (lf 118760544960648)) (node (lf 7986798647) (lf 8781623070961850581072) (lf 7986798647) (lf 7986798647))) (node (node (lf 647199) (lf 810733701276532764) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 131948912312410) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 7674521155976508391444) (lf 1728595) (lf 1728595)) (lf 3277083)) (node (node (lf 117110136316053) (lf 8412670155297269645356) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170901) (lf 1103492969715548186) (lf 12148170901) (lf 12148170901)) (node (lf 7181475939) (lf 7969759134248457289750) (lf 7181475939) (lf 7181475939)) (lf 83568923705355)) (node (node (lf 12483518610) (lf 8855464075059188760628) (lf 12483518610) (lf 12483518610)) (node (lf 869299194036617376) (lf 828743704423596040) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16175177963) (lf 972878685319921696) (lf 16175177963) (lf 16175177963)) (lf 954868683179196480))) (node (node (node (lf 13221666949) (lf 1116976278525100056) (lf 13221666949) (lf 13221666949)) (node (lf 1368201) (lf 1080969471202115648) (lf 1368201) (lf 1368201)) (node (lf 1679437) (lf 8781316788803793485836) (lf 1679437) (lf 1679437)) (lf 2007261)) (node (node (lf 5436219409) (lf 9150422815860589019164) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 1117021358502264928) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530389) (lf 720657311219318804) (lf 119311307530389) (lf 119311307530389)) (lf 3260715)) (node (node (lf 10256524826167014998022) (lf 9150666019036560490540) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16711622837) (lf 1103492970789290026) (lf 16711622837) (lf 16711622837)) (node (lf 6980149346) (lf 7453367393773962166294) (lf 6980149346) (lf 6980149346)) (lf 94561624227851)) (node (node (lf 121506840682637) (lf 105559559241782) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161633475) (lf 7969669054559328321544) (lf 14161633475) (lf 14161633475)) (node (lf 13503521126143666798638) (lf 909828290939273254) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 116557293027412))) (node (node (node (lf 1122437) (lf 9150503878454858579992) (lf 1122437) (lf 1122437)) (node (lf 90068884532267569981440010) (lf 9150539935839179931724) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 8781343810401557757964) (lf 114912724033677) (lf 114912724033677)) (lf 3195139)) (node (node (lf 5570256915) (lf 1116978477548650524) (lf 5570256915) (lf 5570256915)) (node (lf 12953460911) (lf 134702523547656) (lf 12953460911) (lf 12953460911)) (node (lf 1777753) (lf 7969849205141493235732) (lf 1777753) (lf 1777753)) (lf 3227975)) (node (node (lf 88520954929301) (lf 7822284277342989189172) (lf 88520954929301) (lf 88520954929301)) (node (lf 102816351084699) (lf 134706147819630) (lf 102816351084699) (lf 102816351084699)) (node (lf 131407143297191) (lf 6494019610548032061466) (lf 131407143297191) (lf 131407143297191)) (lf 98965106933812)) (node (node (lf 53328528777241) (lf 1026937269984591926) (lf 53328528777241) (lf 53328528777241)) (node (lf 13758931077) (lf 720650714149552136) (lf 13758931077) (lf 13758931077)) (node (lf 62129789796432) (lf 909828291610361904) (lf 62129789796432) (lf 62129789796432)) (lf 136348502524000)))) (node (node (node (node (lf 286739) (lf 6641602569237720039448) (lf 286739) (lf 286739)) (node (lf 1400995) (lf 1053968763756265526) (lf 1400995) (lf 1400995)) (node (lf 14564253893) (lf 972878683709308936) (lf 14564253893) (lf 14564253893)) (node (lf 2007251) (lf 111063023288394) (lf 2007251) (lf 2007251))) (node (node (lf 112710479093893) (lf 9150611964845915668504) (lf 112710479093893) (lf 112710479093893)) (node (lf 3221594124) (lf 8486529211176512684116) (lf 3221594124) (lf 3221594124)) (node (lf 62128917192783) (lf 7453376395475658784780) (lf 62128917192783) (lf 62128917192783)) (lf 3326223)) (node (node (lf 83418980732527781374738436) (lf 94564442882092) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148170915) (lf 1103486372243030036) (lf 12148170915) (lf 12148170915)) (node (lf 50033282596890) (lf 8781370837496880168982) (lf 50033282596890) (lf 50033282596890)) (lf 3342703)) (node (node (lf 50029859676187) (lf 1026919677798596660) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362584096) (lf 6272523563778688778248) (lf 4362584096) (lf 4362584096)) (node (lf 60480320782378) (lf 8781623041275036631066) (lf 60480320782378) (lf 60480320782378)) (lf 125353386082358))) (node (node (node (lf 1409359877) (lf 8855247886883911794712) (lf 1409359877) (lf 1409359877)) (node (lf 1876101) (lf 1080966172667281466) (lf 1876101) (lf 1876101)) (node (lf 50033081294923) (lf 5903624713299868942348) (lf 50033081294923) (lf 50033081294923)) (lf 8121139304)) (node (node (lf 1433735) (lf 8855247889082935050268) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 1117018059967332442) (lf 4228243495) (lf 4228243495)) (node (lf 1745107) (lf 6125012668180596998164) (lf 1745107) (lf 1745107)) (lf 3244321)) (node (node (lf 117110136283269) (lf 9150539918246993887276) (lf 117110136283269) (lf 117110136283269)) (node (lf 30239992635415) (lf 1103492970118201376) (lf 30239992635415) (lf 30239992635415)) (node (lf 15504023779) (lf 7674638250666331865110) (lf 15504023779) (lf 15504023779)) (lf 1035911486239457304)) (node (node (lf 15944730714125) (lf 9150620987438333214772) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027619828400288) (lf 7969660047360073564168) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16175177957) (lf 7969885240535582031904) (lf 16175177957) (lf 16175177957)) (lf 105562176749632))) (node (node (node (lf 319495) (lf 8633913979596758794264) (lf 319495) (lf 319495)) (node (lf 1515697) (lf 1080969471202164800) (lf 1515697) (lf 1515697)) (node (lf 44535388872717) (lf 7231799293808627335180) (lf 44535388872717) (lf 44535388872717)) (lf 17248936127)) (node (node (lf 14026940557) (lf 9150449837458353291292) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446959) (lf 9150639028225121796196) (lf 62126769446959) (lf 62126769446959)) (node (lf 9003002018649834406084) (lf 6494019607249497178132) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244337)) (node (node (lf 83573018345606) (lf 98962086740020) (lf 83573018345606) (lf 83573018345606)) (node (lf 16711622809) (lf 1103489672657010736) (lf 16711622809) (lf 16711622809)) (node (lf 15906676933) (lf 7969903249436533407766) (lf 15906676933) (lf 15906676933)) (lf 94564040146955)) (node (node (lf 990879889489084556) (lf 1080969471201902646) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042086981) (lf 6272586614173472079880) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175194347) (lf 7969903258232626429990) (lf 16175194347) (lf 16175194347)) (lf 1117009263874179079))) (node (node (node (lf 221195) (lf 8486457120597125791768) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 8486529206778466173004) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854109071898132676) (lf 828753600296828940) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3178761)) (node (node (lf 14161191059) (lf 1116978477548699676) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 1103492968507588616) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769369) (lf 7674755343157132083220) (lf 66526963769369) (lf 66526963769369)) (lf 3195211)) (node (node (lf 101715631349911) (lf 8633941016587685855284) (lf 101715631349911) (lf 101715631349911)) (node (lf 102816283967642) (lf 134702925938750) (lf 102816283967642) (lf 102816283967642)) (node (lf 127008761233574) (lf 7969759136447480545306) (lf 127008761233574) (lf 127008761233574)) (lf 1053941277911760948)) (node (node (lf 87046200935750735069642768) (lf 1117009263874179126) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377247941) (lf 7453232278088559411208) (lf 125908377247941) (lf 125908377247941)) (node (lf 141303419363537) (lf 7453367408067613327408) (lf 141303419363537) (lf 141303419363537)) (lf 1080989262411497483)))) (node (node (node (node (lf 1204357) (lf 8412490000317058220056) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 1117021358502264886) (lf 12013854883) (lf 12013854883)) (node (lf 14564253833) (lf 7674728314962298044424) (lf 14564253833) (lf 14564253833)) (node (lf 1728691) (lf 118759604682840) (lf 1728691) (lf 1728691))) (node (node (lf 918820095555379332) (lf 9150638986443679940632) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879686285) (lf 8634112170965712289876) (lf 11879686285) (lf 11879686285)) (node (lf 12396716465226540220432) (lf 7969930265536739541004) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3162391)) (node (node (lf 99516339626131) (lf 1080958476085542956) (lf 99516339626131) (lf 99516339626131)) (node (lf 837768498751226002) (lf 1103478675795738646) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 121510263619740) (lf 7453232285785140805654) (lf 121510263619740) (lf 121510263619740)) (lf 702645113813434392)) (node (node (lf 85232590831888008332066826) (lf 1116991671688183860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691389089) (lf 7674476113383164837896) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407411962027) (lf 828755800662294560) (lf 131407411962027) (lf 131407411962027)) (lf 131948911968267))) (node (node (node (lf 4630683653) (lf 918817891968008216) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 8855473085556978401338) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291179273090748661770) (lf 828743704692031500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140754200461528)) (node (node (lf 2214731789) (lf 85768349859868) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 1117024657037197402) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 7231817312605183361044) (lf 1728659) (lf 1728659)) (lf 3211559)) (node (node (lf 7822230218758660702340) (lf 1053936877919010860) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 279253416822489110) (lf 1103486373450989606) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 15772475619) (lf 855785094336987158) (lf 15772475619) (lf 15772475619)) (lf 774704906874748956)) (node (node (lf 17594132365324) (lf 102260621656118) (lf 17594132365324) (lf 17594132365324)) (node (lf 3615931174303144902723) (lf 5903633718300100444168) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 15906676909) (lf 8781559994178788212768) (lf 15906676909) (lf 15906676909)) (lf 1080969472745799744))) (node (node (node (lf 1368199) (lf 8412580072309605793816) (lf 1368199) (lf 1368199)) (node (lf 101166882275464) (lf 9150611986836148224064) (lf 101166882275464) (lf 101166882275464)) (node (lf 114912724082885) (lf 8781325796003048243212) (lf 114912724082885) (lf 114912724082885)) (lf 2105593)) (node (node (lf 11879587985) (lf 954848888949997596) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 9150666053121420951658) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834291348) (lf 7453277320681902964756) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162431)) (node (node (lf 48929945346069) (lf 1053941275965177908) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638576050203) (lf 134701986414640) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029942616103) (lf 828750302701420570) (lf 61029942616103) (lf 61029942616103)) (lf 1080958476085461003)) (node (node (lf 2214846487) (lf 112156629106742) (lf 2214846487) (lf 2214846487)) (node (lf 13758931139) (lf 7453178234893030866952) (lf 13758931139) (lf 13758931139)) (node (lf 16040943847) (lf 909828291207708714) (lf 16040943847) (lf 16040943847)) (lf 125351037190155))) (node (node (node (lf 42334217707533) (lf 1026904284635807768) (lf 42334217707533) (lf 42334217707533)) (node (lf 129205167055019) (lf 9150621000632472748108) (lf 129205167055019) (lf 129205167055019)) (node (lf 8707854107422429315212) (lf 7674611223571009454092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3293449)) (node (node (lf 12013756563) (lf 8855473069064303984668) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 1103512759717183496) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564368537) (lf 8781587009179482718228) (lf 14564368537) (lf 14564368537)) (lf 3342673)) (node (node (lf 88520954912905) (lf 8412634130898297126964) (lf 88520954912905) (lf 88520954912905)) (node (lf 96111964126363120197550110) (lf 1103512763877933126) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66527500755045) (lf 7674638252865355120666) (lf 66527500755045) (lf 66527500755045)) (lf 1116991672695062580)) (node (node (lf 106113677893777) (lf 128649974726710) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670172895966150788) (lf 828755799051681800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1085498367919390896) (lf 8781560002974881234992) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1080992560946429963))))) (node (node (node (node (node (lf 155653) (lf 702645108377616408) (lf 155653) (lf 155653)) (node (lf 105563922071696) (lf 128649974775862) (lf 105563922071696) (lf 105563922071696)) (node (lf 1468229558850871302) (lf 7969786148149640167432) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 974931) (lf 104465953521726) (lf 974931) (lf 974931))) (node (node (lf 81000834017446539126980612) (lf 1035911484024815640) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053944578930204834) (lf 1080980466318393428) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5302214727) (lf 7674638245168773726220) (lf 5302214727) (lf 5302214727)) (lf 3293453)) (node (node (lf 29139004497941) (lf 7822230229749414133804) (lf 29139004497941) (lf 29139004497941)) (node (lf 8855301943827497320592) (lf 134702523580428) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14564368537) (lf 7674539171474529533974) (lf 14564368537) (lf 14564368537)) (lf 3309929)) (node (node (lf 6789122479188201341064) (lf 954862083492184116) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953575611) (lf 134704670769240) (lf 12953575611) (lf 12953575611)) (node (lf 1621361844068098150) (lf 7453367395972985421850) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 116557292929078))) (node (node (node (lf 1597575) (lf 7527082313574408159256) (lf 1597575) (lf 1597575)) (node (lf 1482915) (lf 954865382027067450) (lf 1482915) (lf 1482915)) (node (lf 118761216065732) (lf 8781559980984648679432) (lf 118761216065732) (lf 118761216065732)) (node (lf 2007221) (lf 8781587038866296668234) (lf 2007221) (lf 2007221))) (node (node (lf 385041) (lf 9150359765465805717532) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 9150666041026793046100) (lf 3288719403) (lf 3288719403)) (node (lf 132505178579089) (lf 828744804740546580) (lf 132505178579089) (lf 132505178579089)) (lf 3162395)) (node (node (lf 117108525703317) (lf 918828888426643500) (lf 117108525703317) (lf 117108525703317)) (node (lf 434196) (lf 1103469879971020826) (lf 434196) (lf 434196)) (node (lf 53332220182560) (lf 7231889371298733047830) (lf 53332220182560) (lf 53332220182560)) (lf 864774700399067160)) (node (node (lf 102265051635858) (lf 1116991671688233012) (lf 102265051635858) (lf 102265051635858)) (node (lf 106115288670369) (lf 5903624711100845686792) (lf 106115288670369) (lf 106115288670369)) (node (lf 1071986469458493610) (lf 882806692772347936) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 1080966172666970123))) (node (node (node (lf 1155205) (lf 1035911484024471576) (lf 1155205) (lf 1155205)) (node (lf 1035923583015338118) (lf 8412670166292385923136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15705145547) (lf 7674512144379207122956) (lf 15705145547) (lf 15705145547)) (lf 2105581)) (node (node (lf 5435957257) (lf 1116978477548355612) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 1080990361923141728) (lf 16040452267) (lf 16040452267)) (node (lf 48384216547348) (lf 828750302298767380) (lf 48384216547348) (lf 48384216547348)) (lf 3162411)) (node (node (lf 30238650343447) (lf 9150611975841031946284) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526453) (lf 1103512761730449446) (lf 12953526453) (lf 12953526453)) (node (lf 8634112179769926238370) (lf 972878684648833046) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 85767946993675)) (node (node (lf 121506572230797) (lf 1116994970222805046) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624729795) (lf 7231799291609604079624) (lf 13624729795) (lf 13624729795)) (node (lf 62129856897103) (lf 855785095410728998) (lf 62129856897103) (lf 62129856897103)) (lf 1117004865827602439))) (node (node (node (lf 1188959098322862084) (lf 918817893310365720) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90067113590792198824411146) (lf 954875277631717452) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 7231817308207136849932) (lf 130305886871693) (lf 130305886871693)) (lf 17248952513)) (node (node (lf 1543675923) (lf 8855392004271011168284) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 1103473177297993736) (lf 11879702701) (lf 11879702701)) (node (lf 1728711) (lf 936849887495585812) (lf 1728711) (lf 1728711)) (lf 3178821)) (node (node (lf 48930482233365) (lf 8633913994989921583156) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015911276715) (lf 134704134553680) (lf 105015911276715) (lf 105015911276715)) (node (lf 131407143526599) (lf 7674593216869081333786) (lf 131407143526599) (lf 131407143526599)) (lf 864790088797028363)) (node (node (lf 1318945) (lf 1117004865827602486) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 828750301493461000) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856913457) (lf 7969903260431649685546) (lf 62129856913457) (lf 62129856913457)) (lf 126452897726560)))) (node (node (node (node (lf 155659) (lf 8486204919017992585240) (lf 155659) (lf 155659)) (node (lf 3422871587) (lf 1053967664244621366) (lf 3422871587) (lf 3422871587)) (node (lf 1892551) (lf 891813890416492552) (lf 1892551) (lf 1892551)) (node (lf 679987) (lf 909835988728627270) (lf 679987) (lf 679987))) (node (node (lf 95118293082253) (lf 8486529178191163850776) (lf 95118293082253) (lf 95118293082253)) (node (lf 3221594154) (lf 1053958868151566420) (lf 3221594154) (lf 3221594154)) (node (lf 1712209) (lf 936849886958714892) (lf 1712209) (lf 1712209)) (lf 3244303)) (node (node (lf 46732801187861) (lf 8855247897879028072492) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959873587) (lf 1103473178103300116) (lf 3959873587) (lf 3959873587)) (node (lf 6107578394) (lf 7453205264187376533526) (lf 6107578394) (lf 6107578394)) (lf 3244399)) (node (node (lf 7969822190145161560200) (lf 8855392017465150701620) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1581121) (lf 5534653800828964536328) (lf 1581121) (lf 1581121)) (node (lf 61030076604459) (lf 909811794104107034) (lf 61030076604459) (lf 61030076604459)) (lf 9060483126))) (node (node (node (lf 873787397950718084) (lf 8412526029114077249560) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1876141) (lf 1116994970223067194) (lf 1876141) (lf 1876141)) (node (lf 118761216065672) (lf 972852293282758664) (lf 118761216065672) (lf 118761216065672)) (lf 2039929)) (node (node (lf 81605370723245044590002182) (lf 8412526031313100505116) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 136347495694426) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 7969669061156398088212) (lf 6107603027) (lf 6107603027)) (lf 3293467)) (node (node (lf 99516339626117) (lf 8486457131592242069548) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416622741) (lf 134700510019610) (lf 12416622741) (lf 12416622741)) (node (lf 7181492323) (lf 8781415873493153955862) (lf 7181492323) (lf 7181492323)) (lf 83571944194072)) (node (node (lf 1286173) (lf 9150611980239078457396) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119024) (lf 7231790284410349322248) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906726117) (lf 101165808025632) (lf 15906726117) (lf 15906726117)) (lf 954868679756480523))) (node (node (node (lf 1613957) (lf 7822257240352062128152) (lf 1613957) (lf 1613957)) (node (lf 12416589991) (lf 1116998268757950528) (lf 12416589991) (lf 12416589991)) (node (lf 44535388921925) (lf 6124994649384040972300) (lf 44535388921925) (lf 44535388921925)) (lf 1941725)) (node (node (lf 9731940489) (lf 8412580074508629049372) (lf 9731940489) (lf 9731940489)) (node (lf 8781505959783715651750) (lf 1117024657037197408) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 117112149942421) (lf 828753600833699860) (lf 117112149942421) (lf 117112149942421)) (lf 3309867)) (node (node (lf 10256632912558071889926) (lf 864790088797044788) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12953526425) (lf 134701583761450) (lf 12953526425) (lf 12953526425)) (node (lf 6778798148) (lf 7674728322658879438870) (lf 6778798148) (lf 6778798148)) (lf 837764092583575563)) (node (node (lf 121506572181645) (lf 1026926274868150326) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235375299) (lf 675614717875765256) (lf 15235375299) (lf 15235375299)) (node (lf 13503521126143398363182) (lf 101166210678822) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1026937272333533268))) (node (node (node (lf 1187977) (lf 954846689926742040) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 1117004865827717196) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510062301325) (lf 828750301761896460) (lf 121510062301325) (lf 121510062301325)) (lf 3252619)) (node (node (lf 10134659219) (lf 1026906483659112476) (lf 10134659219) (lf 10134659219)) (node (lf 16174686383) (lf 1103486371437723656) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769429) (lf 7453367392674450538516) (lf 66526963769429) (lf 66526963769429)) (lf 3293511)) (node (node (lf 84122774184073) (lf 864790090944610356) (lf 84122774184073) (lf 84122774184073)) (node (lf 104466155454634) (lf 1103490773108179006) (lf 104466155454634) (lf 104466155454634)) (node (lf 130857387704518) (lf 7231889373497756303386) (lf 130857387704518) (lf 130857387704518)) (lf 98962086723595)) (node (node (lf 53330676293661) (lf 1035944469373550646) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369674949) (lf 8781370829800298774536) (lf 15369674949) (lf 15369674949)) (node (lf 62129789599792) (lf 972878686393663536) (lf 62129789599792) (lf 62129789599792)) (lf 1035953267681312868)))) (node (node (node (node (lf 548899) (lf 774702702415675416) (lf 548899) (lf 548899)) (node (lf 1466531) (lf 1080990361923141686) (lf 1466531) (lf 1466531)) (node (lf 13356277897) (lf 101164197412872) (lf 13356277897) (lf 13356277897)) (node (lf 2007219) (lf 1071967774337515594) (lf 2007219) (lf 2007219))) (node (node (lf 112711552835717) (lf 8855473066865280729112) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686315) (lf 8634103163766457532500) (lf 11879686315) (lf 11879686315)) (node (lf 62128917192781) (lf 7674755338759085572108) (lf 62128917192781) (lf 62128917192781)) (lf 3195157)) (node (node (lf 86321931657363) (lf 1026915279751790636) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170899) (lf 1103496267847827476) (lf 12148170899) (lf 12148170899)) (node (lf 14832804045) (lf 6494001593950499291158) (lf 14832804045) (lf 14832804045)) (lf 3252619)) (node (node (lf 50031738724379) (lf 1035926877187555380) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738289045536) (lf 6493884492663606050824) (lf 35738289045536) (lf 35738289045536)) (node (lf 58830449360938) (lf 828753601639006240) (lf 58830449360938) (lf 58830449360938)) (lf 125351036895243))) (node (node (node (lf 4630585349) (lf 9150395792063801491480) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682631024772) (lf 8486529196882861523002) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 58829979623499) (lf 6124985642184786214924) (lf 58829979623499) (lf 58829979623499)) (lf 8121139288)) (node (node (lf 11678122118) (lf 9150395794262824747036) (lf 11678122118) (lf 11678122118)) (node (lf 7449468967) (lf 1080990361923141722) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 6272586620770541846548) (lf 14295916739) (lf 14295916739)) (lf 3277089)) (node (node (lf 6641530511650192507012) (lf 94564443177004) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638307581975) (lf 1103496268653133856) (lf 34638307581975) (lf 34638307581975)) (node (lf 15772459235) (lf 7969786155846221561878) (lf 15772459235) (lf 15772459235)) (lf 1053925884748972056)) (node (node (lf 18143888187405) (lf 8855491096656953032756) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 666607518621007880) (lf 4765294659) (lf 4765294659)) (node (lf 16175177933) (lf 7674755349754201849888) (lf 16175177933) (lf 16175177933)) (lf 1026926277217255488))) (node (node (node (lf 581639) (lf 9150422813661565763608) (lf 581639) (lf 581639)) (node (lf 1450121) (lf 1116998268757999680) (lf 1450121) (lf 1450121)) (node (lf 43985633099844) (lf 7453160222693544607756) (lf 43985633099844) (lf 43985633099844)) (lf 2105535)) (node (node (lf 10805715081) (lf 7822338307344378200092) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 9150666049822886068324) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834406036) (lf 7453250299084138692628) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260721)) (node (node (lf 1253401) (lf 98962489393204) (lf 1253401) (lf 1253401)) (node (lf 1116998273120764056) (lf 1103492971191943216) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1099008066820260036) (lf 909809595080851478) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 94564442800139)) (node (node (lf 990878240020267148) (lf 1116998268757737526) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042021381) (lf 6493947543058389352456) (lf 55531042021381) (lf 55531042021381)) (node (lf 132507192090799) (lf 909818391173873702) (lf 132507192090799) (lf 132507192090799)) (lf 1117009264881107028))) (node (node (node (lf 352267) (lf 8634031073187070640152) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 8855464088253328293964) (lf 129205167038635) (lf 129205167038635)) (node (lf 8117504253868195217548) (lf 7453232280287582666764) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3211529)) (node (node (lf 10403111059) (lf 8486529180390187106332) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 1103496267042521096) (lf 16174686381) (lf 16174686381)) (node (lf 1549304248486494232) (lf 7969903248337021779988) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3178833)) (node (node (lf 119307817394327) (lf 9150449850652492824628) (lf 119307817394327) (lf 119307817394327)) (node (lf 1564735) (lf 134703328591940) (lf 1564735) (lf 1564735)) (node (lf 130857387475110) (lf 8781415875692177211418) (lf 130857387475110) (lf 130857387475110)) (lf 1080962875676033076)) (node (node (lf 87046201075363972919787536) (lf 6443188278) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747289221) (lf 7674593206973476683784) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507191877809) (lf 7453376415266868084784) (lf 132507191877809) (lf 132507191877809)) (lf 1117018060974129252)))) (node (node (node (node (lf 1335429) (lf 8633850929201975492632) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 1117024657037197366) (lf 15235080355) (lf 15235080355)) (node (lf 14564335813) (lf 7453376393276635529224) (lf 14564335813) (lf 14564335813)) (node (lf 134155586912434) (lf 1071975470918910040) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 918828891648401540) (lf 9150666008041444212760) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577741) (lf 8855473099850629562452) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716473473078771728) (lf 5903633724897170210836) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3211543)) (node (node (lf 117108525670547) (lf 1116987273641377836) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 1103492969447112726) (lf 1482805) (lf 1482805)) (node (lf 53332287299617) (lf 7674593214670058078230) (lf 53332287299617) (lf 53332287299617)) (lf 774702707851493400)) (node (node (lf 85232590957989897477251082) (lf 1026919677798645812) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197744825) (lf 7969624018563054534664) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407411765419) (lf 7453250305681208459296) (lf 131407411765419) (lf 131407411765419)) (lf 136348502523958))) (node (node (node (lf 9463472261) (lf 954846689523843096) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 9150620990736868098106) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385855918090) (lf 7010429357724455305228) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 140754200461496)) (node (node (lf 3288473613) (lf 1026906483658768412) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 1035953265466703968) (lf 12819243183) (lf 12819243183)) (node (lf 48933972369429) (lf 7453178241490100633620) (lf 48933972369429) (lf 48933972369429)) (lf 3227943)) (node (node (lf 7822230220957683957892) (lf 1080958476085887020) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 531458844581576742) (lf 1103490771497566246) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 15504007363) (lf 882806692101259286) (lf 15504007363) (lf 15504007363)) (lf 810733703893778460)) (node (node (lf 88521223397525) (lf 102261024309302) (lf 88521223397525) (lf 88521223397525)) (node (lf 13356277955) (lf 6124994647185017716744) (lf 13356277955) (lf 13356277955)) (node (lf 15906480301) (lf 972865487422292000) (lf 15906480301) (lf 15906480301)) (lf 1116998269764829248))) (node (node (node (lf 1630343) (lf 8633941001194523066392) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 8855473088855513284672) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 6125012663782550487052) (lf 130306155323595) (lf 130306155323595)) (lf 2105585)) (node (node (lf 14027071633) (lf 954848889352650780) (lf 14027071633) (lf 14027071633)) (node (lf 11216124835161333678124) (lf 1103458883646619656) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14564352151) (lf 7674638249566820237332) (lf 14564352151) (lf 14564352151)) (lf 3211583)) (node (node (lf 18143619768329) (lf 1080962874132054068) (lf 18143619768329) (lf 18143619768329)) (node (lf 32439015923739) (lf 1103512762401538096) (lf 32439015923739) (lf 32439015923739)) (node (lf 65427989127207) (lf 7453205266386399789082) (lf 65427989127207) (lf 65427989127207)) (lf 1116987274648551468)) (node (node (lf 4228128799) (lf 1026932871938015286) (lf 4228128799) (lf 4228128799)) (node (lf 14295802051) (lf 7674539163777948139528) (lf 14295802051) (lf 14295802051)) (node (lf 16040943791) (lf 101166479114282) (lf 16040943791) (lf 16040943791)) (lf 126450683035659))) (node (node (node (lf 42334217674757) (lf 1053925882802683928) (lf 42334217674757) (lf 42334217674757)) (node (lf 129205167022243) (lf 9150639015030982262860) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854109071898083468) (lf 765688909446594572) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3326217)) (node (node (lf 14161240211) (lf 9150620974244193681436) (lf 14161240211) (lf 14161240211)) (node (lf 12953460881) (lf 1103463281961631756) (lf 12953460881) (lf 12953460881)) (node (lf 2040025) (lf 6125012669280108625942) (lf 2040025) (lf 2040025)) (lf 3277145)) (node (node (lf 101715631349909) (lf 8633995059783214399540) (lf 101715631349909) (lf 101715631349909)) (node (lf 11732417495893935505438) (lf 134703731245130) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66528037642343) (lf 7969786158045244817434) (lf 66528037642343) (lf 66528037642343)) (lf 1116991671687872523)) (node (node (lf 106113677861009) (lf 131948912263222) (lf 106113677861009) (lf 106113677861009)) (node (lf 1630279) (lf 7453250292487068925960) (lf 1630279) (lf 1630279)) (node (lf 9445818464107209818288) (lf 7969930285327948841008) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 1117021359509012586))))) (node (node (node (node (node (lf 286725) (lf 7822122132363240767512) (lf 286725) (lf 286725)) (node (lf 105563922038928) (lf 131948912312374) (lf 105563922038928) (lf 105563922038928)) (node (lf 12027736546106338197510) (lf 8781442887394336833544) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 974899) (lf 909834889216999492) (lf 974899) (lf 974899))) (node (node (lf 81000834017453136398098442) (lf 1053925882802733080) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1053944579064422562) (lf 1117009263874228308) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449731147) (lf 7969786150348663422988) (lf 7449731147) (lf 7449731147)) (lf 3326221)) (node (node (lf 46731190542357) (lf 810742497369554988) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 1103496267310956556) (lf 1466419) (lf 1466419)) (node (lf 16711884953) (lf 8781343815899115896854) (lf 16711884953) (lf 16711884953)) (lf 3342697)) (node (node (lf 7969714099905612644488) (lf 8412670159695316156468) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953575599) (lf 1103512765085892696) (lf 12953575599) (lf 12953575599)) (node (lf 1621361844068098148) (lf 8781532969282489057306) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 116553870131211))) (node (node (node (lf 1335443) (lf 7822230218754297856024) (lf 1335443) (lf 1335443)) (node (lf 1876131) (lf 8412670162993851039802) (lf 1876131) (lf 1876131)) (node (lf 972891882010476680) (lf 7969930263337716285448) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 8121147495) (lf 972888577166475338) (lf 8121147495) (lf 8121147495))) (node (node (lf 647185) (lf 810733698457960476) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 125351037239386) (lf 3288719399) (lf 3288719399)) (node (lf 16174948497) (lf 7231799298206673846292) (lf 16174948497) (lf 16174948497)) (lf 3195163)) (node (node (lf 99516071190661) (lf 9150503889449974857772) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622771) (lf 1103478676064174106) (lf 12416622771) (lf 12416622771)) (node (lf 1859683) (lf 7453250300183650320406) (lf 1859683) (lf 1859683)) (lf 954846692946640920)) (node (node (lf 10470252690) (lf 8486529193584326639668) (lf 10470252690) (lf 10470252690)) (node (lf 141300197695649) (lf 6272559592575707807752) (lf 141300197695649) (lf 141300197695649)) (node (lf 1062978719843958954) (lf 891813892027105312) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 1116994970222804999))) (node (node (node (lf 13221601413) (lf 1053925882802389016) (lf 13221601413) (lf 13221601413)) (node (lf 1450151) (lf 8634031095177303195712) (lf 1450151) (lf 1450151)) (node (lf 128656552321218) (lf 7969660049559096819724) (lf 128656552321218) (lf 128656552321218)) (lf 2105565)) (node (node (lf 3288604689) (lf 8412553052910864777244) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 1117019159478976608) (lf 12819226791) (lf 12819226791)) (node (lf 46734747664404) (lf 7453205263087864905748) (lf 46734747664404) (lf 46734747664404)) (lf 3195179)) (node (node (lf 30238650327059) (lf 9150620983040286703660) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288703129) (lf 1103478677137915946) (lf 106115288703129) (lf 106115288703129)) (node (lf 1876069) (lf 101165136936982) (lf 1876069) (lf 1876069)) (lf 1116978478555529244)) (node (node (lf 88521223348365) (lf 918839882200645686) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 7453160220494521352200) (lf 14161600707) (lf 14161600707)) (node (lf 13503521126143666995246) (lf 882806693175001126) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 1117004866834595916))) (node (node (node (lf 1188963496369373188) (lf 8412634115505134338072) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 90068884478223274941366282) (lf 8412670172889455689804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301381) (lf 7453178237092054122508) (lf 121510062301381) (lf 121510062301381)) (lf 3162371)) (node (node (lf 1812111379) (lf 9150539909450900865052) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 1103475376321282056) (lf 106114751783085) (lf 106114751783085)) (node (lf 1630359) (lf 972878684514615316) (lf 1630359) (lf 1630359)) (lf 3162439)) (node (node (lf 48929945329673) (lf 9150422829054728552500) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911276699) (lf 134704671424600) (lf 105015911276699) (lf 105015911276699)) (node (lf 131407143526567) (lf 7969741122048971030554) (lf 131407143526567) (lf 131407143526567)) (lf 954862086109429812)) (node (node (lf 53330676293663) (lf 116554273030198) (lf 53330676293663) (lf 53330676293663)) (node (lf 14295867589) (lf 7453205256490795139080) (lf 14295867589) (lf 14295867589)) (node (lf 62129856716849) (lf 909820590197129258) (lf 62129856716849) (lf 62129856716849)) (lf 128649974775819)))) (node (node (node (node (lf 286731) (lf 8855139800492854706200) (lf 286731) (lf 286731)) (node (lf 6644097059) (lf 1080989262411497526) (lf 6644097059) (lf 6644097059)) (node (lf 15503777987) (lf 909828288926007304) (lf 15503777987) (lf 15503777987)) (node (lf 64877763379250) (lf 936859785516154954) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 112710479126669) (lf 8634103130781108699160) (lf 112710479126669) (lf 112710479126669)) (node (lf 26391299309580) (lf 1080980466318442580) (lf 26391299309580) (lf 26391299309580)) (node (lf 53331750412365) (lf 101164465848332) (lf 53331750412365) (lf 53331750412365)) (lf 3260687)) (node (node (lf 46732801122309) (lf 9150395803058917769260) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691405347) (lf 1103478675661520916) (lf 3691405347) (lf 3691405347)) (node (lf 6107512858) (lf 7969714098252183502870) (lf 6107512858) (lf 6107512858)) (lf 3285391)) (node (node (lf 1269787) (lf 9150539922645040398388) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 5682227753418909384712) (lf 35738356162593) (lf 35738356162593)) (node (lf 60480320979018) (lf 8781559990880253329434) (lf 60480320979018) (lf 60480320979018)) (lf 6442893323))) (node (node (node (lf 1089541) (lf 8486313005409049673752) (lf 1089541) (lf 1089541)) (node (lf 1482885) (lf 1026922976333529146) (lf 1482885) (lf 1482885)) (node (lf 118761216049288) (lf 5534689831825006821388) (lf 118761216049288) (lf 118761216049288)) (lf 66528440295513)) (node (node (lf 1187975) (lf 8486313007608072929308) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 1035953265466703962) (lf 4228243499) (lf 4228243499)) (node (lf 6107586627) (lf 675621314945531924) (lf 6107586627) (lf 6107586627)) (lf 3178785)) (node (node (lf 117108525670533) (lf 8634031084182186917932) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098979476296319124) (lf 1103473178908606496) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6913024067) (lf 7231916392896497319958) (lf 6913024067) (lf 6913024067)) (lf 1026904286984699928)) (node (node (lf 18143888236565) (lf 8634112153373526245428) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231119008) (lf 7453151213295266594824) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726093) (lf 7453340377673756033056) (lf 15906726093) (lf 15906726093)) (lf 105562176700480))) (node (node (node (lf 73735) (lf 837753100017549336) (lf 73735) (lf 73735)) (node (lf 11879637129) (lf 1026926274868412480) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921869) (lf 6272568601973985820684) (lf 44535388921869) (lf 44535388921869)) (lf 140753864851676)) (node (node (lf 10805715085) (lf 8486367050803601473564) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 8634112179761805312100) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 7453232284685629177876) (lf 119311307415701) (lf 119311307415701)) (lf 3178801)) (node (node (lf 10256632915856606773254) (lf 918833285130797108) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 134702523875376) (lf 16711688377) (lf 16711688377)) (node (lf 6980149316) (lf 7453376400973216923670) (lf 6980149316) (lf 6980149316)) (lf 918828887084204043)) (node (node (lf 720662262378037388) (lf 1035933474257109046) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8338874188302428700867) (lf 8781325793804024987656) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13503516619794991923246) (lf 7453340380972290916390) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1026937269984591883))) (node (node (node (lf 1253513) (lf 954846690329395224) (lf 1253513) (lf 1253513)) (node (lf 129204361732267) (lf 1026932871938179148) (lf 129204361732267) (lf 129204361732267)) (node (lf 130306155323533) (lf 7453205258689818394636) (lf 130306155323533) (lf 130306155323533)) (lf 3260675)) (node (node (lf 10403094675) (lf 1053928081825988636) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607919) (lf 1103489669972656136) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287332377) (lf 7674728321559367811092) (lf 53332287332377) (lf 53332287332377)) (lf 3342663)) (node (node (lf 101715094462613) (lf 8412580087702768582708) (lf 101715094462613) (lf 101715094462613)) (node (lf 104466155454618) (lf 1103492972131467326) (lf 104466155454618) (lf 104466155454618)) (node (lf 130857387704486) (lf 7453250302382673575962) (lf 130857387704486) (lf 130857387704486)) (lf 98965106982964)) (node (node (lf 53330676293657) (lf 1053958868151468086) (lf 53330676293657) (lf 53330676293657)) (node (lf 14295801989) (lf 6494001586253917896712) (lf 14295801989) (lf 14295801989)) (node (lf 62129386946608) (lf 101166881767472) (lf 62129386946608) (lf 62129386946608)) (lf 1053967664244621323)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822194189957278826520) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1859747) (lf 1117019159478976566) (lf 1859747) (lf 1859747)) (node (lf 14564335815) (lf 7453340364479616499720) (lf 14564335815) (lf 14564335815)) (node (lf 1859795) (lf 972891881070067792) (lf 1859795) (lf 1859795))) (node (node (lf 112711552966797) (lf 9150620972045170425880) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611234445) (lf 8855464092651374805076) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192721) (lf 909804097522712588) (lf 62128917192721) (lf 62128917192721)) (lf 3227925)) (node (node (lf 99516071190675) (lf 1035922479140749356) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824099) (lf 134700107366420) (lf 12550824099) (lf 12550824099)) (node (lf 14832803997) (lf 828753600967917590) (lf 14832803997) (lf 14832803997)) (lf 3187075)) (node (node (lf 50031738740763) (lf 1053941275965472820) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362469408) (lf 7231754255613330292744) (lf 4362469408) (lf 4362469408)) (node (lf 130307900334251) (lf 7453232291282698944544) (lf 130307900334251) (lf 130307900334251)) (lf 126452897726518))) (node (node (node (lf 1409392645) (lf 837753097467379736) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 8855464078357723643962) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 6272559594774731063308) (lf 58829979639883) (lf 58829979639883)) (lf 8121024600)) (node (node (lf 1187857) (lf 864776894657511452) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 1117019159478976602) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 6493947549655459119124) (lf 14295916691) (lf 14295916691)) (lf 3293473)) (node (node (lf 7822122132367603810436) (lf 1116987273641672748) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65425170161703) (lf 134700912672800) (lf 65425170161703) (lf 65425170161703)) (node (lf 15369789635) (lf 792716004769005590) (lf 15369789635) (lf 15369789635)) (lf 1080947482513244184)) (node (node (lf 17594132414484) (lf 9150639001836842729524) (lf 17594132414484) (lf 17594132414484)) (node (lf 5033730115) (lf 8781316786604770230280) (lf 5033730115) (lf 5033730115)) (node (lf 16175177901) (lf 7969903254934091546656) (lf 16175177901) (lf 16175177901)) (lf 1026926274868150283))) (node (node (node (lf 1122439) (lf 7822284261949826400280) (lf 1122439) (lf 1122439)) (node (lf 1515657) (lf 8486529200181396406336) (lf 1515657) (lf 1515657)) (node (lf 43985633099788) (lf 7674521151578461880332) (lf 43985633099788) (lf 43985633099788)) (lf 1958079)) (node (node (lf 11879456905) (lf 918820092333621276) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 8855491124144743727206) (lf 62126769446957) (lf 62126769446957)) (node (lf 9002984002601856041108) (lf 7674611227969055965204) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3309873)) (node (node (lf 18143619768341) (lf 1026919677798301748) (lf 18143619768341) (lf 18143619768341)) (node (lf 1531963) (lf 1103496269726875696) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 8781559988681230073878) (lf 1892455) (lf 1892455)) (lf 1026915279751708683)) (node (node (lf 990879889489035404) (lf 954875276826345526) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953940561512599404548) (lf 828747002958528520) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175194343) (lf 7453277332776530870314) (lf 16175194343) (lf 16175194343)) (lf 1117009263874179083))) (node (node (node (lf 614411) (lf 8855392002071987912728) (lf 614411) (lf 614411)) (node (lf 102816082649251) (lf 9150611993433217990732) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707800064226900869260) (lf 6494019602851450667020) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3227913)) (node (node (lf 12013723795) (lf 8855464061865049227292) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 1103500665089097736) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777877) (lf 909808495569223700) (lf 1777877) (lf 1777877)) (lf 3244369)) (node (node (lf 101715094462601) (lf 7822338320538517733428) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356244535) (lf 1103500669249847366) (lf 35738356244535) (lf 35738356244535)) (node (lf 1071983720075411622) (lf 7231916395095520575514) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1080962874132037643)) (node (node (lf 88521223381137) (lf 125351037190198) (lf 88521223381137) (lf 88521223381137)) (node (lf 125907840311429) (lf 7969741112153366380552) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153054011731837136) (lf 7674755358550294872112) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 1080990363466727526)))) (node (node (node (node (lf 1597573) (lf 9150359763266782461976) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 8412580091001303466042) (lf 12013887651) (lf 12013887651)) (node (lf 14027366537) (lf 7674755336560062316552) (lf 14027366537) (lf 14027366537)) (node (lf 2040053) (lf 7969903271426765963326) (lf 2040053) (lf 2040053))) (node (node (lf 918828892453732493) (lf 6641602571436743295004) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15906218125) (lf 9150621005030519259220) (lf 15906218125) (lf 15906218125)) (node (lf 12396716473473078755344) (lf 6124994653782087483412) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 3227927)) (node (node (lf 117110136283283) (lf 8412553061706957799468) (lf 117110136283283) (lf 117110136283283)) (node (lf 434226) (lf 1103496267982045206) (lf 434226) (lf 434226)) (node (lf 6510280784) (lf 7969741119849947774998) (lf 6510280784) (lf 6510280784)) (lf 810731504870522904)) (node (node (lf 85232590957988797898440714) (lf 1035926877187604532) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115691323553) (lf 8781280757807751200776) (lf 106115691323553) (lf 106115691323553)) (node (lf 129207851638955) (lf 7453277327278972731424) (lf 129207851638955) (lf 129207851638955)) (lf 136347495350283))) (node (node (node (lf 10000343173) (lf 83568923951128) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 9150666026733141884986) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 7231790286609372577804) (lf 129206375243971) (lf 129206375243971)) (lf 1153058410180837560)) (node (node (lf 5435957261) (lf 1035913683047727132) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 1053967664244621408) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 7674539170375017906196) (lf 46734814781461) (lf 46734814781461)) (lf 3260711)) (node (node (lf 7822230220957885309060) (lf 1116987273641721900) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 531458844581576726) (lf 1103496269055787046) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 15504007331) (lf 891813891356016662) (lf 15504007331) (lf 15504007331)) (lf 85765531074571)) (node (node (lf 88521223397517) (lf 1026922976333217846) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624713411) (lf 6272568599774962565128) (lf 13624713411) (lf 13624713411)) (node (lf 8855504637150434525356) (lf 8781623044573571514400) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1026932871938015243))) (node (node (node (lf 1122313) (lf 8855301930079440338968) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 9150620994035402981440) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082829) (lf 6272586616372495335436) (lf 114912724082829) (lf 114912724082829)) (lf 2105537)) (node (node (lf 14027202705) (lf 8412670146501176623132) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795126800) (lf 1103463281693196296) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1777863) (lf 7969786154746709934100) (lf 1777863) (lf 1777863)) (lf 3244351)) (node (node (lf 48930482233367) (lf 1116991671687888948) (lf 48930482233367) (lf 48930482233367)) (node (lf 34088820293674) (lf 134703329247300) (lf 34088820293674) (lf 34088820293674)) (node (lf 57731273252903) (lf 6494001596149522546714) (lf 57731273252903) (lf 57731273252903)) (lf 98965106638900)) (node (node (lf 2080595991) (lf 1035940071326974006) (lf 2080595991) (lf 2080595991)) (node (lf 15369543875) (lf 7969687068957837836296) (lf 15369543875) (lf 15369543875)) (node (lf 16040911023) (lf 7453340383171314171946) (lf 16040911023) (lf 16040911023)) (lf 136347495645195))) (node (node (node (lf 42334217805837) (lf 1080947480969560088) (lf 42334217805837) (lf 42334217805837)) (node (lf 837765199746654370) (lf 9150666036628746534988) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5436465227) (lf 8781415867995595816972) (lf 5436465227) (lf 5436465227)) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 9150638988642703196188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174817457) (lf 1103466580496564236) (lf 16174817457) (lf 16174817457)) (node (lf 1777817) (lf 6272586621870053474326) (lf 1777817) (lf 1777817)) (lf 3318163)) (node (node (lf 119309428007061) (lf 8855355988668131672116) (lf 119309428007061) (lf 119309428007061)) (node (lf 11732417495893667069982) (lf 1103512764146368586) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66528037642341) (lf 8781442897289941483546) (lf 66528037642341) (lf 66528037642341)) (lf 102258474139659)) (node (node (lf 864779649611399312) (lf 136347495645238) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1468216364241534982) (lf 7674611221371986198536) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1153054011731607728) (lf 882809992917844030) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 1117024658043895920))))))
set_option maxRecDepth 524288 in
private def p30485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3786159805300e637847e2c35b041609ac36487150d7a3ae26f0c2b303c2349c5fe8f5901863674360815502c237941bf8de1040d0dfe07482b300a607841c6837e9f17373c6f88d831bbe305c6488053054e01cc10580c300620a2c7c082669dff358c6bc8c671ade014c159807105163bfa36fcf4104d50dfe1bf866d0dbd378606e8de309be3e2c2408de09f7f3efc3544fc38b620a827a0cf410d553f06039805305660cd46988bc71a4e3154061835b041600c47c0826a9f7f1c5433b80649f7b191c1d64fbb9b960cd46a04fb98cfe3ede38b86a49f6b00a41fd4fb380560fea7d8c40d09d13b46768826a9f5f014c11d468f8d1e02b27d6c5e909353d4e0298f529f57037c05a4fa985d602d27d3c2ed01693e9606b80b48d331c3c34c4fa38bce126a7d0c0751e193e7e37386729f3b06b40ff4f9b81a6027a7ccc0d301313b8e77180ac9f2f0ab475c4f9581be3e52379c7190de53e5615c80b49f23013c05686890e2e19cc03280071d750bee17d80b48dd7011c04d468d815a1a2434687170e2a19cc3758f9107fd3e4e02d82bb016901a60348f1703e93e2e0f080731f153e4600480649f1f01140504f8d866a1b027c5c0e9066a3c327c4c26b002606627c3c4a301693e1601880849f070cdc30745618ac2183a7c0c0651eff3c543644f7d818612147794401809e10027bdc0ad0d121c5c37a849a9ef30b1414346938d2602b27bbc6c90e2a1a7c7b84f75809e3da27b9c15900c53dc6027815d02953dbe1df84489edb3c5437b4ef3809e3bca7b5c68901593da605686890e2e19cc0324ebb9d7608ea7b3c04f1ecb3d7c0344ecb9d961b227b1cf150da53d8602780631ebf19cc38b869b02953d760608f5b809e01a27acc15d01820a9c3604eeb809e00d40314ec7871e0b82360c04f1dd61bfc36082390026001c7634eeb809e19ec3518eea9dc73b8c11e4f57881a15ca7aac1ad03e51b8638786e09ea703a40ef807506b60cd40cc8f431dca1aa27a8c6ff0d993d3e0768f228ddf1b8c377468b8d1602b27a6c35b1da702b476981989e970afc2fb4f499e2e07c27a3c04f017202040318f459e2a1a0a7a1c0e9029129ce557843514e5099603a82649e831c3c36546878df61b8c3434f3f84ce3cf60408f3b8d9a1bfc3424f3984320b041434f37895a13c42624f359dca1b22348c69101593cce18583209cc71b1473182da9e630c2c1b14eff84163bfc75c4f2f81de06aa796c57b0c653cae0678eae9e531a5438c86749e4f0c2c1b04f25819a19c2791c05902a53c861338ed1815a3b443634f1f8e2e1b1278ec15d00c13c6e1c682e09e331c5435e4f178d663c5638a86769e17014c7854f1382ba07c2786c0511e193c46185831e9e1f03741034f0d815a1a34336c66d0d3e053a773c6c71dce0b7a56bc5e50ab62b5a785c03300c13c2638c86809d673acc16f4f078d121b14056819704d53c160698f03808a0262780c07500a6082c7768eff84ce1aec77ec7190d8d3b8e77186bc9df7014c7764ef983b206c405680830d121c5c33f4ef781a611ac76fc047013919c601e80988cd31ae436086690ce219cc3768ede9deb1a340564ef3815a1a2434686690cda19cc3758edf9dbe0192778c7150dd53bbe36086ff0dd93bb6105823a9dd7018400281489dd3020416d86811dcf1c643684ee19dc202b2772c7150d3d3b8e38a868c9dc31a3c72f81488daf19c436b4edf80121002757c1c71d5d3b7638b869a9d9f01447674eb180c202b475886729db71c3c3554ec39d861ae276cc1df02913b5e38b86b89dab1c6435346e78e2e1b9a769c6a71da31c643454ecf81d23b36056868d1d9719b434f814a9d9303b40a946a18d421c3c35f4ec782920184762c69b1d871c5c3394ec18e321a5275fc6710d813af6295858e9d771b0405686710d213ae610582389d6f03d40d54eb585b63ace05686cf1d631c5c3444eaf80860262756c65d0bae196210ec62307ce1454269421b8436087430e4eab83fa0bf41d94ea983d61482753c08f08f93a960ca81b69d47129c05a4ea18c3e198431d4e9f9cba00b274ec4ad0a193a6e0f783929d33188c25984fb0a2e049426a4e9783da0e4a749c3491d253a56037842c9d27188c188812b065d18fe331861f069e18fa748c0dd07653a3e30f863a9d1b0dbc1b8831705013a2e743861c9d130ec4177c30305de02d2743c02700521512742c221058a0a02741c6111c913a06161827e9cff0b041404e7d8a2a16e41f984729cf7005c37287170ccd39e631085550c9a134a73bc65b0c7939d610a821306e539ce1b78373042639c616182809cdf0e141b74e6d89ce139407f4e6b865603c409a4e69878a1102733c3c5089129e67338a790af215fc53d4a7994fe15ec53c4e6794ee29d42be8a728003001c00082a70476399616f86b91cc71c5c36746db8e2e1b6a730c65f0c9d397e38786a09cbb085410b861c9cb703540b881fe9cb317dc30082bf0169190633186409caf03540b882009cab02bc1024e538c3e18fa728c0db0609393e1df845b088139363148e4b89e618d2724c5190c9d391e21a850a9c8b086413f4e43886a164a720c4350a2138fe07e81a69c7b18a431a4e3b896a12dc0164e398c6a38de303831e9c6b14144194e3385ae17ba718c30d06ee0d7a717c21905820912716c2d70519) (ReplayFast.packedGroup 6 0x15746f343598896178c2488de301ba12a211dc6dd0366030c02981e100e600cc07382a91e1619cc38b86670d4a1ae400b8199033612bc1ac823a9d931b1c15480751d9232f46b18bdb18ce00cc10580c305163e041334ec980ea1b1c154805903c20d6c764820b04d61b2438a8fc102a605540b98fbe9f830aa403a835b041609ac36487150cee014c07186b11f16030c7e48c43006201927c5cbaf03662e62764c07518ea333c14580e7036609a47a081988d8f01640b58ec8874f0dfc1d38d791b86375c03981e106b60acc105826b0d9a1bfc3568deb0d8e367c7c48cdb02de3e247a78cda9f1301cc07381af03311b1e02c817302a6038c7c543a78d7a0dfc1d38d6f1b822ff40f086c71b3a0e3c7828cd51e9e05bc6ed40698a3a01a27c1c54100593c160618163035e3d2478546c78d8e05cc6ed46c79b821b1c36f46dd82ce13846f246c780b2054c0768cd5035a038c2708de502ce00cc06181e100e63c2c33986750e2e1c64352869503321ace78881108477014c00b8239047614bc7c143a78d7a0dfc1d38f051f120df45ed8d5d0d6632f40b78d8086fb082c03a82a903c20d6c7e5826b0d8e1c6436e8fc102de0df46d44fc186b607841548fc49f130aa45f98d631b2e030c0f0835b071e3e24667816f1b953c1602c8fc11f8e2f6c6ae86b31d9232f2359c38f03ba030c105805300ea0aa40b18f0b0ce619dc38b87150d121b1435986d3015a099c0fa81f11d8e0a2424981ad1e0a36227e3c0591f963b247e34fcb855201d4105835b04d61b2438a867700a6039c35881af17ce030c7e4c03300c93f1e154807504160d6c13586c70e321b740f08fc586fa331a7e0c2a900b22fcc6b18d97018607841ad838f1f123b246674f8982c606bc35381f0874f01d415486bd06fe3e2410583a702aa05cc0b58fbf0e2a1b24135835b1b013efe33b8c0f19c63e760618f0a874f082c154805902a6009c00d80e301da3e2c65e8d8116561b7c0e58bdb0066030c10580cf00ea0aa47c082670512027410383a70c9e16e41a282349f03014c7c04f8b819e1ac40d682009f131af41bf8bf31ac63e240b98dca9f1301640a980ed199e00cc071835b03c2030c02780750dbe06b47df81988dbf033c10046bd86fe1b7c6bc86bd1b853c7602c817102a537d603980e301da06640d98cda8d7b375c159807304160d6c13586c90e2a1af40298eed1bf2157c2738df48dbf0dfc34f86df1e3919c614486711ebf027428c81d08c7713f431d4eff871a081a36fc2a900ea082c36f8eff1ebe319c6ae828b1e7b099c36387190da23cf27afc20b0552095c6458da9017a0a2c0d88f5e9eef0a2c6454f7381c603b43588f73036206bc6214f7398de06cc6634f5f80ea0d6c13586cd0dfe1a14358800501013cf61548f5e9dff3bfc105807505520d6c1358f3d0d62038c0738f7300b2338c0b681529ee701640bb81529e7b033410581ad0ce20a2479e4f659b5206bc6714f5f818e0e3c16d4f3d8d8e1c6436886c90e2a1af402982a904763cf406580c71b6a36e420c855f1b613cf615482db05be0e3c6dc855f0bd236c420c8db49caf099c36386cd0e321bfc368868505b602041c68f9c8dbf01640b8815301c6082c1548e57035a3bfc358c07503c20d6c36f81988d4f01d435a86b10e1e1c6436586a71f1119b679e826886ff0dfc3368f4384ae380a336c66d1af2370c6eb8d3100e607841ad80e900a60acc10583351f8d19b634f866d1e3b095c6ed466d8cda3bfe12b8d809d9701d406686b30d9207c413381ad051219c2336c20b00ea0aa41ad826b0d921c5435e8053055219b475c4eaf83c2014c19a8f429bc303a4360c0511d951a7e12b8dca8cdb095c7dd437f8cda0dfc6e78df11b06377c60b8d490d3e05540ae81591b5e33a4355c0cf0d551a7e07481df041601cc15380531baa33a434f86c11b5d1a7e0678eaf05121a7a34dc0e903be19cc38b869b1ee1375607481df1ba3030c0298f5f1e151b060ae80c300a63d92355c1c704011a7e765826686ff19b41bf8dc31b822fcc6b18d1b00ea0d6c0f080e90d5606640d6869f1b2e05747bb80c3009e01d4154826b1bc2001c0698dd100c2375433b85e90e2a1b4c763469f835a013c15480cf1bc21b2438a869f0d82052a6f0c07504d20a2478146ab8186013c1ad807505521aa435587150e1e19dc365826b04d2001c1448de11e3a365a6f0c04f1e563dcc66746c182aa08021bfc66d05660dfc7dd83351a0634c45e38d2700e607841ad820b04d61b2436386cd0e2a1c6437f86770dba1ab43608d0d06fb0e3c1be46c18186078406786c1071a37840ff815502fa3c2c6544de180e606b40e3819901ce32a2360c2b306f90dfe159805306fe2f6c6bc8d6f1a06030c03a820b03c63d6475c86c11aba1af40ac8715197a1b24795828904cd0dfe159805300e63f140f082b31bae349c5fe8f5901863674360815502b233540e3837f040519b67c5866d1f7637846e18dc117e6358c63a82a900ea0d6c06181e100620a2c13486c70d9a1c6437f86dd0d0a02040d681b10366365c667817d1dfe0e341014eff85520df26f0c3351f82340a336cf8b1dfe3e2c03981e11bc2370c6e08bf31a3631d4154835b009e03a4145866d04d137860f0807300a60acc6f08dd71a620d6c10580e91f8f09ac336c66d0d91)) (q (ReplayFast.packedGroup 6 0xb2c2d24fc18736081a667c69f041601d40568375199e3f047e3cc6f07870a2c1e14fc184160a947e38b990516099c3648f511dca1a147e086c7178e3f2e0ef80e902953f065cc8f8b1f822eba7e4c20b1ba63e8a7e3c37504ae322c145820b00ea0f0a7e0c0370101333e34f8ccf1f82365a7e2c6530b493f061058075019e3cac0e3828906b20e340ff817b02fa303a667cccf1b2f365c5f34fbf894218027d1c2a51dce099a7cbc5c5016a0b2c6dd4d9784ae36a2667c69f015a333c6078baf01ce2bcc0678053054a01d41ba839b1b2e0a240228099013a072c73b817303062f1c61081df1f2e307c237846b0c9e306426d8653098216941c98a469f2f3b347c4c4831f0b195c6124f7d9cbe052a6cbc39b01ce082c15282670d923b9473b8173178e077c0a54ccf999e01bc05682891e4a072c7be8d969c3f0fa42dc8e8309b90d7658e835d1aa1365e067805716c6384c6cb8ec91c3d3e0633686a10c813df60678f73873606041034ccf815a333c34f4dd39c26365e2f281531c29333e105807506b20dd41c94bf3871a0e2a34fcdd31b2e1a7c5f98ccf1b9507d60fa849305c13dc678a80629e7707640d7803300c1333e79d8ccf06fe346c0ae8f6b818e1a6e34d8f5a9cfb010c09f81350132028401380d31cfa08d27acc2671e8f1b2478a8f5a8e0719cc76e87029e7f0e7432d83549e7b099c7bf80629e77031c0ec81af02c6039c01980630ce619d47db8ec103363c2e0898f07895a142a782c0811e033cec1334eed8d82099a735cee50295374e0568e6b18ea02f41458eed199e06cc01b80810d063c5434f8bf300c605640b38d1b09c2374a776ceed1b953be606e82009ddb31d405e828b054a0e6c0be825717e600c477680b107160d5c1348eef9efe0192776c031017a0a2c0ff81ad1dd302043418ee39e2a01921e1c39306b10f061e183c10c393b66022829f08e2027240ec045053e3b2404e85af103a0b5c42e4ec9808a0a7c04e85b50b5e2262735ce6b1b953b1e2f38483093539ae34f8bf3018602b47358ccf1d7705f43554e6b9d7205cc7358d1a9d730e6c73bc0cf040d39ae01980e703be05647b04e638ce63b740a54e2f807a033c0b88f1d004e03dc1978e2f053e387a717c0cf013a08d42dc8e1f8c9e0e8c1034df583662dba6f8c53700593796772814e9bbf1afc72f814e9b9f06b404c4b6f81ce1ac243eceef080d1c66074814e80d3013c0344359854a0d6238bc0531d751c560298ee28e2702ec77c471181963e8a387c0771ef919a602a86688d630abc358470985523b1a383c0711e8d1c1602e8faa8e07076c7b846ff83b63d62200c48108011bf60388f848df70ab47804065809e0192033c04f00cd018e0278062833301cc0cc423980a608e2042c07101090226038808884cf01d4133419b80e6066a0d0c0730341100e02a8402810301c4040443b80ee10ea1ffc05507fd101e02a8406880b0154202419d80e6067211fc053047d08f6029823c829f01440a7414b80a2052a0a6c051029905260288148887b01dc21e408380e2020a043c071010d1bc624a845484d701d4135426980ea09a20cfc073033d18ee30f863a8dc71c5438146978e2a1a5a366c7171ed5199e38b86668d8b1c5c38446bd8e2e1bc235cc6e30e251ad637187068d5b1b8c37d46a58dfe1c4234ac6ff0e091a2638786fc8cdf1c3c35a466b8e3219aa00bc66f002d19ae33580168ccf199c00b40618182013c030437b86b60784157837a8d03013c0ec80c302c600cc0d780608cef0e14143466d80a63e5a320c0e900a23b6231ec1d91f11157630f8e768aab0124735452f8c3e1902122c05b0489135631184d489bb18842aa44db8c46136a26bc62309ad134e31184d289b3188c26c432f8c4a0cba1d3c61f0c790dfe0b78f4e86fb016c717435d88de193a0a9c2cb016902b61bf80ad1b9e37c40a98daf1b06377c7a18c17047633a47a7816f1c050d6673182668477031c0ec820b00e60a9c02980e702c606bc0198f0b0ce61c5c33386a50d72005c11d8f8882a7377c1058d8300e637c415386c719d2054c64880bd051600dc0d98f3e82a7054c0b98e0282a71b1c6748d831e86305c0198df10186039c6ef820b00e60a9c0298b6f00b2054c013801b01f203dc36f81ad06b202ac2708e1f0c3a059c78586730cea1c5c38c86c51e0e1a54133887d02220a2429a831d04690d661ac816709c2387a1acc0330186039c1058073054e014c78586730e2e199c35286b9002e066411dc19b1dda3ae429784af06ba083e315860e815b0dfc02c86bd074e02b46bc8dc31bae320c03981e105660d6c105826b0d9a1bfc3568df51bd608346cf8f8919b605bc0a9420d80b205cc0a940ad855202b41068d6318ce35bc6ae80710516082c79e420d855201cc0f0820d00a6083c5fe8b4b18f236740618031071e06c47828ee919aa0a2403081691bb637941968155009203b402c84e309ba04ec72e84cf046a00b429b83ce80c33d24030420f85520164105837d1ee6054a106c073055237045f98d9718ea0d6c06181b100620a2c33640ad9d9235bc63c8dc117fa1b1c66a823b041a083c36e81b31b822ff4061805303c201cc01980e705523c2c33986750cee1c5c38c87150d121a9435c86810d2a1b4c05681990336020c08984ad06b20b841bb860f047a) (ReplayFast.packedGroup 6 0x3340698c1f018e07641058053054a01d47c486911ea21b5c135835707160e3478d82e0878702b434f805f0786010c06381d90416014c15282570dea05540bf8c211846307c1bf8bc701d22bcc0218ccf0512026404e81cd1ddb11bc6e7c6550c9d333e10582a51dd9308e03a8f970a3a1a443668f510d5e099c0f982891b9d1bd6056869f00be0f0c1bf8257178e2bcc02180c703b2082c02982a500ea3f1c0af8c210dea307c61186911ea2099c1448099013a07346674c238dea307c5798043065a3ddc0e68c23051202742378fad873a193a611caf304161bec7d185570bc6171461282cb0bc2194c7e2864f0b5e027237ac0430416014c15280751f2e1a443668f510dea099c144809d08963eb46114fc7815a1a7c02f83c306fe095c5e380e915e6010c06381d90416014c15280751f8e3e5c60f8fd1039a3d7c1338289013a333e237832d199d3f46056869f00be0f0c12b8af31eed3f1e5798043018e0a9403a86910d9a3d443578267051202640d681cd065a07c479f838d103a193a7cbc481090630746128f8580ba054a7afc1d90d923bf4772868b0cae3094244814b183a139c5e34eb984ce1ade1448eb88d3333cc241815319f10f0e0ec820b054a0f0c06680d3175e307c0d780e71e820d5c34c80b1018e07641c5838d03e21adc78dc5e71f091ade05882a50d6e1abc777c6d71e36375234cc15702ca2f1c2708c208787082c15283c31dde099a00bc1130d32005a777c28903ca011475ccf5f0131132e2d385350a8608d21e1c2a50d923c6477d82570cae30942ad8c2285bb071c0c8c17d03fd017e34f820b00ea02b41ba82dd0186017c7e3805f05ba030c34f82a5015a064405883c302aa07f46ea867300c6132c018817d19150f0e061820b054a0f0c645828b00623bbc13343c39d72030c10582a500ea0dd41cd837f0786082c62a81df01d236e413586cb1db606640d682029d73082c1528eb919160a2c7cb8f1f04cd3ae606182a5073637543398f971d72310a7cbc67301863d6601880649e7b018c0188c8a9caf37543398f5a9bab082c78f826b1b730d5c1c544cb81863e7403180311885064602f82dd01861a7c10582a5015a0644265815502fa322c31cc28b00623cf2265c20b099618e26dbc0e91ecd36d610586ab854a3d620c8c05f05ba1a7c3558155032205540b98b330516310c6ea8c549667082c15282670d923c5471746ab8d3e082c16e80ad0996017c31ccfc11915132e06182a500ea0a2c0188e568323082c1528c8b19c60a2c7ce8f7f04cd017e16e80c30d3e02b402f81911fa2331c6d484cb0162034c6da837f1a1a077c1058053054a01d431c826b06ae0e2c1c686ab0d221b5c6dc82e08c733bf4355868a8997017c056869f05ba06447e88cc702aa0dfc68681611b6e0dfc68680431666030c7e981ad039a3e5c144809d065a0e7432785b9046a009c09d84cb1cb90e761ce863906a93e5e07481df0416014c15280750df6099c1ac8fa30d963bf41c68edb0d1606647cb835701660e2a7e9cb331eed3f460ac81671a1a13846db419180be0b740c88da906fe343407481df1f93030c7b34f4183323d041354db98bd236e27e2c29f199d3dde19680451cfa026c09f829f0a2a333e79f864e8323017c16e804501861a7c1058053054a01d40568cc701ce3e7401986730cea3c7c760826704d60a2435981ad0322026436680d31b6a1aae24186571b75017e16e869f015a1aac667805f04b53dce72e82349d7300cc03246ab8186082c15286ab1e561b7e1448f588d571aac36f8045019e3ae2763c0c31d8d3ae610582a519c6039c7ce80330ce619d478f8ec104ce09ac1448099035a1aca36fc04502fa05cc36f4d979d7e19ec7ad46df819e082c1528e2f0ce619d478f8ec104ce09ac1448099035a1b7c07380330d651b7e76e8fcb19511aae75c820b054a1aac36f8ce3035a365a741c6250c3e0d52717c0c31eb5365e0738f9d00662dfe33986751e3e3b042b8c6b304d50b7634f80ad05ba15c405e8b9904ae322a2b8c20b00ea0dd42b883c3173115c612b85711c1e10647bb8ad79c461bea2b8cf7704163e8c1d1c5e91c250b766cb82dd0d3e02b42b88ad70196033c056815500ae00f412b8b7f05123c9404e81cb07463f125bfc0570df62dfc712c4191c47384c2af8e0c96ff388c2ad81531c4915c605682dd0ae22b5e6678c0e8ae3033c05681550d3e015c01e82571f920a24792809d039638bc1d1c41908de128410380b507463a0c16585a70ae2193c5be8ad716fd38be7958257054a3dcc79281cb1e56095c5b18e2e9f8b095c7074f73841601d47078ce31c2635040ef815b1c22106c706855f1d93120438b4ccf819e05547e042dd815a333c05e82dd18de2e6405e8c8b016e3dca16ecccf1b2e032c05b80ad05ba2bcc60f80451d920a2416a8f2b013202740e5846f08d6193c1d18207181e0e8c60c8baf0306308426d84c11f8a291a764c0ad0d3e0b7405180b704160a9413386c91dca3b246074fcd8b963092764c39b1d762ebc073820702e6052c5e342dd819602dc05682dd05120b640378257007a027402b8ec91c1e128444c8fcd01690b76056869f00de0b727e7c46f01393bfe5b18e130c9e156c6e9c6531c290b7610582a504ce3bf436880b71ba63bfc16e4dd384ae015c05b8dd29f9b))) (q (q (ReplayFast.packedGroup 6 0xdfc0638c5502ba1a6a42ec85d04ae2ff2599c45301052176599885d19e2217410581d900e6031c0f282a700a6057c12b8b9918420a2c01c826718323bf4345841d01c23e5c60f4cf581620e2a599cb3310ba33c612b8b99178e00dc1bf8bae9667082c153805304ae2cca5a5cc930abe325a599c0e900e6031c5cc828b1ebe099a42ec20b054e1b7c12b8b988dbf031c0d886dd85163c1234fc571054e0d7434f8d6f18ce082c14580bd04ce1b2478a82571eb22f6a34fc571054e014c1ae80ad00be31e46ce80bd04ae2ff434f86df1a4e0dfc36e8cd48dbf05541cd807303be3c3c63c80311bc63da424186571bd11a7e12b8bfd00620e6c05e8b4b00c619d433d8f091d821a5434f8d2702e60dfc1068cd5004e006c07180f901ee06cc0888081063a0a241aa862d046a379c30e85470a6a21742f185868d3f00c4346c0630ce63b747e545719ac61a7c6e0435d815a095c1ae8dc31af2375c600868d1b3e1c0c2b88df70e0603040ec82ad04160dd436f80630ce63b5c78f866d1df609ac186862b067e2b5e0748f608dbf034c156820b005e00d46f9846b0dbe0272381c16302ba336c1bf8d308ae303040ec8db71a620dfc2b88cda8d6f14740f94571806603040ec8073055a3cec031838d0ce615c40588dd48d1b375c2458ebb1a62336c0ac803307361a346fc46999cc6019a346c0cf055a019c3398ed71baa3bec0598dfa8ae30314156805300c619cc6ea86cd01662b5a1aec257015a0d746e08d6f17fa15c466a837f1a4e077c0748ebb1b3a05741bf8fc91a4d15c66b7837501ce00cc2b88d9d035e058c7ce86730cea3edc76086818c7a0444185835e8ae335bc073848b1a4e077c0ac8dd089170e6c06783c382e6081a14fc29f0c9d0e7606981cd08da026a1aec68101a63b2c10582a504ae02b41ba8571018e0d745ed8f3f197a010c1bf8d0302ba1bfc1998db5051202742358d85006a018c3398f1f06c209aa1aec68101a615c40638ecb015a0f0c346837f091605540b4815d1aa635541bf804301a6123434c8289013202740e6832d073a0d7234cc20b054a099c37d86c90abe3c546a78065082200d46a5448b86fe010c0ec80c701a6123402982a500ea2ccc144809d08d63dac6a58d551dd619cc76b86cd1df6157c2ad848a8d1b1a340b1816902ba33d42708ca88d1b01140f280d316660a2404c809d08da07422b8c5711e351a0634c80cf1d96095c05686b70d022f6c6c4868d197a0dfc681815d1eaa3632346c20b054a0dd471046818d32033c35b80b71d960a9405683c303b21a340aa868106fe05fc6788f550e0507d633986790cf61b346ea866f0dae0e340fa4703816e02c467b8e268d03055434081d9016e02c41528f770e0605047c48cf780d20e3472b470382aa32a407487028d0302c415286811f3a0e3458ecdd50ce51c0e38180b71eb51a3605b868d00860dfc67b816902ba2c746a88d531f8a0a2473e81cd1f5a352c01a8d55016e02c415285e91dde01927d6c32d099e04ec01382350aa63eb27e2c20b1f4617a46aa4cf78d1a0dfc67b8f551ed6355273ec32d1cf933de1bf80b719e31a6c6a8468d83b202dc02982a500ea3ddc67b816302d2057467a8ca909c633c4240868c99ef33dc7aac0b701620a942f48f5b1ddf19cc777867a8d6f017c6ae46998d320554765820b04ae02b41ba8571018e1adc5ed8d891e7e32f4021837f02fe340c6c581db0a3a1aac7ad82890cf202643378f548d6f1a642b88ecb078601140aa86b706fe05fc6da8289013a112c0638f6b1aa235546a985e90a3a3d6c7b6849e9b6b031c6da46b7818e07940aa820b0d6e1aaa7c4ccf502f232a27bbc23b19e515c60aa8ecb04160a9412b805f17b635740be8173197a340c599804500663e7407282890ce619d404c8f1f1d8206b42b846999d96095c05683751e361a645958bdb1e7e32f41bf8d0302ba076c7bb81ad039a3e2279fc20b054a38860b18f9d0ce63b5c78f823904d6355e18683608d333c6c76580ad0786011434c481d80120ffa34cc1d9018e1a641bf8d5716fa35540ae832d1eee06b40e6881d00c63cfc01a864f1db238826abc37f03b2031c1058053054a01d47e2815d1aa217a47d18289013a112c7bd84810906353c7c28d569f8b07645998289013202740d685191f13031c1968f5b103b031c33c866f03e20e341aa8f3f103a187c32746998d3233de11d8cf68d33076406381e504160a9403a8f8902c605a40ae8cf51952016434c84e30e2e157c6784f898d6e2cca78dc0ad00be3f046ae4e65854e156c2f28e651f5d3b2e34f8d6295af120c56b4dfb8ab62b5e0a98dfa874700f402b80c704160a941d1841915ae0a2404c809d08de1284765885d0996169c2a08cce9d970764105838d1d963c647118efa874700f402b81e507460a2404c81cd013a3c6c23986450766207278dc3db07ce0fa4667813b1d73009c11a4ccf8236308e112802c8747031c7d183a31c1d226626081128deb1a7c02f81e5007a1bd420c86b715ad1bd601e805f018e07640f2869f0416014c15280750dea1a447a88eb88deb015c02f80ad0d321bd40b28e0f1c22120420d8e0c8deb017c05680570d3206bc01e869f041607940ec86b70de9217642e82d711311bd606382a504ce3e8c365866f1c1e124c0f943c380be1a7c05683c30162) (ReplayFast.packedGroup 6 0x2ebc0d78be68d4f06b467882590d03305c5e380eb866a3e0206bc2531bb501860308ddb04a6017a030c69f00be035c0758d8500c20764156868117e61a9c637803100c619cc76b8efb0cae36ec2b184e71b612fce64c868180c20af41568d8d01a20af434086a680c32fcc6ce825306ea0b3c6458da9072201826cecbf31933094c15e82ad073e37543398f3c983b0af41c54bf39b3a0ab47ad867304163c7c133828904d60d5c33c866f183a36a45f98c9919c52fce15e80d1008602640d68bf303e130767ad8673055a082c78f826b06ae30726cec2bd055a36361cf8e5681d703ac02f8d8584a636026aac03108a6018c6a9cf450105353e02480ed065a34360b7813486f70dec6454cf798aa37d46544cf1874a32560b981fe81d7017c34f80d7192a03aa66ac5af0b4d3266105807500a6039c01981af00c619cc7db8667033612bc2854c95855a082c1ad8f4704d52b5e1058c8b0d8e0dee6fa8ce281d7094c70140d78d3e017c075819d055a082c1bd80d701a2036c5cc8be70362076456b8bc7181e0dfc60e8baf06ae039c7a04ad783b20af4156820b01d23d041ab8ad699070af456bcad7181d0dee1bd8c8299272f1c60786cb87320dfc60e8baf06ae09ac3658edb0c7a0f0c5f34c8384a6303a0c8c3990ae206b40c88f8a98f306b41024c258a6a13720bdc1ad036607fc0bd8ce2983b0af456bc3990715214e2d585d30b491bd615e80b48dbf106470746a783b2077c686468b87163c7407b83728ae30e7c15e82ad0416077c074848f9b723d021bdc2bd0df503ae34f82ad041601d4029805f01d6035c06880db01be2f6c60b8be717322b5c60f835b03621a9c7a0826b0ae207cc0028efd0cfe1a2c247808281d7017c075819d97b609646c040eb8d3e0ab4105805f0dbe0dec56b86f504aa305c1ad86b104d603ac3658edb0a16067237ac1b104aa2f9a1bdc20b02d60dec60b8df51ea62ebc3638bc686f73d0c156820b06b61ac413580e30d923c6478e86f482d701e4156820b035a06cc4298c171f160d6c13586c90d963b943708eaf06f62f1c0b581fe90a7214c156820b06b609ac36486cb1e321b8437a8e5b074a0dec67146f584b23eec33646df8d3e0ab4105807500a6017c36f86f515ae31e460b835b1ea609ac5e38efd00b21a2c27380b5183a0afc2448c2498f31a7c02f8853055a082c1ad8f5304d61b2478c8c7904b23bec2738e2298f309646a046f58dbe1a7c156820b00be1bd460b8b9906b61ac47a9826b01ce2f1c3658baf02d61b840e3837b03fd1bd636f869f04161bd464886b11ea6038c78e8c548deb1bec02f82590dbe1a7c37a81c716ff380c10586b101ce338a429c2591c051c0e1788f248dbf1b7c34f82ad04161bec60b835b04d61b247728eaf0d022f1a37dc05701691b7e0d6869f055a082c02f82bf0dea1b7c60b8b9917ce0d6c38181af04d60a745d786c906e2169477288531d5e2f1c0b78c0e8dbf2b5c15f82ad041601d402986df0df6324464c835b04d63bf434584890832324a36fc2bf055a082c02986fb0dbe325237dc1ad0df52b5e0f081d91b5d21767728eae8e0706b4792809917ce010c0d78bae8deb017c37a82048df70b9479246f585ce0e946458f25181d1b7e03a8c9119320d6c0f084831da11a7e34f805e8dbb14a42a646ab817200c4031469f84a6372a1bdc38d074a0dec3638fba8d37197c32c468180b202d22e2c5150c9d15c61ad82af1f6e3c7c20f801304d5124632e864e883f0d6c0f0819887471b2478a806686bb0af47d5423b89ee12cc10e41f5876a0ffa02fc35d1bd60d7402f8dda80c300c40d88060839b0a9c2ad85e50b9102b629a85a680bf0d746c0857104160a9c056828b04ce3d4434280bd00ea014c1ae805f03b206c436f86910d3e021c01c8c0f1c0e107c70784911f4502b61ae8d8106ba322c02f857106ba02b40e68c0f03ea05540b1815d0d02338a0fac1d904763dac0638d41074602c40698e0f03ea3d6a1d1c043018e082c15383a31c1e0e742e2809d08d611bc703803500c619cc76b8eff1df517165b1820b00ea0a9c0298289053e099c7d186fb1dfa1a2c2e28dd28747010c06386ab051202640d683a309c238421d1c51d1eb63c5c0f941f5818e01d4153805303e908ee11d8ce2839b017c0ec80c70ae20a9c1ae80cd039a055437a83a30d033d3c6a043a3841601d40af8e110836108c7118e0d1d92383a0e6c05f0ae20d7434d83a30d360d742b8805f0d020a2479281cd007a033404e82a703b203a405680c700ea014c7668b63019a015c05a82cb1c2a120c7768e0e8d3703341ae86f4874703341d1816d1a811a060ec82a704163784133435d815a0d743408dc31af2375c64186dd1b3e076405d825718021c0c018869b19b60dfc56b8d308d371c0c34d46dd9bae320c1cd8257180202e40188df9055a01943398ed71baa3bec05980b11bf51a7e01880b91e091a6e0d980e7006202e410582ad16fe018a340c35d015a15c4153869f018e1a046b78c6704160a2c13386c91e2a1a6c65e837f1a06095c5ed803102ba018a34dc0c7036a00dc36e468190ba1a6c63c868102c6057466a837f1a4d1a0601881b103b2031c1ba806100c619cc33a8fb71d821a0466a837f1a4e03a437f8e3103311a0607386808d370a9c105869b00621b7a34dc23b1886)) (q (ReplayFast.packedGroup 6 0x396a63dc0e51c2a395c63f8c7b18be0aac241807303be396a72bc0e500ea0a9472b81df0296396c72f86791cd62e6c2418b9e9cd700cc0314e57854a2e3c6348c6b0066018c2f384830ce61b142e58c678b1216347338c669c2b385472b8e2717a62f84152828b0bce3b9c132820b04922f4272dc0511d99395e01b80e517fe395c5ee4e1598ee385272bc1b303be0a2c0cc8fb9010138567138d911ae23854155828b04163e747bf82649c2b3594206824498ef00dc07280630ce619ec33e8f1f1dba1b5c356814b0152077c6ba824918ed35d67088d750516082c1324e118bce3b1c16f844b089e0a2c7348d6e98ef35a4763844b089e39a46b14c039c2a31dc5ea8b9518062f046038bf900e606cc07381df00a2120c1588ed298ef00cc03186731f6e384463b8d6b1a4206cc07381df0331389e07281b30d53077c73586a90331384602e8e211a663844712c3bd1c4701340164e218d8a3b7478f80e5029602a405581df1afe388413585cf0416155c1228d5e9c4316242c68e671af138565d48ca319ba30e46708cd3196e013c038803109060ac40ef8eb09c2331446518d2f1a0206cc6aa4e0d891215642034e038bce0b826fdc36905860e2a6fcc3691d0137de03f84589beb034404e41c9875e07243274df38a32025c0eb4df183ca14826f5c5290a9537a617883b29bc7048c1974de186920cba6edc12b068e0cba09fc0ef034904e609f801b0271375e1f484dc9bab134c30b84dc9ba716ac3274dd181a612a26e1c07100ea0a426e0c5b30c0136ee069809c9b730c2418f4db780e201d460b4db58cca0bfc2fc4db187da36be25984d69b3f13b431a4d9d80de06326c6c4b309a9361613a83729b0715fc3194d818a6a16826aec53709b935261e884d29a8313cc2924cf787da39e2678c06f085d33a603980770e19338e33282ff0765331e332864e99331314649c6050c6932463018548990b14e46f847dd97e61f7217dc2e905f5320e2ec80b498df13ac31a4c1785ae0a3a607c2750b452fce03980770a1d2f9e2818ea096ff084c1404b1d80ee01c458e4b6f80ee01d456b4b2b85e20eb258ec49508ad2b5e295859490bb04c426a470d895a1442381c0530dda3bc475f8ef5001e3eba36fc077090e1b32365c0cf01691b1e1ad83808d83037410246b1818a02e40618c848d4f0ee434fc4070d333e7c032468b81ba02d2340c0350ce3030c03246398a7616822fac0bd08a200e404245719f3e018a247c03d0135122e2de847a88d3078c19a814886670ab41058f9d0ce63b5c78f866d04d60ccc19a83608793030c156820b0c710f1e79184e103190f0e156820b1e0902b62d680ac87470e7c103437f8a863e0a1bdcefb0c560cfa16ec5650c390a762a2861c8323145c3274171857a0c120b5c3c9078e1872075c4690321035e03a82af1e99018603a82af06b63b4202fc05f00c2035a052cec31f5d018603080a3014a02dc34f805f02d6030406280b901d62cac6ae8d8918ce05c465e8043038e0a741ce8191040905c601982dd057a0e7c0b842dd9b0606746818d81074a0f0a0cec33501ca19b4350814881d701840b580b90182029405b869f00be03ac637819d05ba3244645839f06fe05f462a81ff035a15c216ec20b06b609ac3648ee51d5e1b1c62a419d9886039c0ce8c91073e0af40198170833b082c1ad86b104d606b43648ee51d5e33dc678837a81d701840b580c100be03ac0b682531b5105b614d8f2a81d701840b5869f00be03ac06080a502da331c6d48033057a0e640b8cb1d00cd05b61298ce3057a02941cf80e70416028c0b681ad091d05b61cf80b7040903ae030816b01821a7c10580a501d636bc663835b006605b2075c06102d6029434f805f01d6338c01981711c0506461d4864e81d702dc1d283c3014a03ac073803302e23524051869882e3082c1ad816d874609aa075cce901d632a20b5c05f033a018405b869f00be05ac0b8816d04aa2e6405d8be7181e0dfc0c88bc682f712cc269416d82e205b460780b707320dfc5e382dd17ce032460f80e9057a0e6410580a30be905b60bd80ed02da3c8a0bdc0b7014a05ec12c80a31b520324707825900860e7414e8671057a082c6a080e91cd61b241338289060a197424546718742122e5b1864e853b0a747e7417b838e1a020b8c20b014a02dc24581711f162e6405d8be70ae2324a0b8c25902e2322c05d8da882e3096405b839f02f605c4103417b873e02dc645817b0ae23502245c671175e303c05b80a50146122c5f380c9183e039c10582bd07321b2c5e385f59cd6029c05280b70d921c341338289060a178c2fa8fcc8917303c073848b178e082c64183570d8209aa338c0b70d16096405280b71b520324707803d04161a9c364867104cd1a9e78c8e251df51a2e34081ad0ae20e7c15e82590d163502340c39f040905ae353816b0d3e0184052805f0dbe303c1bf86808dbf0964701820b014a0d6c13586c91e32029477d8da901921b7c71146a782d6017c34f80610d4e095460746a7814a0964363868082d71a7c02f8061016e02940b58b7f0d3e082c02f8061016e02940b58259182e2dbc5d746818416305c5e3835b1d5e3cd4135416b8d4e3d943538c0f035a05ac3408e5b0e062b5c648468184161a046458f250512099c3648e0310ba3502353c6a704b2) (ReplayFast.packedGroup 6 0x35ec2c683c8822302e402780710222072c341867f1dca052c0728cc1196a32f415886de83971b040d680b90062104404180630ce63b740a580e51976114465e4111997e36246b88d9101ca0ac40e5403b806202e434640178c36060c0b984e900ba1a14199839b06ce195c0be818102aa186437e801700e6077c074814b0d461a9416c86cb054600ec0888339039a11940618e5b090e0a7c67d446580ba1b2c15e82a30666195c6708cd319ba121c2c686c1189a024c2e585e3095107360aa814b1cbe19e401981cc8673031423f8e5a839b055403341cb890e396a088c03b0c32186c0c1817309d20e6c32b805d0d0a0ccc00b86fd03be03a40aa814b0d3a3b540cd86f502fa06041b382d90396135436582bd1cbe19e476086150caa08140d6864f08e204440198f0a8223336c67680c31dd500ee1cd861b030605cc32b84e900ba1a141998619002e1bf40ef80e902aa052c34e8ed503361bd40be818106ce0b640e584d50d461a947608ee502222ebc61081cb0c2a195410281ad0c9e11c401d8c18833731e40cd411180ba1b2c15e82c7054603a40ef807300a20ccc32b8181060e14240888bef17f2301c19c858d090e15842e7411180ba1b2c16382a306660e6c32b817d030606042328ef5019604445fa8bff185616340e68c288223017436582a303960ccc32b81550c2a1b0462681ad008e0e2432a81110c9d119632b848708fe0a7c6154111814e032c0888c1b184e2ec401dc03b11310446601846f003a006c01784a90636178c18e8111174e2edc2c685ca86670b0c05a42d982aa03a40ef814b0d461a9434e8efd1dca01cc0288657040a06b4354835707160a8c16382bd08ca0ccc2c58b9f17222e4c10586f51732163424382670b960b6477a46f59cce39a4358c5af0b45162e07481df0296397c33c80730186396c2c580350066312c61f84871c9e310a2c5c0c300c511960a5869d1d8230e46438b950066044c2608c811ec2104435843b78cf2018a199c14b1cbe19e41998b9f1736032c63f43338d6239ac70a40178dfa0e6c30d818302e61a14274805d02fa060400b82c70169005e00b836506ce195c02e815506661bd4385433380ba0e24365401780a20d9c32b83fd02aa18541c582a3058e0af41618655040a06b474c870b0396193c2388333076e051c6b58d5f196e35f46bb8d7900ea082c0728033002d0ede0288ba317b62f4c5ef8bd117b2039403b820b0076005e26083b7002d0cce2328e68828f030c02883331976330465a8cbd196600d41db80750416018c33986df028e199a199c0c301ca00cc2c58f9d0cea3b041998d6d022613046b94333818603942c58f9d0ce600cc028807504160ccc1dd86671b1e0edc6c3458b8066359c6b084c1189e018a1ddc07500660394028858b0b1a358c6c58f9d041619cc33a86671d82044c26084bd07751c2e62f8c6118622e3c6358c5d18ce0cca1b3c0fb06ce06aa37ec61b030605cc34284e900ba05f437e870b177a1bd46284bbd8d0a186c0c1817309d201740c0815507361b2c15e8bc11a6a00cc5de80c51a661b040d681bf1a02039c62680471a5e13040338c4f9e52044a626c1cb0c2a373c601c46f013a16dc254429f839618540228655053e193c2378dba977b05cc0c0861b030613a402e86cb057a2f0401986571a720b0c69082c71a2a0a8c0aa8b8c8397072c1024b8d80c619cc76b8efb0ab634da385cca3185e0af436546fd8736186c0c181730d0a13a402e817d0302055405a82a3058e0b0c37e8c9f185e32845d080c3040a195c658861503961c1c6e780351db2329a383c0630ce63b5c77d855b195d1bf60b9861b030613a402e8685016a0b0c16382a30736195c0c0815506ea1bf432a82051d321c1c07d81aa8e0f0c1c3858c030e0d1c2e5c68c4f06f63132383c1ad0c3613a430a81cb0c9e1c1c6958bbf19fe00cc73580e70cea3b0408984c11a4a11c61de804708e202742dd83fa8e0f0c1c383803306f633f468f80e71cd619d4760811309823b6468c437b9f3a19cc76b837a8e0f186c274861917962f3c5de820b0e0e2f242f384830e1616242c68e67178d1c2e30a861b0b961c2c77e8267051239740228327013a16e411a47078e0e2f3a601c61b09d2186430a80cb01862f2c5e78bc9177e2e345de81cb0c9e1c1e2378e690b522f1c20684110b1a2f345e2855b09822a6a37ec61b030605cc27486c980ba0e2405a46858c36060c0b984e902fa06040aa839b016202dc06e80cf01b60e2c32b835706ca0d9c18c8317180631ec3428c2f189e2e3462b8c5b054a39ac2f384830ce61b142e585890b1a399c62a468599ae00dc3428d291792341414581b30e0d1a1602e8269177e33fc0d98d551c4a3492134c037054a0a2c37e82690d923d4478a868500c602040d98bb88dfb0a2c2c48e670dfa2f3c2c68bc68dfb00dc03186751e121bf4040844f0366340a66bcca117420a94145803100c619cc78f82650416092464f4c7b98f638540388cd919ae32fc67d82a50516077c074814b1cb61a742438efd1cae33ca66cc07119f232d466c81df01d20aac63f4cf980e20a941458cf9174600c403186730cf619f478f86d70d5a35d41248cb299f3077c074814b1cb61a74241847f1dfa33e472bc2690b12399a70acc37189630c46228075054a077c0748c7f8906)))) (q (q (q (ReplayFast.packedGroup 6 0x12b4261469f802a001c34f4c818b66137263fc2f90765317e02c805718bd31ee02e8057085931e67b182de98ef196c7474c6b80ba016425984e898d316bc2f04c679826057c5e14c5f98ba317c5d5805900ae31860ab8bc298bf016462e805717c9317662e815d02c6329262eccc502b2342a62dcddf047d315e00c80230b7216f411a4c5380ba016c2eb857498a30e141d8473d886a115a38dc73d0e35313e02e805900ae34fc606815d1b4d313602e805b185714cc2b94c29854e1c5a334c6691f5d309e15a8fae983b04ec09a851709a5301e77186f698070efc2204c018132392404e471983be1c621e6c4b9079a18722ffc2ad047d133e02583fb099e10b22fdc5fb0c8a17fa5ffc1e3029d2fe65fc861c97fb07941c94bf98b321d061e684428e3f1c7c3a0880b0216237a3a0c105021a21c238fc82d115a041c4c3471b8e361c9c086871e8e7b2fe439e810b0e812fe608381050ecd2fd6422857b10852fbe03f81ba97c3189c3184bdf8a5615225eec60509892f6e2bf8bd98a96180c31944bf8c1212fc2a64bd5869e198a5e9c64d03a60744021809c97a314cc26e4bc98a5215225e3c53504de168a5e2c5c30a5a163a5dfc5bd012e0a825dec3df07e200b25dcc01b1f692ede02380a097630fb421540a5814a01925d7cddd191e0a2c6f74bad8c5614b43074ba78a52183a5d1cba318ae11346294ba3889e11446a64b9f892a147a331c663074d2e561e9854897270f4c2614b918a3211e25c7c06f09fe2e36206842a9133331465c81b11875217608583208e17043419047078c5218ca37ec309020a0c8237ac30906411bce32682a08dbf14ac2a546cb89da3262364c4350b1d1af62958263086a1652359c4ad09de042c26246a78c9a074a280c5010cb60d4c729469d891a10b234bc0310d1b12143534685861a11921b0c30d032a0d82341c3770725173e2768e3c8b1706d40d78c688ac315fc318452f89da072a284c49500fe3232238c5010a5d11be28485270c1d1196131835e843f087c110861c887b18741108372887701d415286908793037c25443c3890e0ee42b184068777158c20241a586d206921bdc0db01690d9e15c82950687084c13f433b8c4e18ca19cc57f0a9d0ac62be863284d312cc42e42678a5615320e6c6170ae5072e25684c48337113c2268c3e83030b5c1c84147988e058461741118b5216bc220408981ba033c622407d8676181c1a1407b8062113c041405f809204ea01dc56b0489002e005839b040e02c41c5831106aa005e32d863a8017186430d8181030605f40b984e900ba1a1432b83670666005c37a803b00162f6c5d18bd317c200dc158858d00be051c16382bd17a22f5410580bd05163c04042405f889e11445ee841117b1002e0aa8181030605f40b9861b09d21a141cd865706ce005c30c805d06661bd401d800b03be03a40a5869d1dfa3b540cd805f000e00dc5d38bb7175e0ac42c6811100fa099a02fc1df01d2052c34e8f0900f20174199839b0cae01ec0e58baf17fa3e2c713808906ae098c1c582c700bd072e0ef80e902961a7476081111c4e06cc359411183be03a40a5869d0de63bf40388ba7176e0ac42c684870876396c00a80bd04d62ea41ab8c1c80f70174199807b175e113c2288bb108222eb203dc0e903be01c471381b306ae0e2c15182c7057a01ec5fc8bfd017a10cc72d407b82961a747848efd00e201ec0408e5b051610cc600407b80f602f46008bef086a082c133400b80ba0ccc5e38bcb17422f3c5df8bb9006e039c0d9800b1792072c0e684510221073604180bd04a62f020e5c6830d2e044c260811188222f12005c4870b1a0ac405f844f010619fc78f86bd087610f400580150dbe065c135403b8c32186c0c1817309d20e6c32b805d0d0a0ccc0be80170dea06040aa8031017200ec08881cd04d2072c1298d3084d302e401886190c3613a432b86f504d234b469384830bce113c0318f6d093509a605c865706720b1c134433985160a9405c8031067232c43838c9e867302e401881b3053e018a134c61b06ce195c274838b06ae09a466b41cd8d0a005c01d861b030605cc274805d039a02d216cc4ad1c8d073605c80310c320e6c32b805d06661bd40b9817d02aa0c1c1ba82a3058e0af40e68d391a2a2e3469041cd82aa0b6436081cd1952349c1bd8d1a85b332ac694837b1a39073605c803102aa06b40e68f710d05073605c803101060204228828b1a4a104469441118c32186c0c1817309d20e6c32b805d06660d9c37a81551a06341c67f858d0d920e2c16382bd19fa0f24680403b802e02e4018861b030605cc2748685073605f40aa81110076072e22780630cea3c2463c8082828f186c0c1817309d2017405a403b807602e401886190736195c02e833306ce1bd465e8d6f1b1e018c339867b0cfa1b5c356814707160d5c18b8c7704a638820a3cd6f056202e415e8e111af104460aa818302fa186c0b984e90d0a005c01d86190736195c02e833306ce1bd41fe8111015208140d686c907160b1c15e8147039632f46c7805f077635e20a3c3fd1ad6051c6b841cb817200c40e581cd198235fc6b4828b1f3a0a7e7a28080839b02e401886190c2a186c2c681cd1abe0f0c72e832705120c6c00d8235082213742dc85b3095107361fe81478822051a0e5cd911aca) (ReplayFast.packedGroup 6 0x68c7394ff79c7a254a7fac52d0b8616427f7c05700ba02bc7f74ff3875e3fc612983b09fdf12a421444f989f231da7f6c3ed1abd3fae7f1836e9fd312cc30e4fe79fc600b40d18e709fcb10d43784fe3862e0c640164fe1870a0eba73bc1d11cee07527efc44908f53a3632f83851d1a0dc47eec2c50cb13f6e32286588ea70db43a9861c9fb318842d984909faf188418b85390c39357e25985171abd3f5628b81250a0a136a7e9c1fb07613d067a084dc9ed33da418f4e258b7238927e8c5b91c913f3e0c785109f9b182c18f4d9180fe36427a2c2d71e893f2624a807f08ad3f1e16b85ec9f8b13ac65c4fbf8b7213727ddcdb914093ee66dc8a1a9f6b07bc2904e7186e639c41b74fad820232e27c4c61906d90c8e1918f890a993e9e08086f4997332e431a4fa38c4e31ba7cec105036d3e5e26c8f8b87a2099a7c4c3d1020213627c1c4fb11253e0637a8e3d020213ac26a4f7f809a012426c4f7b8dbe27aa690c5b71a413c7e78f83909d4f14647534f778b9e255a7b8ce3d12ad3db61e98c869ed736e44ff4f69860e0db264cc10b19313d961e984c69ec7009c1404f6189da28027afc1cb15653d6630c856c925b1fec4964f5593e627ac3fd89ec9ea70c043004f518c6a38f47a7c62712b13d36276899e9e970bfc1d64f3d8cca3cf27a3c2cf1e8b07b41cb4f439e9618027a0c6191ce53cfe6dc8a089e7b0bfc3ed4f3b860202d279ace3d114d3cc671e89589e5b0c047d34f2b894217da794c62b1e593c9637a89e49e3f0b3c2fd4f1d8982099a330c6610c753c6e2768f179c7a253a785c4ed1c7a240a782c5c10ad93c063a985729acb35941404eff80fe0a4277dc04501353bbe37a8a0897c315ec5f04eed859e0e52773c10d0d953b8e3fd89ae9da70434768cca7098d3b3e1e284429d9b170475e4ecb83da07a44414d6b9ad62332764c02908913b1e5618e3d140135262758d489d7700a400f813a9d6338f45064eaf9c7a2862742c48d0bdd39fe25c802c9cfb15fc3834e57821a3cca729c2c51ca51d5e3ab85949acb0ae46b24e53850e00ac2244e45897600b2713c627056138961f48bd09c4303d40d34e1591e213b4708ce3d1185380e4c584ed1bbf38f44ad4dc389da35826d3ccb90c6536961e684489b2307b40dd4d8f8a5215e42a44d8b8a52083e184820e9b130a5412d4d87805a0c646c0c4bb0c3935fe0f685209afb032c7bd4d7b9c7a22f26bcc10d0de935de08684c49aeb24040868aa49a430be4690447d87ee11f26b9c60b0e1535c608683249adf189c31a4d6d89da15826b5c1eb10b535a620685749acf07b40db4d65858a17e26b1c06f030d35560f68a6299bb0bd43004ccf898a329e306832098ff13b42778834978f07b42924b3389e618da58ec22f199d035e0f080d680c307840304069818a01a21acc07506b11fee2bd833a8fdf032c70146c7855e1b1a0cec1e303391c4624187108747036c1d1411381ce044a335c0530cd50eee24483ba8fcf02fc59946a9857a0dea074c0e90d511f6e2da8fbe8f8702fc6aa4709818e1c2201bc03719b91f0628c8ca68f7f199463f47b78b622f1a3d4c5791bd500ee164803a8f430c441b644718b5a36021a8c35108e10e76021839c8ea7166c742436385823912147c3630b560a3c2d887528eb7011411a425984b217ea3acc5630cd11d5e304851082f713dc0bd45bb80e601d47984363851e01c403a85bb05220d8a2ddc28f00e201d414885ba8eab0b1405a47539b861d6a2ddc5bb0eb616cc5b787568b7716ec2db8b6f0fe50d8e3fd85b70eb10a3e1478363163a01c403a87e70b620a443aa474f82020c92147c363051e01dc03a8b6f0b2a18243a78e470fb51d3e2dd8e470ea50a3e03b80750b2601dc0388075051e179c22b43638c8a01dc038807506c616b42dd85b30b721f043e1874f0b2616542e0860b0cb20a3c1ba82d70f5211943d043639ac6191403880750f7e16f42da85af0eae1fcc3f7828f05ae1edc039807700ea164c2ca85c10c1619641b183850f45358e6e18d650b6216f46b14d658e9e16bc5b787589ac72dbc3e047a1870a1e826b0c57f0c6d357e27b84d29a9b18642b941118222168a69cc0c30cd134de188836e8d3f0b142ce85e08cd31a7c33445ff841617fa699c049027934c61728234946b15fc2be8a349a5f0f4c1334869912221a41e988769a5b14cc2b64a7b953e0f4c53d4d2b81fa06aa247c0cd091d34a630e83c11a4f14fc0164d2589da18c2690c6650bf9347e10c8e7e9a3b0da475b4d1b81ea3c8a68cc5af0a8210fc2d04d1584220912683c1f90cbe0eba682c3090c1d1cb639684ed002e1ce2613c563184d31a605985b518d1340e28a84d89a0306fc04d4cff89d618da21dc1db19fd09961328f51087507360e684e899ff031c72d4cfd83b633ee072814a99f30b5c1cb4ce183c632ca66ec1b519b919ae03a820b0cd5337605d8082822700dc0d9811299b7017402d857299b30cd437f4cd784c638c2669c0c3054e33063668e5b0ce600140314cbf84161c5a65ec2ad1df532ee2db864e983f008400c86250c4604ea5cdcc1f08a22e6a65cc607064132de30b84e8996b1894724471380e61c4a659c2b31f1932c637a879c995714546c64ca1815e3282654cd3d02ba3692653c5bd012e11f2650c183040d327e0ef8ece990f)) (q (ReplayFast.packedGroup 6 0x170432c865d1d3a2aea1eacd37031e0f542cace9d15710f563d08d1f06223fe42ca86df0af20f522cac7a10a23097471643d594be14442068f0085a3189400b82d112920f544a590471a5e249a1eac01705a20c4480582d1002e252449b85950eba0e24188904117be249c1e883d5128e170c81d818f0e1a10c481945958af2251c1eac40d0eba0c4432b856d0b2a14fc7f342d1802e0dd418883d505a21b7a2cac32f095709242ba43d594c20e4c0f78e7b11350b461ba83110c4a14ac255892d07220e4c4e482d103de165481a848712d6411c6978267052224bc3e283d50e263a724b5c89d12d6378a4e4c31104ba0dcc0c786251a5e3a74497496b86922272497cabb208e29b2496ca63208e34bc52044ab8af212aa288c7bd14be143e206856d0a7e14f4258c22f005912ae1ba81810c4a0c446d283891ff229343de8a5f081a12ac0c7870d086a290481983eb07b6308a255c3110c4a10f41b986171a3e15ca03ec01704c2144403e84ab0cbe0e1432c84b10cbe1e144f78f7b05de143a258cdb9096215fc36f898a8963197c3b382ef131912ae25584b113de3d547bd8ead0a1f15fc4f844b18c523ca46dc8633131215fc756898c89570dd41c484ab13de291c258892e895714ac287890512220c24314892d1c7a183c27584ab067e05047d8450f85aa12c44a88f551d3638e4133883d09d60f440378b8c89633ca40c08391059e36e43b38989131a175c75185fa85ab25ac6dc89c880fb01f4132c385203d01f6288831100fa1e8468f82650f42097431282d5139227bc4f38ad7086a275c28c904700f227c216ac62905aa3ca454d86331d5a15fc55042d58c521e8412e8f290c6640d42bf85c10cb219746b48a9c80fb0c4403e8265922218a473d8e4b102d03a6152826480fb0dd418880e900fa38f42798e7b10e903a64e4839303de39ec41e407d86220dd481b862506ae18a47268b6f00fa12ac30684b120a210f419f833d07220e4c0c782a7087610dc287407d8a5618a4307830f16de39340d687fb20a20e441c982d503ce143428580e9086e30a403e50519cf6215a81bc9e71c7a13cc73d886c8a23005c2888e41931e36e44f94511950e2a8c288865f070a19643d085c1206d144618886251266292428884ab1c820dd43d0875304ba196432e8e2d15493906524839303de39ec43c4511949224cc55183110c4a39cc0c78e410a2229ac28c8079154a411e32e9046a03f1e84109901ea09f38f44aa47d38cba1f4c36f85b51c7a15ec4e7904d8bae3caa3e9c7d31a5e38f44e8504b8602129c2fd427789da09dc2bf8d250dbe18a44e85049959634bc53850478b6a3922177c5d905de41167e980b49f773eec4d05011a00e34bc8088978a00f401c4c25043831e074275cc0491d71149624a8524a08313bc7b6503f9b7227f281ec4ef0216333a81dc373206f097481a407988620b5c14980791c5a099c2c683d1206e3f1a60bc079182d40e61e8854c887b10f47384fe7825a14f47f35037891a11d281ac52b0b2140ce28c8f87206602d21f3c3e71fa940ce0478474a06310d475e502f9d3220b2816ce99106140ae08586f4a0530d2c2ae502783a2074c812c0430275408e1e4842ca04313b431b501f870a1e8480a828084c308c41304887910e18a4502501b84823d5a80ac2c50d35404e7268876a0130b5c804500b9cf6207a7a0c2d7072238b41ba825d0f413c6e25c861c910f18d42788e7b110d3c1625c8409079d39ee1a48de2992713bc7da49f59c7a27ea4e3c34b074d264602381d484c3005c130483f849215ca3ebc2b906d91f4e71e89c684ef38f44e9426184c209dc4cd89911fda260c2768ff684ef3fb413087d3131e12b44db82771c8e26023e9c27704c23fb441f87d713ea324c1c289770ece3a343e9898d092a147c2798e89104d27d64c5877312fa13b474687d3173e26d23ebc83f1fda27d43eb8c9385b23c6a5e2ce3d12b91f5e4bb8767120a25ac21a87d7131a125416b8bc50bda3c144c44a8d8a6640523ebc43520261f5a4facfed1c0520fe7f6883f13091f4e1c2865f0fa520fe25689a11c8e25e23ebc5b31ce63d0418b831917791f4e5468fd884c309dc41f82611ed51826206842c84c309842568fb91c8e163e6dc89e4895f09042b943d9831e3a72130cfed0a8e2a4455187d312661f5c53584350b1e115422b803913ea182425784b10b2a0f641308e7a93eb391c551458f891a125455285b30cba17dc2e085d70b1e14b454f483fa01627d480d84ed192638f426184c507a2042c41f86350c4e27e429984ff081a15cc80ec24b0855406e7f68db913cd27d66dc89f4a02f13c464c500b84ee402c80b901989da38e280bcfbb095a391c8085015881a15b2808cdb913b5403e0c7850ca0173fb48059011201d404e0c7850ea023391c306831e9e0b14cc2068f04a01f36e44f7500d8a663d5a805cfed1b72275a804c1ef072d401e6dc89e89d130d346834a8d83823a22540c1d103aa033c04e4a65895a39023abca6515022a3421a87569abb18d430284c287ef10d422a42778b720fa46ae8e1f07ee09dc26e86190caa0db2802c6290c4e27b223ec5190b72024c23e43f78a3216e400f809307ee3f7a801caad095a2a42800c05700b6096a7ffc05b1a3e3ff67f1836c9ff70374753427796fe02cc13b8fe69ff3) (ReplayFast.packedGroup 6 0x16fe32f83850c9e1a6c177823b0b7d1d5e03c84b1060e186c3ab87cb8a2e0c8e29583228eaf12c403c8e990622185400b890f12ea20d44cd81ef07260dd41cb82d71372411c32e89810cb210d476644b180f212cc3e584b08b2b187429fc53d1a4d12be29f84ae89631d5c27584b10b2a3fe403c86230a2e1e243b784b31b1a134c0978d290ff6267a3c4c51709d609a23abc079096216542b0904e87c30f8426c44b18b2a005c4d28595002e01e456581310a2e12c22cac7570f1224d4279859500f236e474c88468eaf24d42ca80790a2e13ac192826702021d5a49ac0790a2e16543c48fad07b124b64188e991315221e726895a8b2b01e431185950f12163c44384f3125a40b403c492d8a56221c27580790a2e12cc81c84d2910f01e43c4858f1d32221c71e89259f6a2082443ce99104639344a647d38cca3d2a3e5c5170f651e2603c87890c46165625985948f1301e42598e990a2e188c00b858f0f1212cc3d9c325063e0404305903909b11e264878975106a07bc1c98375072e1d4c16b86590cba26e23abc3d109b516561c287530d35163e03c85618262143e28b83d8896312cc7cb43d989ee36321eac22f044a18941688e3b07821362168c225096109961a68ce280fb12e429e861c80f301e413082d100fa2a24132899d1b722802132c2650622098455f8939149e39ec44184f107b10b4603e807904c20b44746818f07aa367c3148e9d13ed0f56130807905a20e1403e89eb1c9a3a2443842d180fa01e413082d109da0f5471e891487ab01f4130807905a20f542768e3d12ae27dc31a8c870d66189c1e88843171e282a1eac4ed04c23ac4276826107aa0f6671e83110c4a27dc739818f14ca27748238f41141d0f5613084ed072b38f44e642d185a2261c6dc89ea85a30c444f58e4d1cf621c203ec079002e098454c8261002e01f44d682779b72284203ec26504c2005c5618a5b15660b441888375072607bc73d889280f301e403e8277070a1a6c1328fbb0cbe0f5428782ef0ede36e43c6427784ee01f403c839507b224ec48389350a5612b448986291a090f6603c839504ee01f41ec8fbb0b1e25543fd8629133e18cc756857f13450f661ca80791f7601e403e8277072a0f6480883750302143c2da858f0ff615822c7c3251e3a38e22b0c76f12d6267a287ca071b72268a1ecc96d1b72272a1cac079072a244c03e8079072a24d4188862504ee39f449e9047124a3db42788e7b10310e561888ff904ee01f403c83d91a6e063c1ca850f1d3a2aa2287c52b0f4209742c885c10cb219747168aab05a312b4168439586223fe41ca43d986220e544438375062218940c083d9208e1584278850e8ac334bc71e89da8a1f34bc73d886487b3281c314863509e239ec44443958f66272c31486330af615fc5288a530bae143a13bc07d00f21f2c13b865f070a1a6c177839484ef01e48038079125201f431282771a6e1e840c7825d0eae411c1cac9e91cfa2a3a13bca4313d20e241ba87cb1e5206045458a8f0bae3a8c78f407d80f2005c556900300fa005c13b82d1a01e34da03ec079002e01f413bcf3f134901f603c80171522005c1c28a550c4a0dd449f90490302411c566407980fa0b4403c827720323c2a13bc07d00f213b4168839507b209dc71c84ed0ac213b464383d317c238f44ad8f311e2e3ab45e2892d0a4115865f089951d5a35844cc43d9872a01f403c82d11d1a1a6c0c783d91b723a7432f89fb0f121b7c177857f13f90f66746818f1d3a197c3b5899705de26641eac57f0dbd09de27683d51b722f8413b8ead139d0f5616884ed129a18a42b08bc51d5a2f844b8439580fa01e427682d106ea0f541ec8e3909da2f8464383d31c7a256c4a78f31072a2f1432e85b520990e5616b892d07290f6603e807909da0e141ec82771b721f4c4e843d980fa0b4403c84ed070a0f541ec8bc50b1e3db44b4458f870a2534314876309da16d4318857b12d63cc21ecc94d0c5235b21eace391fed01e603e82d1002e0f5403c890f129224dc29584ad0d66207c48e8d050c56251c756894b09fe1034037842b07a22f7c1ec8fe5124d0f663ae83eb07b63f8c7ff859506d901e61ea801700fa0b444ec8a9b148e24bc697807907b236e413383d10b1e1e744e485b5094219747538e5887b326e44c090470c2a0f641b74079895a34bc2c7851900f124b628c84ad03ca24b203cc0790a152a6e03e89d9095a403c7464a47802e0b444ba8db913a927d6037842a93b3005c16887c487ab005c03e82d107aa243c6dc891c87ab005c03e82d1125e0dd41c2838907aa27242958d2f0b1e16d44ec8db90a9a1e741e88f871d4e02d24ecc65d0ef63cec3ed49c9937236e450e496b8cba175c2fc835d0bed1f167b5899a87ab0f543e2892f9f7226da3e2c4ad0f8a0b5c697839503ca163c28c892d925a131408083d903a124b60f284ad0a3a3a742858fc7031e163460b81d28b1f163c4c047c592ea1ef436f86b31a5e15e44308a4114be01bc27f840d1f0e10b21eac18114990b4613282d109da18946e183d513ea321c71e8eaf07a6411c4f043d59b8613b418886251c7a34bc1ea84ad201e39ca1eac9fd208e2762168c01705a234dc1ea818f1d3a24da389c5c1206916562bc8947081a3c042ba43d585a21e8412e8d37031e005c1ea8595206a))) (q (q (ReplayFast.packedGroup 6 0x2272702c61f0c4a225c08589b2819b034c066842c9b9b37346a383351c09414629d904f8bb6168a824d04f1106414444480172092222a682c52b1a0906463118190a0b70e141d650498afe412282cc53b20af103482ac5db0ad9414e02180a0a0a31dbc7dd504f846220ac6dc8840a09b0f4422c50498e0e21021f9c51507e6134a823c5db0add0a9606185e905493e0e2bf88f49d13145c7c1403d807a3a226ddc0451b75328e2598d8d09a6012c651503b89da321a758c04b09a534d613a837118cf3ac41b64c639a6a319c6314e018a2e13626e2c2c50d15351632581d09a6b06d46314b259c02157c6e24b01856608f23acc4890eb12bfe05c8064835f06bc59281b515fd06be0d981af1601318e63681af18c521f6105848910f9319e0d98d5a980b319c0b4815d1a892f065e0816902ba34d25e0cbc102be301281bc027026940ce0188080a05f27ec09a4dc3843e09fa686c21f1d01328e0768d0c87730ee424284069753328c6e18ba8a05b013401683e51fb9407e015802906360f02152c2a505c11ade6e483351c01032606486b6a03300fc09d4703957a2a4c2768ad080231c0c20380112023005438b500b8b6636d27a0c5ad1e8131e60618c7900c93ffe1648d149f6701347d982349fef13ac71e4fe788fe126a7f0c0b5094e01b42164fbb8bae412c7dd4fdd809a08d27ddc40d0aea090c05a4fb997c200b408b832e9f5b01bc17b49298256141426b48199252206427688169f2f24cc49f84ef103d24a627984f112513e2606a806f04013e0e71d84d29ef712ec2744f7185f219941d84dd1809a334a22fc45f1ba13db602c8feb01ea00b269cc2a71a7109ee13d826d00f13d5606582df09361ab436c41f5890207d237dc0d90df50ffe24283b907fd3d2e141827f04421682651c16302ba328a7a0c5350b453cfe2e985f89c3f125429147ff8ba6168a3f5ce1f1fdd1fa629d8c0e8f071e6424a87828fcb1ffc24a87c68fc30d340c5476f802e1fac3b787e90fc2389c3f2478d89ee31aa3b7c78d00ba015c79f842d094236e43b7823118d625a279fc0170fd61f847d187e48fc3005c3f5805d00b2336c6268cb70fc213ac6298d610fd1055e0ac815717d53cee186837706793cc660782751f11303e2d88c0e9e530fb45e847ef85561fba363c1e10d8d33f60ab8cfc9dc3197c7f047898cba1e22245c0970915394e2ce8e5288ef0144770447588ee193423a487d8ac621f46134f1f8d7e19e403180071f5d0bde20684ff08590b9e17b82e701693c761c283b105ee3a3278bc5df0cb13c2e2d98f0192d63ab2766c4dd044e2ef2763c659058a0c8c1b88eb181f6069a757c4ad020e1312753c2bf06f53a8e1c380b499cf13fc0c44c1399ce304c0ac8d4498c33f8c0168115034612ec6304e89819a027272cc53707ca13726e1c16302ae2f020bacfe30a2e38ec0ba802c9adb075c0e980ef00bd34a6025813a9a4f00b40d18fea98c3054407f4c5d98ba2f946308baa9a3f12cc6944d0f809a13723f3c0390fcd338e188832e99a70efc0164bcb979633245d9815d195930a6276884c97972fa45e581631a1d2fa60ab815917d1305e60b890e87970f2c2204c23897603fa0bacb6f023a068c07f81d102ea39da60bc96704c626da08dc11b00592f86189831500592e360298cd296df145c71d802d023a1352554c1ab03a92a6e04b8b90948f0c6c30e49fb81e203cc30e41f783ee02d2245c519091527661858309137926c607b84e880c3082c030496d811a0bdc15049698032009402b805d07f610aa49ec409085924d679184e8924b15ec2bf89b08ffb0d1467145f1870a0ec42f886588f130e242ec865889631ea452f43d58af21b7a191c3891fba0db2130c51709a901e6258832304c20f5400b8ac300f21e244ce8a010a2e1f2e2598f8089630c8c13083d5002e3b1a1eac4b10c3601e428b83d509d636342698c6b025e0f747f143d5896201e428b83d50c2a18643e547358a5a16422dfce3d13ed163e279887087ab12c4188807904c20c8c1ea8e9906320c5c183861b0a2e163c7c0832113ee210c08084f31cee18d40c785be8b1f24f47b844b18962098403c86230a2e0f5419184b31d3210f40c7858f1f02210c27986350b7f1814286458f93ee393443d44b180f20f5419182610b1e255c71e84f3205d0f561308323002e01e428b86230fea16fc191801704c20f5452d89ad00f2145c25984b109aa3e9c50844b189d63ed47c143d58646005c130831100f204c47fc85170fea0f52191c73509620c447dd84b10c3601e428b832309d63e2c26947578afe281a191c96909620c4439a904f002e1cd42588311134a186c03c8517060e0c8a39ac4b106320c5c30d80170eae01e428b893509d613542698125025e1ff427983dd0e6a3f8a3fec7fd124924d649a896980f2145c4b484b0926b1d5c2588311002e377c4db475789620c6418b86190c2a186c3ab80790a2e24d44b649c987a211524b6c5170f97197c1c2864f0cb237c41d882bf0be2178417e8cdb01691d5e3ab84b100f21f2c28b89698c361eca3e5c319062e186c3e5893d8a2e24d62758c6b09aa134c097892587ba00b23e5ce99062238f4492894c84cb07e413247578eae01e425883070c361f2a3abc9350ead24ee207856c926b12c418880170ef601e428b861504c2) (ReplayFast.packedGroup 6 0x41c4824801902e20040868812995332a4605419b833633ba603cc0719e611446224c0788a611346214b7b818a301c5bd4e0d876a383253dca7b15a13e465c48b790ac62d0a27ac04d07f5011e02386210c460efc27a4b7b889a3f9a5a2c2b51f212cf659e855b0abe2dea59ecb450ab22cf2841c6870935203640688e1021622ba840c61d06ca169a230c461180541fe0f68ea4a0fb14640e94bd187da2f44326817aa0f7041465c507587da05ea795c65d0b6a3caa6d1c5bd1c91161e018858715fe1ad433e4d3b9b46057469d50558a76415282ec02b00520c6a822c11902a213ec0c44fe18a2e3f627cfc44101593b0627f8d9c9c0b189c4174cfb8bd22cda3f7c7ef131d2ca630f86230c4a26e482e8aa491bf190c3248600917315ec44a4885924a269c2be89aa8fdf0f4c4c04689818a030c5ab45d5877a0fea089c2e72089022e3f7808b02261304344810b0baa13b445c9049110922e63f7808b02261304344810b0baa13b431087fb1105175630f84eb0c42224c2ea8bc9112d1a2627586210c3e189434489ad0baa2f244d946898c4a13ac31084f10d1220b23f7c113011613ac30f862311721fbc43c48b98116059c5b4808b04ae2be23f7c5d5067621ca344c6250c3e20d42ea86838ff620ba213c4f31309044e089834d033b022c5b441138226109c0ce454f9f3e019a27ac46307f50336215842d019a11ac375442782aa022c0378af90066019c33986e709d604040c384e716f210ac21683ff08d6300c5be419d80de022c0ce8af8835f10445ba419d8226040432581d700de13ac0c38e21022606bc0aa808b0202192c0eb819d0982153c310861f11be23e20cec03300ce19e4344808b0c4613d438388b8822701bc0ce815509d60404309906b0d0613a40a881730fde2d84575803300ce19cc33a86e71d820ffc5b18427160a044c5948e051c41109e067845f19f6109a3f7c06f01161fbc0198af88fdf13ac309868309d205cc03787ef15d538160fb864b0c2a190c1918aa88fdf13ac045819d00de1a0c260815500ce19cc37387ee99f719cc37383ff0202081405a8cfb18062d8a67dc64b0c2a190c67d846303aa0c8c75b4cfb8dce0ffc5b147ef96ea10b45bc80dd09520ffc22d8b7c8d0713ac83581e500de055404584e70d06130457c803300ce19cc33d8edd0dae2dd4591841119f62e0c5b986570d522e245ad83930fdd1a0e34180330c4610340aa868300ce19e434484f5200a022c3194cfb83c633ea341c06f01162be22c7c8f3021a2a420cec08b1ea601bc2c7819d09d641d20cec1550c86192417685f9058a0b241658b4d1686096c5b9819d02e62c8a2c7c155011601bc57c803300ce19ec36b84eb1ea6178c08086430c92061c59b8059016a0bb45ad85f90e120b2c5b9408b89d6188430f8625011617542c78fe120e21a0c70250718c42187c3118a9e9fc341c405884eb20d6190c3248fe0a0e313ac2ea858f20e213ac7a99075a0d602d22c7c62120ea163a83cc88d20ef15f4448507589e213b4839857b1105163e3108623151615ec2c78a8895172a2c27988728683056c1a046838d0626b42bc89b8a0e713b42788884a0e3188430f8623153e187c312868318fe2692837c8e7021622d2831c4ed09e2222254fca99154a15e454f46838c42187c702810b113a15e444945d5a0d6188430886230c2610342b6857309d20b24791801b005202d4036842d08563e1c1fd408b8c22022c2ea840d048615ca2eac08b0baa1a0c30f86251366185432183231e2228f2341c6830c4618947a1cf431b7226227a1c4ed1b72267a341c61f0c4627b450b84ed14051756045806f0c86187c311864920c61a0c2bc906f143a27cc7a182ed094217e44f285d51a5e286a837c06f01161a0c2bc86430c3e188c32486251b72263c4dc8f4305da12842fc89810baa34bc4db4bfd8bb217e2341c10109d6188430a86430c3e188c3128a99135a2844086862b11f21a0c1a68a5b064628e41bb906f17fa061a837c3770612050419f46838c3e188450886150c8606340f281f914b60c8c3418a38a0c713ac835857b0afa41bc27680b10c42190c3249062a0df188430a86430c4619243129069130e0bb42fc82c505960db47888a26a0c72b047f0c2ed190617e2045c10101163f8420684eb20d6188405a8f5320d213b48378ac10af6418a837c6210c3e188c836c57d0afe1c0a834c6210c4641a4549c57d0afe2a4a834c6210c46419654b857b15393d4e32186491ea5418e03790629ea7129c7a95063881a41ac321864909ce061c345837b0c022b127f0c4eb00de41ac08086230c2613a421680b520c63f8434580cd20d215fc83288f109da2392834c8df20cb38840d748df8c42188c46f84ed11d9022e03784eb20d6040432586210c3e188c3129065153226b408688f903ee075c83180b50812034c047808b07f610ba832c4eb20d64194834506b8c26016402e84e8a0d313ac834806f0202190c30f864909ce061c345837b03ee1804833861f0c4618948358579154a04344dc506b8c3e188c3128a9f021a26ca834c06f0202184c274842d02a2418c345861f016a3f8406681a7035e419e47e85791201418e0fb9062a0cb13ac206806f05ee18442b98cdb02021a2c124818ca0c7192c0eb80cd0169418675385f6a0bf129c300505d8216)) (q (ReplayFast.packedGroup 6 0x29c0a442dda13a0b7403243378ce20b760038238829b3e5c5c58061185e038c26f8147029905260308c2f00a242740718149057e0aec15e82b9189630d461e8c3703c601d46f28ef5018a311420b8c490ab617fc75f84190d462e2c0a3846882930184617909d01c6008405a8fa5016e036c5c58c3302ba076c0a48477049f397c00183b683ff093461a40f9a13e312a06bc3350471018636a806101ae312c1648c35058a30dc105909d01f242147d740f980c2035c62582c9186a014c07a8c31059630f41628c3706b6082c15f8c39211e093c039909d00521aec78c8efd1dea09ac242858903fd035e16e86bb00c2035c61c82bb186a0ae461b820b01f23c4a16ec0f51862018406b8c39057a30f415c8c3706b60aec61a820b213a00a477e826b0b1216340ffc4491885035e2378c4105ba30d419b8b8b009e03d46188061058e30f41608c37211e093c0588073213a038c43e86911dea035c0a884e30dae3c540d68c471eb610ec0b4838d03fe30ca237c2dd186a0cdc5c5804f01ea30c403082c7187a0b0461b908f049e02c4039909d01c6122434880d70dae06b421d838d071e30cc64a8c3a8877423c5a28c48866f0b74198c24b186902960528c4885bb21f4847824f00a603d46188073213a3bca127c061016203d4618909d0042028c0f08c3d02a63e5c1638c4b171630d427387591881018636a80611896008405a824f186a427405b81a19f2e1d645c540f981ea03dc7364061a136404485080f518620dd41278c3501f203dc0138afd00c2155c16e8c412146078484e802904160d6c65f8cbd090a1aec6218efd089216241354061804202d480890a101ea30c41278c3501f203dc01484a500c2310c5fc844880c3404485080f5186207841278c3501ee03e401080b5094a10ec3708edb06ea038c0138afd00c215a461b835b0d8e18740d08337066211ba030c05315fa162430e859b00c1428e61b90990ad12fe602985890b3a01860308c36894b2bf42738c410902311425284851885129685184a517f110ee85080f5186207841278c3500a601cc84e868f0876120436ac4e7188110ee07b80f9202219e407a8c3103c201cc84e824f186a014c850868f004202d436a86bf06ea009c57e8c4501123eac6198c39071e0b842f1843b1882121462190a30aae32f461b859d0ad1428e2f085998b321872850c021214140460109011214302dc05a5011989603d461881e1049e30d40298073213a21f4779cef51de2139c62085632022101a43ec0f701ea12247368c408ad30dbc143424f81f203dc0138afd048a093c62085678ad21872127cafd01f203dc01382450ace312c01080b510fa2e2c12780d9188921f601080b5016e03e407b8027048a03d4618909d15fa159c62584890aae01cc43e8ef2a13b0e8c84e509f804e00ea2b3c5670c39427661a82b5856a0acc625909b8cae30f284cc59b0c39425e2418489188a1c1462042b789060adc77a5095818205a403150938d863b5c3778673080e00240334fe79d7e17fa062c0c51fcd029615a80a4a123087c143508f81863f9a5a2c2ab16894236244908b89be310262dcc39049b093461d4b458bca0b822e3c05d016a0ccc16382bd186e30d42e38c388b970b242f0424f849e172c61c423f82a6312a006c1e300a20cd40068ef51e1a3c64009823e801b00340078c5a8e330b1c5a28c3485470a8c15d82bd186a30f41058335047e1a8438c4d7d8bce35f2844cc4b091210346204f3982aa0574695cf23185d10ee05b8c450112036420b8c331716311c0b48f5a8433086461a82a706d234ac1618afd0716195432b8dc3043e312c14385b11cc206a40d58eb7038239240718c2f186639a426f8c43188e01dc243815f087508661b482c315fa086479c83630b6200ec1be838b0c72398473485190351421e2ad8c489f4b015c7d24ec383ba0aa4366423d9d8608f27cac2a7055a30e47ca8c369c470f0471150858abe3122759c0c500c9172e2e58c48997f01d465f4e65986e37ec6184b458df63f9a38bc407002a309a37dc0cb0d730ad43ac45c989021bec62245c78ab632f436186b906ca16242c68e6718850d962f2855b054e171a141c5e50ab60a9c1b2807500e6003c61b8c311cca3ebc1b482c305121b0c14186b90b1217221b2c2a700a61c5c3488eb30412082c3528289186e17246fc8e810b120d9473840a58ab602945a24fe797163e5e12b8c3a814b000c00780a49f1b139c6174d1d985e051c7c6487d833e30ea2e5c5e70556156424084050dda1a942e643bb986a0e8e1248c3a833f0eec619820d02e600a407180f701ea0e8c6188c3903c230f4736839b1f82310432b80b10112312c1c585e706ae080c0d68e770a32110462183ff0dd21bb47788ed50d4a1bdc0cf85cb086a1c421ddc1d903ba30c461e817782ee092461a417789ce347461b8c411a3605dc5c58155077615c632b8c4a877721f41dd80090ae10e8e68d8c3103b2078461983a318793c4e6138c4099e7158c1da8489080d2026403880909da2042035c3eb00d610ba677c4f109e62a22631ca4f09da291244ccc6311312f966d58be502c2342a64ec16102ce05a464e4bf581823c4a450cae9071e2bb20cecb11033a2d9a44fca4911a604344ba481990323e5a40bcbf51095200640088171142042c44f4817820a) (q (ReplayFast.packedGroup 6 0x5540a28d2a80233e5c5c580c5211e0e8c61a82a7029900160028059016a03141d18c35054e3e5c5c5908f0eb2312c62482c50abe30dc65e86c31dae1bbc3398403001219c2002c14f188a0ff406283a3186a0a9c7cb8b8b211e30bc61d81770aae00446258669001a001461e81530736328465b8cda800b0cd458086bf1dae397c3398bff000a19c2008c0c5074630d4153908f002105de06283a3186a0a9c847817718960046244801082ef30bc0a78c45018a0e8c61a82a71f2e2e2c84782cf1892157c69c870f188600340bb8c37197a3b5c3398f5b0d02051c20e8c3e82ef371434f859d004a17cc3ed8442829f03141d18c35054e3e5c5c5908f090205368428668818b031461c40fd9e7230ca062c2531875029605b80648147423c0058f151eb60554791814680cf30bc0f18d1c80a3104461f8417171601740058c351f2a019c62580511872096c34086731dae195c61e80a31866371461b866d066a083461740a3a11e07742738d1c80cf028c621805d186a3e545c58411187e105c246848700ce02d438280b70112096c0528c3303ba076c0ec8c3d185e05dc6184067989230d42ad8487171600d405885c7187a019c61b82b91872096c84780a503c6067c6174067841632f42c686bb1dae3bf4339826b00ce0d5c1ad81471d6e30c2051c05d186a3e545c58411187e00d420b8c471892028c625855b018a02c407e8c3905720bac61b8cbd1dae19cc84a8067186605260aa820681fb312461a855b1716423c34085e50ce619ec76b86d7197a0a4416f40c5882230fc01a8c4900ba02d43828f87016e30e476780650b1219cc362836481470f1402e80a31f0e1102051cb8b082230fc02e805118721a043398ed705960b1461e8c370cda0cd47c6400d98662e2c0ae800d2136029c055805b00c332cc61a400d801a014615f8faa801b30cc5c58c390776336484d400b95fa00a40058c4100a230c407d80fd001a12242428c4b18861664224400d801a42841d18c35001631040308c2f213a028c61981db01f1028e0058c41074630d401080a318963a9c61c8f971716421469c40a3801a002c62083a3186a428484e81a0801b0e8c61a800b18820184617909d014605346258563001a30f415e82c3187230dc38c8cbd188a1b0c37783c319e6310c7278c3e81470e8c61a800b1882018461780e3014603148478c451872052415f82b9029e312c61b86a30ac63f9a0a6c3a3186a0184617909d01c60b2c1628c3d186e078c19a8fa08023158c00840f9a10a0042028c0f900a2312c0308c2f00e6002c620909d00420afc85080b51f4a036c06f8b8b186631140ae8481193d03e60308c2f074630d407c8335187a01442b840f9987205341d18c35001631040308c2f004203e424085c9016a02245c586ff186503e661c908f01f10536847805118960e8c61a8061185e002c6208029059630f419a80f9090a310c2ee844880a30e8c61a8061185e077c0058c41213a158c2448051043230e4847814d066a093c61e421980a2002c62083a3186a158c0308c2f05720a8c61b4051a142002c6208489074630d42b18061185e077c0398051213a1a443498ebf0dde1c5a0a6c00b188212240308c2f03be427403983a3186a158c38a40f980c230bc03981df01c64274786400b80c230bc028909d15fa002c2ab814d01f230d42b58c4b18920864618807303be0a0c34886a5049a30e42f285cc8507002c07c8c350486428210cc0fb01fa159a07ccf971716002c2ab80f900c230bc19a8219187a30ec05181db03be05146198c31073637ec61b8d971979086601480210036018461780f9066a30f484e800b0aae05341278c3b043230e41cc838b1fc61c1462280c5197e30dc6fd8c228433018461780f918760cd461e8f971716002c2ab909d01c6423c10c839b186605747be8f1e8433002c1418565213a05342ab8061185e03e419a8c3d049e00a400d8021004e2bf410c4283a11e05340308c2f01f20cd461e8c4b05063122127c2bd058630e461b908f197d05360a68b8b01f20184617824f187a0cd4198424f829a2e2c005802100da02d41659088829b002c07c8061185e00a400d8021004e2bf40a6814702ba423461d8c33189600ec2b28c35066a30f4165839b0433361c1c5414d829a029c7ad414d8156018461780e31cc505260308c2f00420862005c061185e038c0a68c45082e10645c58147001602ac053814b1d8a0522005c14d188a03e40308c2f0042002c61c821986ba037c61e8f93066a30d2005c14d188a10645c58c4900c230bc010908f0016076c0f18c33187a02240a985c7189505360308c2f0042137c7cb8b8b028e05340ed81e303be30cc61e8c310d5230e410c824f186d0a9601a80c516f6126c621844b1cd1093e5c580c518923d6c33d86d707260a920a6c4df00c23e5c5c58147018a30bc0718f6680170184617909d01c6002c0a5824f1cb5002e25d80f900c230bc84e814702ba104c61d8c33187e00d415d8c35066a053461e8c4b1eea0e6c00582cb00ea0e2c07f8369186d0aee84e837d186e01d47ba414d9f2e02945c540f980c2053472f86791f2e2e2c16e8c3501f230e415d814708261a0461f42bba11e3d6a0a4c4170822051c7758c3e81f3052415d909701f10b767cb8b8b029a397c33c86a31d7e427419b82dd1872) (ReplayFast.packedGroup 6 0x121c4d084e5136e13cc4188e9911621a6c209899689cb121c275863e86a3121c4d084ed09de0d42271c2fd03f60eca243cddf090d129633282ff1b810bbe17789a9094a402a202c665080912963b98c830cca0bbc4d4840586060eb62d9905e85df19844db82ef0bae3b8a177c2ef1162077c1ba838512b610144cb42ef890e0eb417784a5131619942718f3d12f9138e4d0890b0a3e12346ae83d308a626a46e082cf052512964d08e99110e20c21d6c9a10cc226dc27684f312590bbe3b985b7075a0bbc7b883871d4625b4109867685df19941cd82ef0d350eb617c8665075a1efc0fd8ea2890f2f544db435186a226da23cc12907de135a23bce3f09d10d461a8883088e70f74269446f8202410a21dc9b50afe10ea231c2e5177d110e04485ea887708b44d4441386ea0e14202c36112c90ffe1cc837d06d90ff669d8c0887eb01fc14943f38bb618e42d485b106c50f0e32389c68777418430043b780ea3c821d7c4e901da24d21d1cd951a2e05745f84399858e09121b4c1e91d490d962948b9486b716bc724433782463b02199c38505690cc624a85ee85d7197c82d42dd8bce148a15ec48109350aee7e6854a857305740af8b9c83e7076c0f940fd81fa1514743801d02690ad632f83af075a0a967538658854733ac66f8cad1766332466c8cd08533306c2278c1885232e8c6a54285803a009c09b4283858e0e2a135c32d00bd093e406824f020e0434417424f90e604144c4424d8d320ffa11fccf5040908e60798e7e843303bc0d3409b819e010c04d41ff89fe3ec20f1c5d303bf197432c41c1805609fc14282c51a3106e624a85ea834b13fc4fa419f8cba0bb45fe41779d9a08cc642414f8cca16dc17c8600829b0fd468141478a7a24ea07ec029003e04d207cd073151503164808105137102ae32283ac814b350c67281591821028e60980a3194a059c5e140a382c2056c5d5409390c62194276886a811326bc2be89b480cf30145f2406389660fca030c4fb1b1901461f684d70c2e3202009c0af1ff603746e88478802316bc2de8078801f191c32284731f3211ea006c5bd1535002e0498d26800b118c76f400387760ad40518005016e3e5c5c5800300163104006808909060e8c6258c3509be019c84d400d80063e5c006800501c2002c62083a300a1003600180ab014630bc00280b701623e5c5c580db212e30cc62583a302ba30d432b8cb31879002e0518c2f000a3e5c2408489188a02240068c4a80070eec00780030ce6002c36186ef1f2e2e2c00280a3185e05746198089028e137c620881d1d65002e00280a3185e3e5c5c5800f02ba30cc04480030ce6068461f800b028e08e40a6801108263102005cf971716001c759400380063e5c5c580a3185e003c61d815d18660e6c00280b7009e002c57e8ed700261b340a681df047219b46188209186e06946fc81c10532373a007c003014630bc00280b71f2e2e2c027800f071a018c339867900c219bc61981db17ea1b3403981b880c30e6c61d400f801e30e400180a3185e00147cb8b8b002601840ed8c330112018c33e86ad014a310437d8570814b00140518c2f03b630cc04480af1f2e2e2c0058afd09ca029461f82a50bd23122052c04d077a3a7a031c005016e3e5c7ad8b8a80c3003c61c80a3185e3e5c5c68b8a801f000c61d8399001e004e03a80731cc9003e0518c2f000a036c61981db016e3e5c5c5804f1981000e0518c2f000a02dc7cb8b8b187a078c0018c3901b630cc0ae806118b6000e00280b71f2e2e2c02780a3185e30f40f180031dea3c64772800f186a0cd406b801317fd003e0518c2f187a078c7cb8b8b009e001405b80030d9a19cc0078c3f00c600bc1088005016202bc7cb8b8b001609142ab802d19a60ef4621870f1881018e0518c2f187a078c7cb8b8b009e001405b80030d9a19cc052400f9f2e2e2c01a8062800730f40518c2f000a02bc005807500ee000c0078c371886084c6e88c3f00c619cc76b80d70775018e00280b71f2e2e2c00581a100c6022407e40a59f2e2e2c0528004814703140ff86d501461b9c00280c501be311424090850809028e33980a2818b1b5461c83a3186a0a9c05186730dce3b5c8428faf002a100a051cf971716001405b800b1e4605547ad4011800a02dc07c4005802230f40028c4100ba054c0a78c4a80230044002819f188100460bb8c3700220014620805d018a0e8c61a82a71f2e2e2c847804f01463bd405a82c5189610341d18c35210e1f720bbc011018a0e8c61a82a71f2e2e2c847804f00ea3bd4051cf97171603140bb8c451e2a068461f80051882104c05141a1806a3aca0bbc011000a310402e80c5074630d41538f971716423c0278177016a0b1461b807503423bd478a8681082230fa0d0c177000a310402e80b5059630f40cfc1e31f1905de6258005188203141d18c35054e3e5c5c5908f02ee30f420b84e700cd05de0028c41029f171c6244011800a310402e80c5074630d41538f971716423c008814f00ce051c61e8333186e067c62281771896104461f803500c619cc6248ed70ab632f20cfc0c5074630d4153908f1f2e2e2c008814f00ce30f40028c4100ba120c11f4177818a0e8c61a82a7211e3e5c5c58011029e019c61e80051f0a31020a7c0052115004636a8005802202ac002414d8016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x96a399c5b50b89166e2cd8cc68d67327436a89a0840f16d42d98968839b04c470041258d66081c09281cd09d638f43cb46b3824a3e8c0e64207840e04960e684eb024a1acc27e87391f6a1dba103c1cd18a6313410384f70f9a1dbc6cf86290f25081e2758d6109ee1f443b78d9f0c521e620e6c05d00b601640e687ab0eea31dc3fc805700ba10b421587f7024a1ccc35980af0ede081c25481ef09e60fa46de87bb0fd91eae3ba81250d66017402b8c5318ee1ccc3fc842d091a1dbc0f78d408eeb31dc3ba87ab0fea14a43fa805700ba40e421549a180b2015c64e8bbb02b62e923bac0af00ba015c215842d07d212a402e805708560fb43d58ea1024a02bc103876f0d66017402d87390faa07bc27787748f571fec313812500ba015c31a842b0e4a1dbc279872f07da1c9a3bacd991b66157c6de477180ba015c215433982163b420a4c5c300a104963d58149024a0d244fa89a102921eac543812506a60d2402e80570a0a10ac1e889a91b721dd419c8770934300640928349004605243d58a87046a017402b85b70cba27d43118505032210ac4d084d119752a1e0928349138e27d66dc8766938f017402b8505176126d62be87ec8f7715fc2bc87f88f571eac09287bb02920d244d4cdb90ef51eae0a486290f552686057805900ae08140c347bb86a604920a4c1490ede016402b84ff030e005c080879d18d61b2c3c241498ede049402e8059194232dc6358785002e1e746cf862719b61e5a092c1490f7604943c68726824b04943dd80af09fe26844b282050202048c3b386f50f090496057805900ae14144b2818b024a08123ddc55d13521eec3bd81490e72016402b89b50246339a4dac55d1352052439c8e55134126a63b789a909da14824d4c4ed029207943de89a180b2015c27f818a8f7705242ae805900ae1eec0808ce70e5b1ce439687bd9c7a1c823ddc55d19621ee6365876e82931ee40a487bd0f761e1402c80571fee019a3ddc7bb0d651ef63dc855d0d661f543ddcc930edd052605781488f730554057820700b2015c27b80668f6b04c470087af8c360cba3d5cd9f0edd1d8e02c805719511c96276876e8d671dbc35989a90f76314c3dc805d00ae3a843de862708561fec3da83ed13411ace27584ff09ee1dbc39287ab13521eec33087bd0f5e1acc3b189b518a61ee42bd82310f6926d64d487bb0cc218dc3de49a9802e1ef44d4876f19fe26d24dbc3ed0b9126a62be89a90f7126d663590210f5526be02e805b0a76176c2bb49a980ba016c2bf8c2b0f6926866cf87aa932f31bc63d4991809626424c5c4fb110d25f675182b492e70d34755488782560d1c443896580ae01640c448879bb6186c1a38965110d25b62d085a7058a370a4b5c37505690f3e21883ce910f11e47dc83dd110d25961898dda92c70c34185895492b70fa47df450387da140c74786450c8e375229ec6211fae361a266c62313f6133429e493b8bb2077a483cc831d46077a482c90709da2412496c1cf00f206aa343c2631dfd126623f844f09321a1c042490b9c761362463c40b1eb122c609484d6910f38ec494487d83fe12e472248739c3a179c6f64865943a298c1bb8a3e90630ddc465429197460a4462a84531aa103260ed80c8903b16c42a182730b4520360b08dbe8fff01942f9803300051efe13a8fc28b8b188c2e24773822a073a3acc4831af91c6671585e51bf91c5e75b81ce8e2b197c628470f8cba3cfa382c4b5096e0b4237fc4ef1d5d1bee0ca8e9c8dd70fa42e446398bb618e2370c37706c11b560af8ba08d8f088c115802c8d8b06547ce46bf9d4a2a1a35dc6bb20de041c082898e8d7721e4408810d10690316062889c8d530ddc6ab46a59996055c68846a3959a13bc55246a19112217c0f6880e8d332b346aa89008d270df412282c91e811a4620e8411196d19de4b18a27145e231c7738a3887e7355c1af8fcb0d4232f2094c119025200b2177c53b07e50ace1ad82ee81af0acc06b466d8c463fa22ccc5991d5911e628284788b9715ac2e543e18a2a0f82334c53b208d17fe83490708be700c457f45f18b561ffa2e6c4f71b61026e0e3809a8b9316b461245c78c46347a2cec3891d8d166e32285f08b33314c4b54571870e40522b4c0c30d1901a60b480688acf056c5f440db8162036c2b2cd1504b5152e06786ea8a8b033c680453d80923a7a272c28b2065121e1d0864e88870b142ce8b7e887704bc08e853e88270a0c756421b8c66180c303854906420f4408084d6811304ac03040518ee6005c4db8089136a086c02885b3135215ec7dd89ae80a302244da8017136e26843b98f01135e189c0288d9f131501462098831043602244da8017136e1dcc78089af0af614144d48051023205da209c017136e221c4d0421b802e26dc383895a8113268400b89b71c06188c2f18017136e1dcc10d8089087615fc4d485331e520fb43268227046638ec30e8e7909b203c4282813500f20c6a10dc9a1043625cc20988311d3222c40f6823b12fa12542f782dd0bd5104e00b89b7166626821a8c5b703210bbe6d180788437268417789b50ee6121c27583511316188c259823b12fa125427289b709e620c474c84790826110c20681ff0bbe054471080b50b2a07f429e831b0436353229ec65f1e39110e2e084431369104e4ad83511316) (ReplayFast.packedGroup 6 0x1146228875d089e1134644475d9c0e114c645402180422e6c2268453173111466468e0f08a238223aac5dd01691d465e08da08e930e1432f8fd30e491d1e1a683328dd30bf437444cd9c7e069c18c875288eb369423a40198032133239dc01912151ce600c87548e6f00644be472f803222c2396c01910f914f600c853c8e0b006438242a580320a92363c0190d8d04a600c81288877006421d42b580320ad2199c01906650eee00c83ba8e4f00647964239803208e229fc0190a7d165600c85948e4b0064483400b8032002a390c0191c451c7600c8dd082270064089471b80323212387c0191b0d1ba600c8fa88d87006478546b7803240b2359c0191d111a9e00c8dc48d1700647fe42e780320b9a331c0191d4517de00c8fb88be3006464145c780323a9a0bbc01902ed121e00c8d2688cf006463041f7803207da22ec0190b8d05d600c8174880700645b743fd80322f821f9c0191f0d0ea600c8fe2874b00647f543a380322ef21bdc01906f50bee00c82fa87430064345437f80322c720a9c01902a502d600c80b4805b0064016435d803238ea1a3c27502590bbe2db859885a316ac2cc42a38a823c6a14cc0a5181d0a1e00c830712d6119213fc6251ba508762de8e60840f0f4c6488d2483930a1c7bc82c30cb1066604b848b03aa10c47e7416d8b5e413a0a2cc910c65050e18683770c523cec71e833f09e20fca09dc2c31e960f2c686412d90a6016c2f84125803216ac2e9865d0bee01641ae81e2823741543348e6905dd03ae29d85db0b5102ce2ed8fdb0c7102be1e98d8e814f1874052c01906fd028e08b80988137176c3f4409980320b4202ec3890bba196202dc541088101662d5870e80af16c432740258136071c09a813901e60872011c019025a046a010c299172d00660928019069e006433181248033016c092805d040e008c00c878d004a01641fd8125013214641a38057183e121c0578ed900b61a9c1d08021056606aa02ec65f1fe5016e103878d00b20d1c02b8c1f01d613ac053405980320d1c3c6802100ae08c409d4057840e094c3c6834700ae317c396872680af008c3c681250132081c02e805b004a00641d2839f0752015c118832f07f6353465a8c690d35015e092876f00b2081c1d2802305fe017402b875f07d20f2421684eb014602943c18e3d0fc9029e6f8876e8047081c1298207024a0bc4059805d00b6016402b802308ce050c69f8d171786351c69e83b50abe00d40a289af0502348c65e86c31dae1bbc3398407014e01920a2c20705461fe20a1c05d00ae119c3598429091a08c402d816d182a302c6068bf10abe0ed438d805700b62fc402e8c0d013206b4103812505e202cc0118335028605142018c090dd21bb476a8ebf197a2fec13f8df906ae06645eb416d80ba015c10384670d6610a4092862501320bfc02d805902b20ff41d18dc91b8e33341cf83a902da00d40e48fef18e6117405c824d1b950ff6359812508ce08c402b805d040e10a4246815d0e36050c312809905e20bfc059805b00b2008c19a871d1b9a1adc1fe8dff1fde2c941da83a9006a0acc201827f0dd219ac6ec471d840e119c35986250132049417880b3015e0064011839f07421d8c6278dad006a0ed42af84030dd21bbc335867d1b3617cc1408df918da30041ad8bd28e37081c09282ff059e1e743c987990afe17ba359c12508ce081c17f8347059e017402b87390e6e1c94742842888cf1dc42758019068e1e34010813b0132081c09282f105fe008c11a80a318be0ea43f540a3868e1ef439c4099868e026405187388133049404c820705fe0d1c02e805701461cdc39287210c521dbc118872f1a4a358439384eb0476408a051c12501320d141a380af00b2015c010801908ce04dc27b820100cd026638e801900420d1c09a80af040e0494178809901461ce43a3877b020a000c03f87c704761f54815879c88cf02bc1008c5e81471e3405183470e4e1c6c3dc40a3868e028c3c6871b0ece3cdc3b540a38f1a081c092801900420d1c09a805900ae1c6c7e280a308ce0e94359471d803200841a38135040e0494178875d0e921c7439d81050eea119c27b876f0d961d423bac4eb09e231ac3a84725868e081c09282ff0e6e15fc118872e88cf049402c805701460e945e54347840e049402c805709fe1c943ba8625068e221c0c580eb824a017402b842d085625a423380ea8eeb1c943afc207024a006401182f104691c9627f8231024a016402b802100320d343f0896503f2271c09e42a38462049417f8725054626d4392c57b0afe1fda151c12505fe08c43f84207840e049402d8057069a096a103c2070e721e74151872518d61f52392c77520561dea151c7390eea1dec27b902b0fa9081e3ba875f040e13ac246851f0edd081e02b848d015e01740128021003210ac3b78c6b20d604ec1038785054612a41fd870f045a027449681e50a45081e0578c57040e12a2151c0af040231ac38d8019004204ec835876f00ba015c215805b024a01643c284a91b6a195c151872509e61c9a3c2c4670f551d7e3ba87970f0a1eec3af47858f2e1f34092805d00ae40041a6842d0e4213ac27b8c990f091f363cb87bb8c52265a3d5ce6102491e5e3ba877b024a40043ce8309069a1ce402e8057085a13dc42e87d48eeb049402d8057068a)) (q (ReplayFast.packedGroup 6 0x249444ccdb914291b0656089ab14b223dc5078e971f020dd422ec6470edd036601f862d0f5624e42bf876309d612cc20684e90d82388425480d301b210ac1f783dd08ba05440768a2706aa13cc44c88ec88bb117401682411a99289e0a880ed06aa226440549398f56123449c84eb096610342748e2109d61b0420684b309d200fc31687cd095e10ac06683ef07ba00b40a880ed06aa226447884f3101d24e601f86350c52274c5038bc711851eae513822d05f70bec49c857f0f561f94396c40d034a12bc1ed83eb005a05443964a27845a289c17dc03f0c5a0bec3d54a27891a10343d589390afe1f940d283d112c613b44768ed31339258e54a8a6707ee2a0a49dca0113d6255c77388bc927300fc3d587d1125736e442ec9a309da26323e8c5d509da281a3d5c7ab0ec715fc31a8629140227343b188bc8f5700fc31a86290baa25745038ee711850bee17d906d10ba15ec3d547cd80da12a23d5c7ab158117660c680ed031517564f8857f13d511ce27b8dae887b0d741d68135005a0f7439d43ad8a0a1354282847302510c0e74a85d519e10bee4c4857b133a13b44c3424f8c52189c505403f807e093c253865d0fc1093e127803e85db00a400d868b04da02d2127c65d0b6e0bec2f885f8807f093c1818fe105da129c28b862309ee12cc1ec803f02623dca176c303049e3f8428b862309ee12cc17687d11ee50c0e32e8303033f16cc1d6819e860710f418189a1049e08ec49582030bb2129c180806d01c213dc3f545d9849e10f4176c0b50bb20bb43e6817b07b20f7408f809892573a4c49c89ae887b0c0c4d0824f0cba18b44b1892b0162129c180806d0c02193449d86230a0a1f5401f840909660f641d482190879258e181824f134218b449580b1060201b449c893b86aa159249cc4a70cba0c04300864d00da08ec28287eb01c20f640be893a9257093c4d0892b0cee19340cf492b8966188c23c8f72860709944d08aff0156093c181864d0cef188c27b84b307b21f4407e43038cba1c942538302849f093c32e83ad049e16cc0cfc19f0169101608a81f709fe05446b143ff8be2077a132c4050e49093e4d0824f16662e2a127c24f13422e341328079148a28a433b8c63125613b44b18abf12720ffc2324677946213b451343ff963a0ddc518424f9342093c33b8b8d16660d2449d8311069201bc11283ff17271c9c12d4b8d93422e2e5bf8b6f8c6a18143148627200a2dbc4ef4a45869224ee037872704b60a0c49d8d148cef268452284eb166619dc5bf8789099e3ecc6784b7f8cba1c9c3ed4a4593422dfc31a46779342093c5bf86350cee28a449584ed11da395c4ce492b93d62a544958cd7148928a62bd8f43160119de3168677146215ec2768a2896ff18a43139005163a22fc7738958849f26840558aff1666093c7a84b7b8c523d3a518ca2f0af628c25b7cb9314152d1642084f113d12cce07c857b0fc924f627f893c935f0d244d74b25957a13cc4464b1d940615ec5004a8991da2a245008d79133926267a689889603280c27689ec8fcb33bc3f240ab80de0d340554aff8ffa0d147c480ab85fe096c68a82c9058e02aa57ec5171d322a723dac1310f6a2b3e19783ef07ba0ff254ec40d09ee12cc1d783d8953708bc1128022951700a425c8934866f0d2419b4a8784720eba539c61b062a24d2255c40d095e12ac539402380460ff41974a73828e3d64011832e934326842eb904b13ea1e2405a49f58bae104c6b449c7881a12bc73884779a3611da4dac3490f7926be037812b0a0a26a6102818c8f7b01bc259840d208a11e40d284af0f7926862eb8ead05fe0e1c26785fa925b3eb441047eb9f361faa2c9cebd0b26098c4df460f861a183a3a4c07f12590be617c8748932f38f450a497d9c7a282a42eca9d10ba2b124b9c0cf054125ae71e895d109241ec4614061825201824b4c8ed127237dc5374965922a22f46fb89dc925b041c001479d821a329c6bb47718cbe1dc429fc9730cc5045e1a486250622338c112822f022e14fc3ce43e387c63efa485d01d1855241e022804903ad22c60fb81d6849f0c7465c8d6f049d221e07c857d10e50eb618083ac896b12d426944b798de018a25ac4b5096e214a43ec10b0d9521ce8318a8f09e621da438c97f00a210d44cc485d9dce23ea429c233044e00b23fcc0b109511fde1e48e9109511fd61f68fd48e5f0fb4282872e8fe33bec150472f9cb2137430b85390e5d1fb674389fa8fd72edc01e842e8fd329cc56747e5910613b4438440387ba100a3f0c5b719b91f562828e9481fb03f481740ab8cca02ac2fc43038606180221dc517087639da01fc3ef085e00fc26d44cf894e02d2223c4cf0851025622383eb012a3f7a3ddc1330f751f4675884d48f9b193432385f88f8f041c5ee47bd87ba00b23ddc11f00591ee60c089388f5723dc54b8ee713551e7611c861c8f3312e42ca479781de04da3c9c8731c2d1e3629d866c8ba317446da42698a2e09a23c2c09720f91e0e2da8cb48ef714640cc412d8ba616ac09681e2827719746e9412d827604b23bac31912691dc61a68b2a8edf178432c476b92e61cda3b3c4f31ac11d8e0f68bc70bd20e5a172c2e505e602d23afc0b1040906f61c2865f0a2e07ec6c681bd06e21ce432c439f85e21c52152c65f073e0a923aec0e10cc5) (ReplayFast.packedGroup 6 0x38f219fc03f07920bec19f8a191286283c29584ab0b82164411486c1943201e448d826313850f2601f83c913e20cfe314833e879300fc43982310792405c5e2433f807e21cc31a429b853637d217dc09f04620bec01f833e8d3b29642bd8a5c85f700fc17d8a07109207ac279852085f700fc31482fb096e392c28442fb85f6027c01f843d08bb12cc27b823b081a29cc1d7866d1b5e149c1e8822904ae153434e845c887b12cc27b843c867f203c47884f3067d162e72685099172224221ec40d075e29cc19743c9807e38f4424433f807e384217dc03f10e60cfc708803f1c7a21243e382fa867f17548098a8e85f7392c50340a38692028c6714143807e23947d6803f02862a5c550840d1f1606920a1c03f013e12341a485570e5a045c0a1865f0fed050e01f82fb0fa213b4529814314650bee71e8a07178e274a128c4bb1362187206cc2fb0afa3e0a069ce3d0ba9027e04f80d304a20cfc1f680d90afa0f244cf89591c9a10f441743c984a22f4419fc09f01b215fc2be80d3133a255c4d38e4d1f5a20b204fc25101b215f404f833f047608b4360433f813e094406c857f0afa034c01f862d157a282c1e48e3d14f22c9421e83d10fd21bc204fc09f0e76094204fc251047603642bf80d3013e0cfc47684f31f5a202a19fc0d90afe034c19f8a010dea04147d68882867f027c275825101b215fc06984f3067e3eb443384950966103430484e9091e1bd4710858b0a450cfe7d68842813f094406c857f01a635ec83d8763067e0bc417e809f1c7a280448a89dd108601fc24a850519350cfe2bf803f1c7a28044ee8843092a14143ea806f069a1c642e5825a84a303642be850904a2256431489890c69094606c85090afe0944712872e84a3036428480d3067e094439e8f3484a3142406c80d304a226142788fad10551cf671e8955129e14940f5892c8e5f261c7bb899c8a131e746dc872e84a308b427587eb0c5a13b4279900d1f5a182440c880910c60944284472f81a638e47d68457968a13b4279883c867f03642bf857d0c5a0cfc3818756867f03642bf80d3127638f47d687e481b3034c06c896b07da0cfc01f89a312ba393422b433f9b720cfc06c896b07da034c01f8a070e5e13ac2798cf110911cee3d58e3889b7281c27689f088af38d4678883281b300fc22b895d134603640698e4d1f5a20ca22bc33f08ad12de560857b1589115e01f8db9128510f62828cf0867f36e401f80d3140e10f4279833e887b00fc46180d320f60cfe7d6884885f723ec2bd88f681a70bec01f843d01a6249419f857d133e25644d383ed1c9a136c417433f807e0bec06c814192ba268c1f68e4d1c6a115c41940d3887a0bec069873b0c5e05042be833f096e1b066dc88bf1406277c48b8a13115627e219fc57d0afe00fc3168a0b157a23d44a083c914f21fa47e441418e7613ac17d80d3091a00fc0a080631b72246c46189e314321cf44fe4141807e1cec31784eb087a0bec4a1823b09660c243fc86c10642197c080876f1b5e0dd4208833f028213a239dc43d0e7615f42468db90a3e280a3abc57f0afa25f239dc43d0e5f00fc6b7899689b7141422bc7570e5d10f617d823b05f6034c246803f09b610f422b857f0f5622b4069848d12f626744848df709e60f445c7882c88af25fc48688b300fe115a21ec2fb0c46201c1f68f290a66193411982270e7627ec21e4807807e136c403857f12f62e7c4ce4807891a22a222bc87108ad1d5e32684b489b700fc06982fb1c721d5c2bf84eb100e0fb4794864d0e9e136a403c4eb1b72201a455c4351f91201e246896507a210343e6842a8eaf00fc3ab8db911851eae2758533096633da3abc48d01a638e46dc803f1236281c4f1807f09e6103422c898d10910bee01f88070f561d5c17d89890afa21723abc7ab091a1d5c455857d0a3e267a455c03f178922a628f89a28f57201c3ce82fb8946389417d865f0cc63c5c1f9479d927215f43ce4757900e00fc712848d0f5638f428f87568e7b01fc39e480792d615f4069848d100e014446a8989120a236c45484ed1155236e46d8979130a37dc27883d1081a069482448db89da25dc7e484351305235e4aa84ed12a123564038e3d091a147c4aa480792d615f4069848d11ae23a448888dd11c6238446a84f3100e103446d81a5086a2722488c48d0afa36e44eb89ed13d224442798df7107a23be1e88b8e91d3235c4b58e3d13ae2e7c4f448d792d615f4069848d1c7213b448988bb11ae23bc184832111d213041fb491389da043437a8b01168a276c489807f081a11644c6c3d1034925ae01f89390cef19dc4ae4939807e24e24a1ca0f0af628523cecdb9117e27b4580879c927324e4472ce1511c924e66dc8a071dce27c233bc98d0b9e268a1e4ce3d09d60f2222eca7511ee37dc4a143c99f4e32aa06cc9251355034e11680d9007e117431184b304761fe449c909107920bc43e68565069a19dc32686f301a61fc21e4c65f047612cc27b840d09d20f2425487f701a61bcc65149398cbe1fe41c283a107920ec222ec0d908ba15fc49c87710fc924e622e857f0f5738f449d445d807e036422e877110e5117601f80d90ee225aa06cc7ab047608b401f87f90f560364360857d0afe269c55e88f51416295c37a8e9702020dd422e83d88d8300fc25986c10af6))) (q (q (ReplayFast.packedGroup 6 0x90c2fb8603074600fc31b84eb03fe181c1e88daf0202369c453895512063d144ae41ff896611e431986270c4613942eb840d03fe3d640a8859485df090c2fb8603007e18dc27582ef0c0e0f446d781011b4e229c4aa894f12ba07b40dc82dd072d181e5ef8a0113ba283c7f289f685df18cc31382ef0dbe282a301c243007e180c31986370c0a181c46b83210a62275c72389e68a6313b42608bdf0a61180e74c83a28bef090c01f86df1399173e76d863c8127072c64381010125145628a80888b2708641b943a387ae0e8c121884709e628121d1c3d70486115c121859307ae00fc1d184eb0c66189c42283ed046d0e8e121859307ae00fc421863309d6189c1d188448b27090c1eb845707ae13cc12184eb007e164c1f682370c66189c501459387ae13cc12184eb007e28045ef863307a2189c11b8a028b23215c27688588b17209c276882a882707a420944db83d2136a2bac7ed026d15b632e87828a6f29cc20483fc839b1c140e6450594162f7c50943518cba0d42272cbd91415104e20988b689b723440f788f0887310e47658d6b149d131605c84e487c714dc1f14013811e004a22ec2ab0eb110ee0638ec28873233440581ef11d9104e45d81ef100903d611480f48627186c194831287c30f04025c04b07f5066620684b309ee24d207ac23101ea066420982ff0ffa0d241f044138332045c4fa80f4833303d40cc834505fe1ff41f0c7d30bae0e1c1d085fa833314141eb819901e90e8e1d18bde833313ac2eb840d15fa29cc2ba89c7082503d607a8199050f0d2419f4199850e066401f86370e0e136a143c0f51d3210e207ac19901ea0d14199843b10e600fc31883e10c52040450c891b13860a1c197443b81ea0d1421e43e18c62181431484c513e103d60cc80f5087a21cc1eb40f587ae10340cc84eb01ea29cc336887281eb185c20684eb126a32dc07a887308761172189c3e1062514c63838a008a5f103c53944b58cae1d4a189c3130f7605341fe43378c3210347d683370ada177c1d04143881a12bc0a14389871202d21e4c3490791090e01f8706833300fc2978349033201bc7d6848d0bde0b3c12d824307e5066629784ff0a5e066401f8fad096a12342f585c1028e08bc1fd452f8332141601f83d7097b1c1c22b44b5881a115621587cd084906660cc851702621c1426a84eb07ad06660cc8345131610f20ccc199087304ac2828341135e03747d64199807e066431b43d7807e18da0ccc4eb03320e8e1e88237881a12cc1d78dae833300fc08486030c5215242024109807e18ca081c6630d35034e1c2876e813f28ec2bd8a3681270f443bd403f81a615f4049803f033204244ac8b011c7100fe01f81030212027c11b80d30afa024c0cc8109074627b4501895910fa21121d1c1090206034c04981991c4a0e8c22b8b9f13ae253c43e883a8747115c4208955193227a20ccc10302123fb404f41098462040e04980d30afe040c2be8a0b1402042439684b48213040c04980d30afe13b422a89ea8207034c2bf80930afa282c4218103013e255c500887d15fa27aa081c09301a615fc500857d14161014421803f097a17541d18ea9117a12ac2e089f70a32112c04980d30afe2834500840510861e443ca852f095a321c080810902060f440cc891500f2164c4df843904c60f5c2c886e50a62199a1d1ca011086277429281ef03d6273445e8345074612aa25ec23b096b2e7c4ee4405908613cc50040938126101422ace990966027c23c892902560f741fe8de08127101425a809f0a2e024c01f8afd08a912d6202809301a615f42bf8561047612cc27b8e3d164a103421e83af1b5e0f441a2825704521824246896909e6148c40581ed10b511563e58884880b38f404980d30afe1f942be862d0e0610340d283d10e5a3eb4246896309da2afc5378455086a2a9a1d1c65705690d061a48d9c828729cc1a2832f045e2a1a06dccf91145024e04980db1e5219341f68142812700fc06d8231013e024c11bce251f5a403420687f904820e8a049ce3d01b608b4118809f00f23894314862d1032403454682370b8210141a08e4d0126213443a82631c8621b21a0c98510de0c241a086f4880b13b4278904881b708c404f80db07da145c0a1cff70969036e069857d04623d0c71e40d3807e034c06d84050286027c4ae8e990fa238e20a1c03f01b6101450789431432034c1a481431cf608a454d86190d82102c389856c828700fc06d840501a60d244a187bd0285101601f80db01a608c404f87f509b608c471c895c85f71cb425b84ed20c9036e06d80d31d3200fc06980db05f610142c586291c7a2174396840d1f5a069424683d10dea12f42768aa114d2115421a8a84897b2b245608a8f097a34122c5c4b70b9e3a64832440585f6036c069803f02460d2473d8a9b080a102c7ac8d4d059238f403784eb03ee0632202c3490f6a162a1d1c1a5080a0e8a17dc03f0462034c06d87f5125638f206dc0d3013e0bec06d89b50285036e04f80d300de0d242fb85050256262c4d780db031917de17d803f0b1712dc2e79064879317dc0138098867f197c3b542fb8462027a069c03f05f6034c1e4833f07920bec0698517007e2a742c584b687930bec7f680d2867f2bf44a140d3807e0f2443980d3007e0cfc38c8a07109221f44ae471990e6) (ReplayFast.packedGroup 6 0x13cc42241b7836e1e6426d41b78c661c1c31389c0829b008c044839504d219740a6851704fd0536011808904d216ac2e983950c4a036c0ef84b3025a06dc686814d062632ac0d484e101fe14c2134c02306920e543b384bd0112036c27582690112189425981b71b1a36bc32683d1180625b4293854d08721a841c984db06ee10120dbc4b30c4a0ca408f81b68ecf008c04480db097a1d9a3ccc57f013d1d9e044811b082512f611d839580460e5425bc12501110e560118089097a0d2406d83950fca022431a86270c5216545054395869212dc25e80230112036c31a83950b2b176c0b844bd869212dc25e44db90a2287c51b8a2f2012247a25ec023011241645b744b78fca21cc73e8456882718d4313862914160e5631386291ac228520dbc133014d03e6129805881b7049406d80f9036e2a6a07cc0db028a03e20bac1a31ced051611782250622008c31282a302e903e61968791045e0894011831101b639ec31280f910e62dbc28c8e7703460a8c04c40f9828a0e543fd80f91ac10e562098375096d05160a28d61072912de151848688271e6474d859481b70c4406d841306ea0dbc67180ef013206de31283110545036e188841306ea0dbc1a48d1b0046080c1b6827d0ece036c25e81b704ae1e4426d81571286393425b44db8ff622520dbc31106ea0dbc1b6827d031e189408087ab09b606dc3ce8872836f06dc70847ab901e359c44444bd869222445078e4d1581036e011831108260dd41b7836d04fa0d2468d820304ba036c2bf84bd04ae1e443fd81570e0e211225ec31106ea0db413e86250f3a15fc25e8d6081b71d9c1a48d1b0046080c21c80db04ae1e44716881b128215f40ab40db8202063c0db80da8ecf0d24011876713a6217c7268a528ecf008c1a48d1b0d42080c2bf876704ae055c3c147678d421d9c18886250f3b0a8c3dd4767828a3582350ca4f139a393442d441380461d9c209862506221a823b3c023062218943b386a18546028a209c6a10f3a104c26d8392882715fc1c9870708251e7621c83928d431e641c986a10afe060438388148f3322440c0881a8ecf1e0c3cc89d313961d9c4e647999c9a18a42ca8d8314a51e4612486688f07217c42d8e7d107107a60f781e911e50eae1d5876b03de23ca264c1cb09920f4c53642218b2608843bdc2191ce11dae43083ab11a51d8e25f8c8715651d661ea8a608437086c3544699954624cc51589f319ae2922148c6990725066e0f488a482e314ec35883630add00860cd802102b20a4206fc0df02e21f5c182475794b60b5c4a2460795aa060452d4287850e20420abc60702ae2ed239ec4390726296a38cc06f09fe26a22caca4f0f722b02131ca3904c625122c8c5951445027614d809d007a1642318c32b045204de18a813703562a0207ac06d01e9165652089e5124e335c53e44e3885a1fe427185648b2302c42b244c38e0e0bba25fc4c9097e130a0e0ca9b0a82070438244e381be0c1226ad065154912e619786190c36189426a85910c9a16544b643ab83d607a452a43458af2227215ac57f0a110a1e44581ed10c1050e5118a6d06d2290209bc31107fa070438c40f586021592011c287068a197c3188225045e08c48148625026e00b41d1802307fa12ec30e87371d0e0bf40a180f5076613ac0f28521111623cc39e8a90826f0d1415a865f044a08bc0148409097224d439b84f70cae01b417e84e3026e0cbc46383aa8e7b3abc5564631868a0ad41c386310cc60bf482c85648e770ff430e472f8f522b0a38cc6190e0a0ff21e7c2671d7a0f441e74713895a2e9a1b0ca1d12022aec1b08a3e8e0b10fc66a463d89ee0f7431e45a98a8216a2372c7a911251b7e210825a8d471a8c44e46c187a62a92088c53b02211a964808aa51576227437f8acc8ccf2a946438aba8c7b1024215463180da1cda304ce671d9224d2303c6a502c6057465746038a76175a2fbc5ab0c01175e6c087990059066e603819b19d90ae662c82b918e1055e0ab8bcc8b2b08bc1df83a28757096c2b283990a0a0eaa1d1c3fd074516463d784d68a6302942d145159b7a30b40ae8d588a0b02c410043a38f760cba10dc8f7032a2ac20a2c59109e613c452140898486022450283a3028a141428a821a8a0b05141218089140a141446080511dce08ec4f7421b93de13b41eb4145828a022412189d10a0a230450281ed007e086c48c8cf90c66286431386c31425086e11681458112090c1d18a0d043600fc4f08a05040e27bc09584b309f6135c1e8814484370224121803f13c22814506820713de0e8c02884b309f6086a282c243011228141d1803f1d3240844f744e585921962044c5050112090c01f84e507ad022629885050112090c01f86370c66189c7128b008a63141412183a3007e0f5c17788d717be369c31983d10a622e3c802450584760226121803f01120f5c2828243007e1396319862709c9141646b81ff9c6e18ca044c089074607fc09585cc83ff00fc1d1824301123a642ca850503fe369c4aa894f114e36444814595845a0222282c94d1b4e07fe08085cc811307fc121803f0c6618dc31384e5007e090c31b84eb0c66189c0ff83a3025602246d7864d07a2181c2cc850489cb03d458042ef9ec227aa0ffc243074600fc30181ff0c6618dc49d862717be23bc58041ff85de)) (q (ReplayFast.packedGroup 6 0x297c3d48a6282470d8409184b114b5048e1c9812d0f52048c350412d872604b46f588f8825b0e4c6f58123947228443708ab2823f08a401181070692027c26d809f013a0d2408f865d0fb60b3c09840f589d61f6c167813101e9047e0838349013e008c057c4b911a628843b58a4d015e3a92083c23b013903d6469886114923abc52640af91a621840838a48813b03d4057809d062208a454d8625054601e204ec229015e157404f8123015e0894118811f03d219741cc809d00de2e4a04ec0af045e008c04f8231023e048c0f480f5013a132454d8029081206ac545856109d6040420241238c4a048c114812c824708a4057855d01ea04dc09182310266027c0118412826f02bc07a8137078602bc07a832f062a08bc09b864d0c4a191c30d861912da10e429885dd035608c4099809f0046104c0fb809d039d04de197822f026d03d605780f5044a338c1178239062208a43bd85930c4a0a8c30e83c90746165c3cb836f0a36373a07ac22901ea047c09f8625025a08c4057816b00de13fc09383030e4e129c267825b058e0ffa0b5c625045e15d207ac13f0c4a04b41188445015e008c0b58ec10e321d7c07a416b8cba1894112822f0732077c29b86bd013205ac54541df845e0cbc30c83fd1e0a1c9c36f411f83be04ac08f84b309ee24d4204809883bf02bc0ef413f815e157404f813f04fe08c40f4427f813e04fc01180af046216a40ef810102560da425e839483bf13dc2598acf09ad04fe01180af013e04cc118902903be01bc27f857706520e4c13f812720a604fc1a08579050a0c0c271841105050d06011809f026640a41188577065237ac1c9427f80de008c1a0875f1ca215920efc133046240a4011809f09721322099c0af0c4a09fc25984f703be047c09983af014a102439d41df89ee077a1c9ca3d11fa2adc3708a1686971b0453f428594f629e42bc86c085072aec4808a7f129628fc03f819518c9098e51c8377142107a60f484e514f61ea456d8a7f1a5e2a920f4cad315aa2b440f48ff4828b051452d41e984c62b4a0a2ca1115a628e466b89448287169c2d085dd068502b67cf83bf015902be11480ae82630a0c0f4839681f308847f482850ef502be1968143062218941188691028a050c1298257045e08c4112831106920d2c04f80230c4a03e4151870f01320fec30b80af034603fc73684e1085502be1fd8f8f015e1a740f4820307260dd47b6813102ae2f2c1e286a2828b050c11883110c4a0514348c0791ce61af40d3414580460d2c3128143062212cc30e809f0462094c12b822f044a0d240a282a31f1e080c1ec86470d961a4407046cb8b3a02d2348c52709ee36bc1e886911eda0dd42a6873c8993296c4308a41149229348208a5482870cb40a144058d9613247af41438462050c1a480230c4a1014096822504ae0c9c35e8721013206ac0b585611b7610a235ec4bb1d151a9618080b48ac319740e78aa90c9a3c3c1dd44058696027c202823100460d24209c32903df104c28f81ef158e1cbc56644138726104c43243298652298a28fc89d0dca225a098c4eb09be10a42468f0f0a3e04c449f82d7159910162b0814386920d2c04f80230c4a3e3c1188733080a04b4196869d05061a740f483930d96164435e814310611a7634e8860880b0d2c1188733013e008c1a48405015d12e625c86a48e670cb41a5809f0462008c2bb84b30c4a0c9c30e85270a9a0f442394405880a1bfe25c890110ca3a5c566440591a6292408384048d7b2714508891d13fe1af450d46cb93e62a8c4998cd7145513962a682670a522b621ccc245073213920a1c10700060da403f8142815f2274435889710f202bc44946a191fa15e447c469d9246234c520874914910f1634e857914be0f144a3469d94b60f144a245778aee296a318ca9909de2b0a2d4ca6314b61d6452f45a592922f7c4a24577956623e451c86e114210a0e445881105063a5a2b7c38b0edd136e4698861149a292437f8a54880b101449144b98972066e0c0819b072512f60c084b98972104a1cac901147e22741ca8a62897307a414144399a1a394c32c43298652296a209c39319f224841bb891c880b234c520876b17dd0da64918921103e22941b48936878b07a467c439586d22aea1b0c86506c10ca652f8a41015e2922189c4410b4d016e2d1805b0b490bbe315830d174d0a0e42a83771095066e0cd881e813f08a404f414d895210ba098cba919862f8c0ac8d08813f08c404f40db8cba1cca04fc09f004612da04fc14d0046022406d809f016604c40e0828309d60ad43198887153601bc20484e28167008c2ed853b04362a6c2bb802b078a16a474080b28507008c04480db0262053404f81c116dd027e04f80230112176c29d80db0ade086e29d85db06c6168c1418fda813f008c04480db0262027a0dbca0f0afa282a04fc413056a18b4319809f036e0c4c38182ef0afa086a189c57f0af641945628ab52076130436542b58c4e18a458041b78d3a15fc2be8a568263008c04480db029a06dc28b8131065e08bc31841b78476008c04480db029a06dc13fc12b09f6077e11284b8813f28d404f41b78046022406d811b082606dc350878309e61fec52841b7836e077c13f843920f20e4c2798377140109fe15a87fb0afe09a62798ac483bf18cc38386271406) (ReplayFast.packedGroup 6 0x80a1c9c27104fa01e21bfc3750cb21704291838f0bd906ee08281eb03750da61b48db9142d0da600789b286cf231408689f285870b0c4d64015803a40da003c4890ac6424c6138015000e153c20340c181823d247ae436183f602d21a4c4711cd234b21a0c6210cbe3f4219fc62702110c0e181845713e613bc504433786ce17e2197c1e901110cae0af816117d5084e109800f04690ca608088b0864f0d346f4431589660f941fc853c862310341d7430388ae212a180c0330d1905965e58c9d0602159c0b28bba8603327436a8ba485f70f3422042e98c8e0eca07fc027003608d2053c0ff014d0ab602982ac858f2ab48018e4715950ab610582ad076d0a764b987f084ff09fc3e0412f89ee0a7409783ef1c010b0e4dc857913650ad60248234853b100c359429b86ba0eb210cc65d0e4e17da0f7c1ef03d2086213fc0970a3237cc13f81d2852308d410984ca84d3068c1b941ef97b215fc134829103dd0a1621f802c84d3151c0558bd90afe0f9c17d828517b107a65ec81f717b200fc2bd857f0a8e0a6c0f781e904d214220f7cbd9007e41640f7429b81560d3432f853f1a0d07be2a381ee852308ec43942858a8e1cb40f7428385e205d213fc0ef1a51098e17387be84433464358827d0059045e2c584f1084d03d608b80f51449086e3748175869a05d209dcf3308de3c9a059c65d0ba6078c09d80b30715086604485d31e5502ae2a3800f015504c601481a6815702ac10c813117b215fc10d8db904fe230a10dc38d05a20222098cbd90ff638e4317862d1b72280c5808e4b063e0c9440b860b020215341e88130843302ac1c68bd904320882055cbd904c6087c055857b050609fc6dc821a850736e44e740ab84c6087c5ec857b0afe02ac44c827f807e35c418f8db9060e1e342ea40ab807e077c31683251b7204140558816843f2f6401f81f7043d098e1318bd9007e15fc2bd827f11a20b44467427f807e07dc06c87911e220ccc464426384c615fc0fb88b284c71c1c45342398c4612cc31e90451cba11e401642318cba17da117cac10afa416455e4229849e18ca112cf77130d0886044821fa0b2249210dc08905a2273a10cc57b011216ac10c857b0b56003c2cc8059115e3d1c4cf4219801e16644b842058c6607de092803e83d307a443941ef8afe38f44a141e989d612cc7d8819901ee1e320efc5ab0ba107365bd86328397150438241c9869a0cfa04ac01f0129010e0078f72802714640094025808600920e0c4c30c6d06ae532805083370b2c1d8418da0ba0f320c5c0bf093105d60fc83b2827b04f40c6416d8cbe06420b5c3f107be121a0abc3df08cd05161c2865f1fe23b8209fc3c1023d03ae29d816d01d504de5118435145903ae29d861d079603aa099c881086a21aa098c4fb1b5d04b607085f0824f29dc559843515a5048e5208a61086a293208fce5d05390116022829a822f13cc61440f981f218da088c21f0391041e32f83871e2d03e615a863281eb13c442740b38b6e02c417482c30fe20a8423685fc815f102c088409f83c6174c1c384cf1a41027656188f903da296a04cc65f0eba0ec203ec5c9007d008e2b88342801f08a4312800f00460c4403e809d00462a6c188800f01321e447fc409d813e08a404e40a395220f4c538409d80460c44312800f013a416407c409f8c4a003c011831100fa338c1248229013212ec25a8d68813b003c08b8023a05202741a4800f00460cdc6f14023813a008c195800f024e189403e83c88047008c04e83491d821d7c1a48ec1001e0e847d6409d8452028c080809f013a003c0118625020e02bc0598a9b00fa14bc2758699039627fc5168a4d126e335c55c40af813e041c05740a3813e02740078023045208c408389f5023e02cc54d832f028a1a64297840f060e03d427587631a9a0f4c12580a30b21047e083809f045202be011800f13ea02ba083c09d087a003a04ec229013e008c00789f5020e18940578225046208bc3c88257064e02742eb86990a4e047c25583d107a610342ef842907e61642083c2290046003c04f82310f220c9c3368527020e07341e8854d0289047e2a6809c820f1bfc11d892311a6288453086871481028e30c861b118e0f6c20585c108520f3c24689491f8e298204ec9450262181a035c21b0cd1003e814809d16fe08a404e800f00d601e41888e7b0a32008c31282a301320dfc0ba400f845201ac1888625001e0d24051832f0546088478d400f813e08c4011806b020e047c00784da823f0c443128690801f01ac1888625054608c4083809909760894117870f013e008c091809f0c4a027403580230a3e08bc11282030622338c12b811f06ea1e847b687530b3e055c32c800f078a0f4435186668247048c10c8d3682470dd408fc19b052101ae114809f0246008c118814500d608bc1e484e507a210240d2406b8462008c04e806b0ada027c08f4123813a01ac2b6809f004608a40e083490462047e0f7812c81eb28fc4a5886508ca2b6a06dc3cd08f501ae04e81230cba047c011806b0fb6128403784ff060210b410284e7031501ae091806b024a036c118816a80d7048c08f8023013a197403587db06021c62035c123023e036c011809d0cba027c25080f500d614dc19740db8246036c04e413184c6296a091c09f004608c4091412d94b6)))) (q (q (q (ReplayFast.packedGroup 6 0x3c401640618072197c2db905f0e4900e600b801b001e00941f684f7047612cc311803900c20d440598089029902ce1a380b280c300e41a8823b002e00e4030802507da006c1aa83ef07ba13dc259862304060a1c6d5815109a2331408f80b30c1204640ad8e5d027e342c07b802c823f0ea41a3811e82a316dc311849080c308ec0304039847600e40a8806181560224030812e82a300e400b800f004a0fb41e8801b06d205446c78a1d179211b437a41519b1e109a01cc017003600941f6800f09ee12cc01c814d935a224c5088309064204ce080810504c223e201cc03900cf093c56082b1157900e6127863509e610fc319402588e612cc00d84f7004a05ec323863b06aa019c11b8039073a1bcc1be8d8908320eba01cc22d004a006c0bd86470c760d546af820300ce193411b84f704760a242128e690266123c300845114f2323c6d68e13085a382c70c80390a3a062a099c4f7085d00960078025029e129c392402588e612cc00d84f700923074076822d1abe05ec0338555046e08ec31182fb0e9e18fc3238051058605341748fbd0fee009432b8451026626020a6c257029a10bc06e832a82670144121842709e61e4a033c2f11abe11cc27b801b0aaa0a542c98255009205ec32384b3040618ec1aa800f183a03b403383c882330d54101808902660a1c6d440a791b22604205886a803701bc31e801b08e6046436340618056061a00dc4b308f23a6427b823b0c460fb41ee801b0312018432384d1030e054426a8fb104e6152c3af837b0f7e06a4053800f18ee0e2c1838659053602ac14ec24f0c6611bc6dc888485371704007831f067509ce27b8d6282a308ec1ee801b00c2061c26884b308f213dc01681511ac608ec00d81891d32188c1398275016509ce2d8805b0b8e0a720c3c5b10a86061a030c3dd044601820c4c1890036191c193823f83fa13320c4c01b0b62188c730418784e60c4a00dc23f07ba0fb425984791d3213dc3118187074a388425c8fb10035061e1ee84b308f23a6427b86231cba00b4094829b02a219343238f7b1f620eac208818703120eec1a6875f0add136e08f800f063508fe1f684b30c46397403783dd1d3213dc363812902a241147d88187069a006c11f44d582a200b225cc4b900590cee19d89808943128446c44b5863e090a1e4c3c91e2201421d5c41508423dea143c3ab050d0cae28a832b09690b1e1638a70865f0cbc3f2447789d6103426a865f020e39bc26d811308ed136e20684eb00f211dc74644d58c361dd2269c65f05fa3f4a266c7550205132e588864e8993143c3f244bd9dde090a25cc1a71ce912d65e681691a2112c64338891110621ec7f2888e895703dc6c0401b804e006c743870e894321ac4c08a6d0d8a288a24cc00f084d1226799829e88df250c2bf81b688db10fc00782c30216115c082810108da143c06c446d8a1e119683388f888af13545498a9e887f0d1444a888d071315fc1b4436d87120db221ecbed101a344a21dc04d008510e64db808886b712541bf83908397068c0e5835b014a16bc34586530b4510b670d8355801e0d521e4c00f00a236e441b40bf80620f2203dc0bf00f5109e0a089b8882713340d443fd99de18c211bc4f7046d0ede01c83b687e314447a041c584ea0e141318d35038a0dc2121c243002e2692121c24307e2267c313863307e2267c2be812513450fc682c824384862552097c4b3025d0a8e82e82a287cf0fb426e429f937a003c6dc8960817302e414f87fe87cb1aec055871e8677174c16189b9037226920a4c14913710a663aa829885a3041447941ef9b72014610383fd03de20d40288413105907be1f3850303dd081e10381ef83de20b2103c3e5040e20cc361882f05a20cec41a43e585a220d410381f710650b4610386611065081e10380171069081e10381170c6e00fc2be853520ae20ba103cfed084d07be02888350cb63a3c02884fd1069014619781e900a2204c41181ef106615fc41582d71ac217bc28e8cf883df07bc383882080a3014441981ef07e20d1c08d8e050c6507be2bd82d080a318b40f481ef104a20d434188350afe0144413820710550146414882b092a20d42bf84b300a210b421c86450c8e18e421886f11a920f92028c5c10bb640c40284439906a15fc411842d0cb20dd474b8e331006204c2d88190885b00fc02886330c6e181408b823b104a391c41442d185a220ba1efc3df0e1d109e116842700fa209441584951006204c2f58eff0b8209747a08fc90b1a0142213c8251056125440183d1045a37dc40944139c4a20bc31386330afa15fc4178e251059103e1968d3288171bf44f2440791fe23ac21a88d8826704cc44d43378b560cdc7a04147828e0ea2201c40d033213dc7bd4141828219da1c1c26d07060dc20a0c40302822f644d54403880602ac4d5840587da01f2201c4031fda26aa201c9a31d3220cc27986370a8e2bf444243fd87e220ca1fccf2301ee1af21f8cf3d096e20d45f383e7904e20ac00b8c7f106a38f441043e58c6e20d2049c4ad0125007e015801f04690b0e44282c2879f024415043cd801e401a1e5c70908761b3a1dbc48108a60eda1e4c6ab0172354a1a2c34520ee224a1a2c57b06890f1609c813501e6134a1e1c8730d450ede05f908301050eb658b864e874707b470f43958306) (ReplayFast.packedGroup 6 0x8ba0c4c1c9031204640c4905903d2003c127862d0c6610fc44281b70dfa03620c4c1e9001e00fc1eb84eb0312130c0c5c4b302ad06260f4803f004a130a069c65f0b3a034a0c3c2bf0335036e1e080da82f7165408d416b869a214c03785d882d33b3c22a41658fe2088c7bc415f82be2dec31a89b71311057e01f81cc82b7003c16a41298cba067a00cce59025214e400c84dc82af188c72e843b056a135a03ac65f1d1a0e1403c859d034e3d8c03a4151971e10342578fdc829b003c720407180e20f2a0a4c071056d04fe038845c826b01c4347413380e21b32098c0711d69049e62e818500c5044624a8fc70b820fc2075d0510c9203aa057c1f90e2d009e01380af02222aec5ea8aab149613e45428c770a0e324c43f4111804e02bc330800f0f8902be057811104ca07dc00781e903fe264a088c089024a02be007903f1331009e013822d004e02bc0668025154e2a0c27685be8213125429181e50bda0b3c38a4073870a01cc69a4027804e02be00b8f6b0211009e0138109022202242ed80ae82232f6c044811113ee1c1c2be9059155d0446044853508e2256c7349055015f36e409940278212005c0578111070a009c1138126804f0e1411382330262009c2b882808267389c4fc41318c42197c4db85ad0a6a193c4ad851a824f05ac2e48078823b16b429a85c902860fa460141119e2236e44dd40af82222acc057870713ed02be01f857d015e2aba088c1e91ed502be32f85db0cd2415432c80af070a0d8a084c00f002e266c088800f007e15fc2be81091326265471283488223005c007899b022218a44a94111801e005c319899a8213003c01f857d0bb6265207ec26b065a3ae207bc0f7041903e60bc8d1a80fb10fc1e18b3307fa15e41b440778486276425a407598ce06a2039c38504c63cc4046875480c7003c0288db9109501264c088b500fe243a00ac257065a353c024813501de01cc09c8063002a0d7473c83c50c8e17243a085330c9a0404217839d04a6092477c80750cae17e403b8325040d01de0318547065610141b4807700fa0c940a4407d887a057c0b48bce80ef0ae43a88077080e01f46df81b11b2501f62f2855b0b0e2fda03bcc211c5217942c340759fe60d52039c32d07da04e2038c07301f201d403886290c6615f482c87dc80e301d403880770f2a08b46db874a80ef033407c407581f201dc03a80cd0f2901d603b879b00e601d41ba81e280eb01dc3cd878f00e616ac29a8d0f1902089c03880751d2e3a6c39f81570e4501de039812501f2003c6dc814080eb03e403880750efe18a4319807300ee0e441ba807d0f4a19742e98ead066e1f743fd87a280fb03e403880750efe18a43198073071a15fc2be87a30fba08b4035407780e601c407c82cf00b21e9416b857f0e9a08b43d1407580ea01c4718800f0b761d82039c0f900e20e34044407180e203e408881e90f2a18a4102807301f2044403881e90fe501c6007807300e21ddc6dc879a80e3044407c84a5201608b4038803f00fa077c72784111dee1f747ff80fc80e30444252822d201601dc0388075021236ec63e8443192d042608885b3044e1994116807700ea0f8c08e84491aca379a039c0f9022201cc0f486350212049c1a6806f0fc613b411c87ce824f1e5407c87311c9a1f8a084c0f900e618cc2be87dd0c6a042401f86210a7613ac0bb840d04a101ce07c86290c0a01cc03b85130f15042607c85ad02110476088811985fe0162088c11d1b721e0207cc11109f2003c039807701f21db4386812681f3046407c813102661ca437e8786826733a43ec87b119261caa07cc0f900e601dc3a2870d0e8504c62808110824f003c3b440f9824e1e7c0938db901f1049e08c81270aba196c09887d9051e06443e48c9306a61caa098c65b001e01cc03b828f032204c46dc870d0f0d04c603980770e1a1da2093c7b1051e049c67487ac824f196c0c84123888a0184220411f9b0a0c6414c411d801e1d9208ccbd502232fcc3ef40fd80ee01c45a58c7481f3003c3be40f188ae03e2066c5470c5a03340788bd9007e049471c84ed01fa416422b40fd819a03c471c84f317b200fc0928547015615fc74c8afd0a1103c6007821e819b07a425b8bd90ff600fc2bf9059158902ce35f88e6814f2c5458785e71631027e4d6898f0fde12fa04cc4890485018600782a28073197c2ce82e7016a07f438a40278d1604c41b840258966188c11d84f7003600941e883ed07de003c01c8afd03320c4454e8403081a009c32686471a3612ac07b84610c0618ec29385990132022403040999cde0b9c08882a1091e0332030c35504060a1c6d48d5b198a049c0918407018a15240538397036617a422c4039807201840f4801706d214a481c802480c300e403085b1002e003c01283ed003613dc259862302da398404f81c501660a7456188f903d60262059c43f0452224a04cc9ad11f22acc51c81331d49018601c82f10072197c01283ed003613dc259862307f213a4208841500c202cc1d88099011a198a059c4b309ee098408e8623004a0fb401c83dd037a397426d4061804a13dc259862300360fb401c806107f213a420a865f001e0fbc1e8823b096202cc07e81650a0a0e6c3b740b3807212cc32f802507de0f741f6823b0c460ecc199854b02221bcc72e813f07b2)) (q (ReplayFast.packedGroup 6 0x19cc14486e70eb60ad47068b0509962d84145841716922d9c16084c102ce2a5c5528877116202aa017c02904b600ec31086110c92189410882c9005e1d6c14b845f0b4e023c2f0402f8592084401d83d10052192c31086430c4619243128091015a08d422182b5005e2d3c5758b051692132c14580b9035a069440040ad87a200a4311864905120a8434f80050856155c2758b69016a02dc014861f0c460fcc5a78aeb160a1a0401a86750cf63c2434a80850b0616145cf80a281230914047c55700522d3c5758b6116c600d42b4403b8052192c31086430c92189412d856b0b96084401d8b05169e2bac5b486810bfe19d420b8f0916ce130426582b505123f0c2fa869f16c500ee10886210c4a1d6c111803a811337cc45a407596be11ac582407399c22c4a030c6210c3e28e41bb8a5a805300a430882471ead00a630f802d06d21c9c31086250052017616185ff0c3e01742bc8a1d0c560c243898aba80bb187c310827680b736e44d6405189be10ba016c623000900a61298b68800b0144002802d0052003c092805b01562a2202dc62d00b6017406c8ee708ad016e0558224805b08b408e82270b5a14d43108d0f07be1372014d05900a10016028805b0b5a00140148176800b0144002802d1cea016c310853504661c3a016c02d0466016e030805100ea4164066805a805b00140d180cd00c2014400780a500e608842ed8755011e00b4310829c80e7014400281a300e6214c2e4862107820dac0564073819a0184002807300a2003c109823500ea0c5c075805b849e016c31a402d8a3216bc0d181cb04fa0dac06d802c80e70144033c0730f7e0bcc115806680e702340488067823e068c14c4005800a08b40028061019a014403380750c6a18a412785d513ee024c08d4067819a0184028905900ea016e316805a800b18b40308051019a001403a817b049e18d402dc0730e0615f4560400580a214d4310800f000a17241a1901f12b63e7a002c051001e02c42ee806700b6022431085351e8211c413c81230a3211f414289fb0976187407d81d5000a1722044c00f00a21774033805b00c203340bd829c80eb03340e0405b8b62207413787b700b62efc3e0804d1a61019e02885dd00c21fe4033826f08c5019e0288171023a01840668067019a093c030863500e718b427680f080c304940284059815601440078023121225bc456897b07ea0b3c16b805902810176055822880a3008c04440418e2a008601081fd03f2197c365402180420104012807480832f54011838500420794007807500823be40a780d308ee148412188f3079a400c6bb40418042197c1c2807517aa079401181fb05f2044c17682c70706063c36384091516009c2758e9d154a1494535402197aa008402881fd0046010403140518cbe176c32c839b0e6d0106010865f0bb619641c282a5020e0e8411881e50046003c26681fb00c2003c0aa81e5094208c4057800f03ca387c02e402180820d3c011834d00c60e6c0f2800f099a078c34d80b101aa07ec06780dd0b820144039802100c23c940118eef021202be50e86fd1201018621382431c3e2602010c023001e0e6c34d806306d2040406286bb0c4612cc209875306e2186407b869f00c202bc4c080490042125482640af820204143d488d911f20c54010406185a2090a028c06303ca003c028805d955a0a7c12186c511e5014600781e50942018c02e80610d76014427780b3145501860078623004a12cc0308dc31f3e055a02ec00f094213ac27b80518d76149451f89011d4a2aea020c0510082089c349805d04b5010632f804105e22cac1c3856500a303542664041804615741b481250b12003c1c6805100ba0bac6f780af04b600f40208c8f046a084c05e82091bba2ebc1ac40af84220d8c3ad8baf128a1ea44a5405d85fa1332028c1250aba08fc236800f008b0c9416140038eb60ad4001402380a208b4028802300ba01141f4806d085e137c214404580ba01440118045068216e431083e91bae1864781847480bb014401183410cbe017408180b5030e0724100405d8946008a022c0230dd60142011c05100460114119822700ba1884007835d01ea1874057831b07da19344fd84d881eb14cc01f800f03fe045a057c023008a0f9c028402380a201740118621001e02ba022c051023208cc113804500ba197c007813b01ea01bc27f813d054a07f412d84a905ee0e6209ec5d9027904ee02e834d01e90466022851b1fb2014208bc33f02bd0116028805d004618840078045022e02be2d68535028606347cf404580a208cc02e865f03f205d41a6804504aa0464326813b0e3604540578184827707e4310800f09ba407c27f816a822f014402e8227046603d4310800f02da145c1ae85530aa213644fd8a4681eb00fc0078637022e3c4407a405d8cbe04ec03c805d06c2051209dc0510cbe0e1432c8621001e104c7378e8d1cea0c642d6864f0a361adc2e440518312197c028813b043600fc1978636827701440f48189007e18cc57e824e8233074c79781d680a307a40cf800f0322046409d89571c9a0724028413b833207a40c489bf099a07240fd84d310860dd480b813b0a2e27aa0cfc18903370e1426984cc833318a40c881e9031218b431a86330dea13b4080905909923a6422b419183d22804314863303ee) (ReplayFast.packedGroup 6 0x1c57a80cb09361be436b82e1071a3a0a022c03b0c4601140028b28808b0204022818315d501160008aef000e2bd4022844b089a2bcc0038e690851011601d800715ea000c572805300122b8c000802904b610bc1a6817915c2076c09f8afb0cae2bb4450833513a500ee004800700762bd201fc0050fdd00060038af50012000401dc5e915f10006004804d00762b7401f800315ca0a9c0038af50196188431182df0da21b6478486ad008a088c000844b089e2ee438e8af2800300a4324803b000e2bd400480cb15ba013401f800315ca0a9c16f86d11e121b64356804505423d54042871108fe000457d8af30aae1a7a022c61f0c4a109c31086231f6624c44a5844b010e3b9c24f403f8c420a24145821315cd00ee57c803b000e2bd40238af308fe00240018ae5054e032c31086230bd23d5416f844b0da613d477883bd15e2157c1dc403b808e013431086490c4a0a2414883d1000e2bd400486210c3e2be42f4803f15b6099c56a4037838e04e2004c00700522d5c5748689006e19e433780030076002402281ad169e012c30f80290c4218445ad8f57087d012e014817f02de05f45ac8b1b01922cc2022c009000e00a45ab8ae900062ce4344803b0c46189409c802916ae1a245a7817f02de05f45ac8b1b166233840ed839100d10026003802916ae2ba4344803b0c42187c3118625161e011402a83e5000e00a45ab8ae90d1200ec022805516062c3c01b86790cde19d4784805d0156022c0258b5900122d3a02ac029160600dc33a8f09035a1f0c05f807b16a6112c6018b54808b00a4587800716ae2ba434480550089017630f86250c46001c0148b5715d2000c59c86890076022c5ac8b4f02f20d3458d889f19c20e4202ac00700522d5c5748689006e19cc76e808b00522d3c5ac817903062c6c67e8b308097188430f86230c4a109c54b810d11ed01160148b0f0076188430f86230c4a0f940148b0f006e19cc76e8f15009e011458d8fcb19fa2c9c0df8b30808b00a45a78b0f008a03e40458b58808b06b40148b4f161e3edc5938d4501ce033c7e08b5103c2107c0a48b470e722d7201dc0370cea3c24014803b161e059c0ac8b5909c22c6a01dc1550052188431186251d7604e40d6803b160600c43f3808316a6112c025403b82aa188c3128139005240940e380ed1662057458d403780521884311862503422d4c2f980651eb62c0c0198155161e2d3c07e8ebb0272025c0254003842200ec001824916d1000e014800304922d3a004c02902fe060c0bc8b0f16622c6c01b81b5092a07ca001c007000617a402a40038492000c1558557008a001c5b2805d16d61c0435a856b0dce19f45b08eb300121002001c045000e090431280290d12188402a805d0dc61ad4369867d05be3acc2f982890066000a02ec5570b0a03342c0405584922d92022c24915d500be2bc8388800f00a431086110c9218940178007009a104403a82490ae600b402e82910b4e0a24137806116f22df457c8b5b1686015424280c3054e01145b983a1166e07741c78130808b00bc00382490c2210442b9802d0c3e0da432b804480c30a5c1e885ff0c4a188430f82c306d2192c19c8ed31da20d14194846480bb001c208802f0492187c3088573005a0da402286210c2a190c31185e105960c8c02e841d015e157c5bb806116d902be003802f0492184420885730c42187c02e841d005a0da402286150c86178419182cb0c462cec5a0806180fa0d34030405d805e001c1248611082215cc30f802d06d201142f082c501620f4401486210c922d6c5a684a908d62c24150828b0b49011659e8f90800f18843088007015e01740228f5708dd011602e8045011638f202ec007015e188430f8625012201741b440618c42187c432857900c22842057c249005d02463088f568103022c57b40458102001c30f86210c4a0112040c02f081a024201ac6210c3e103421f4007805e00a432586430c4619243128007082e06bc57c8b5b170a00d404083ad0ce219cc33a8edd1e1202bc13580ed01de2c8c596816103de1902057c34d1dba00a45ad816f164609245a1817d166e030c0aa8ce116e6076c311814b1f96038c596840f038637ec0d68b09098a2d32040c007082e022c5c24007805e00a432586430c922be42158b5b16ea2de401a83b501020eb40038b2302f2092405786750ce102be0148b5b01862de432586210c3e188c3128b430d722e240578b4d0cd6038c1068d1b204e0f92057c61f0c461a9c056c005166e058c031408180522d6c06186210c461894124817f01fa04e45a1826b051206b433880e30cea19ac7848b4d01020a5c584400796f2001c1248b42800f05640148b5b018639ac3398edd01ca001c2348b890cae2dca048c611107d01d63108623077e116c1fd402f805e00a431086490c4a2bac5af809104222da47ee841116c201d42ab855916d60b242f080ad008e1a7c15040ad95d600a45a780c30c2219245b185a7052e2c14018824c80eb2d7c2088b6100522d3c061864b0c42190c31186490c4a01d427a83bf16c60c041dc84cb0dde3aec33e81551c5d01d60148b4f01862d7c22d80750d2e2d8a048c02904b5023e153823d0ce100ee3218398805f00bc014864b0c42190c30f86230c9218945a78aeb16d60aac01a825b16d208442f2868118f2))) (q (q (ReplayFast.packedGroup 6 0xa242ca40cb8122001c06985c10196197c32c808f06ea1a12065c4270512032c716809c81a70a240658007206a015439a8e250199028624a80aa80db034c0018242809700bc198824280630c7405f81ed1d2e0e5c1ba8f6904ba09d4003822d00aa0b7481a402d8dea02b2015cdb900fd008601880210cba03943f0402181ca008432e80eb0c01008607282190cba01e42da802100563a3c1d38395005a3e3c393812d0bf500b6072865d00560e9c12c806d0be100ae072821900560c5c01085b50b661e2403c87270bf617c403689a1001e3e3c2b28fdd06aa03840c1842e804316d43268021009500ae07282190056268403c80a1005a39c2050c0e50f1219743528dc08057089c015801d0f12039410c80791342197407586010bf619342da80a10be201b407085650042080c0c1817d085e0f641fd40eb8f121a92072c789099d00b60d38e3f01f63a1c01640318cc200c409280068063003c072808f012200c4045802713420334315852d095a183a018c031001e04a427b818a818b003c07180908063003c11680550cba2684066852d0b6e0bd43ed85f90c02129c2e085890062059428b8ebd0a9a0314788803e81cf0c2c184807281cb3c44071cdb900e50376047809100ba335c04e40d5878e035206dc31904d102a605780ab207a02a206cc6f5010d000e001858e80ab000c02a40d780060532024c00300910356001812680c7000c03140d3800612f2067c00306cd033600183688197000c60b40c9800635d2062c003026d028e00180a28187000c1a540c180061aea05fc003113d02f600187788173000c51040b380062952058c00314c502be0018a6a815b000c4f240ab80062602054c00314e1029e00188d8813f000c452409d800625d2048c00312cd023e001895e8117000c4c7408980062752043c00313e5021600189328103000c566407f8006282203ec003144501ee001892080eb000c51f407380062712038c003145501be00187a680d3000c48e406580062872030c00311a5017e00188ca80bb000c487405b800622d2014c0031189008e00188e68037000c55240078006003c4974005831e07440f28e1e8007006c02d8005001e03340118007047622f448a8a0113ba255c03f81bb000600a202dc005004a001401180098a2e12cc0044023804610e4002401b804a0012001c01b096611e4001831d046a085c10a866c800702ac003800280b300841cf405785ae0d6a02aca11001e016a029c2d9004d000600080da80a3000402b404f80020f82026c0010bad012e000859a808f000410e404380020aca01ec001213100ee0009080806f00046d1403580023692019c0011c9100c6000864e805b000430e4011802209ec69882a08053001c421400980023dfc0214007800e08ec0024007800a00946dc80588007003c4ab40018002095c00080290c42188c5a78b690006108c20d842111be2d945b08b5f019617a4240806f03ea1bb477886d70dee0af424e844b08a621a4582803d05120b7c17182a91d35000e000806f16ce2da400080290c42187c31186250c26067480c80ed09d23ec420c88df00f9000600180010052190c3248f5302a617e2001c0010052190c3248601094e0ffa000c03b006200b40b9818302fa05540238029000e00043448009000600cc0458b8116822c842f38b8719c2195c5b8403380521a2458680a71616195c039402d805a001c0048047007601440018031069a187c019804b05a60004014868902aa3d6c339804f0c4200dc5618035013a079c0998493127a2c5408a86c6806f184430f80368097187c312802d12ea1bd44ea4033807600c41a6800702aa011c00080090006188c00280510066187c01486890c42012c144804d00aa014c13b40558202188c310861f0c4a090c04581ed0112027a029c7a9057617a459f8db9011d014667d8b34809b3d6c33d86d70c3e188c312815b12ea0b6c08680a9054e0304597404b8c3e184401a80378f523d5c1b440358c42187c3ab4031808e001c0008009000600c401a861f0c4600dc2f480ac806f1884308861f17063d5c2364035806200ec02380070002002400186210c46189401b8b35162a2e0c75d813900be03f4076827f163e111c0ae8034806f192c31086430c46192431285e90bce2cdc1d68b43171204e402f80fd1ada03b40468b2319b2054c5b94031807600040038037009600c458a404b8096001c01b86210c3e11b45c1404b80060242018c0290d1218843118625027203f40d681c7051200c458340378012011c2f385e9007600a400380010d12000c32586430c4619243128b431712012c33985f300ca2c2401980370759012e76b864b0c86192432b8b7300960eb401980650cf61b5c15386210c3e188c312835507ca0e340fd82db0e720a245a680ff04163c8c06b8b22809700a431086430c3e188c3248625027203f40e382a1058a044c1aa4047808e187c3108a1d019a283a023c61f0c4a01166dc8426806300c4774403b8052000c12d400195d600ec0228adf0002001c0bf842e8077011456f800115de001c57a86230c4a3aec01d8afb0906011c225844d08822bca01dc007000201440038af500062b94029800900022bbc01d804515be188c3128139035a2bc424083b70cae2b7457681c700e22b8a023caeb007600240018ae5054e) (ReplayFast.packedGroup 6 0x47888027000a003c783808a800b003c005803f00aa00ac00d809d015600f40138435000e001401d400b800200ac007801b013a008402080ab007a009c1fb8007000a0174016800a807b003c010802f804a109a016c021001e00f404e402b801e00ac12140259e22000600080290189006e010800f084e010c0554001805e001c000807d002a01c41168d2f00a9000602c8000801b00840494001802a009c007800d0002001c00d84350049006e000800f001a00940008021001e006c783806d02b60e8c0114025804a00b2017c22d005d0116039805f1af201c2017c055008a01f4025802f019a0d9400a8070809716c402a804500fa0a7c01080750c7210c400a808100e100be010807520b200ba022c0550042003c006809b009600bc022404b801e003415d8054803b00740008078809302fc37a8088805300a400e8078805300840148065002a006406486f4805301240258069005201fc7a28088809736e400c404980920c9400c40498032005418e874701810096057810d014d00660078017003207940a24019802e00540458333048614841a68c7e802f016c02e809d0042109c7a28242802b008427b8015081a005c1f6890a802f012c27b84b3002a0c44095802502a1005602584f7004a08ec00b800f009a0fb47f69075136e414c3268027000e05a402780ab0092006421a80151915013e3a7804a809b003c00b8055019a012c08087a901cd012e00b84f70b9a36bc02a83d100961b74066404b89ee36bc1e880170b9a01542068050808b0c74051403d806e02ac213805d007a0d5c1c6806b01ba001a01bc05d06ae032a002c08f0486022c010801d0122109c1c68037004e1aa4256800502023d941168054803b00742d68008808702741d1805a8077044402e40378a2e003c02180371e22022a01bc64d0012003c03b864d004e003c783843100760b640038639019a10cc0218e9d032e1464788809d0042191c7888427006e023c02b835b1c3e0dfc1868e310c56031c156833c8087009c28b864d0012003c01d80210c8e02e4048806f053e01c403a8e9d1e0e0d6c70f82d30866031c0ec81350b9e0382020c037048500ee007864d001214640558f1100f90076004800100f216ac020801d003e0154097803b20b2033201dc7a9007501060008079008214ec021901b0099010e00080790082176c0a340418042002402083170085010600080790012010402185430cd9010e00780cd00aa1934020835d0f521ecc213404180aa0334294801f0082030c2a64041819a01540178dea807b0b5c025403b81861b7201bc0a1084d00ce00085af00f1007e02186450011004e6dc80868017044402a4009804e00040048037011a01e403384310026186c30c83170b42169c01d85c104ba0dac019803d012e007c28c84870016264423d403d80260c640bb40338cbe00cc37480408027013c01e80130cbe00cc0204013800201e4027825d00ce10c40048037011a003c01080b106de02942e086530066025c0098045015236e404e40a99c5a36e402e40a5819a0084007847100aa1ea4051401380d20194009807e809f002401b900f06e500f603384310002002401b808d001e01e4010827b015a037c1828e5101a22e4405881cf007a11c42d0804f014a1dcc05440a5814a0484054c06306aa1144054403d84ba170401e809701e605da058c009006e403a056c001033601e2033c00900cd007e000800f003d028e0228064812f0334010800f00aa03946c5806900ca38b4044408d8012000403c86390862009c033c50b006f12b406b4009800201e400489b700a9004e0448111015900262a38009000300040098655006d004e0128001070a0dd41168067001e0034010802700aa004c6dc80ac802710d400980b10166056c040c3d30de1004e21a8ebd0026020405183910bca2f7a009c4351d7a3a6c031801b0b861bc447780cc80030234138826d00ce162406a85bd012e000400980b48003146404b85bd04e21e14483836b0002121a009c3a100263b245c840d5811a0974033800f001a08b402a80271b722b5c21a80ac811b08b402a80670a56036c1b8818f004e0b945df80e90c8a0f3c150808d0a8a070c32880d5059a02d206ac24904960352074c6590b821b24074406780ce001a074c0251d3a02ba00dc2d90035039e192842681c3039c19040958dea00a2049c6f500c9014682a8267000d004602d8051013a009c006801101210146013800d0122016c0ca865f006a02ac012851b011601440d54035801a024402d85bd006a197c2e280270df6022a01ac027013a0034048805b00230654354808e801b03ac12180e1004a022c0498c7f01d200340088f6f0f81004628c85bd012a025c11684a3006a0c5c00880b4801b122c00683db07d6128c23383a907260db2074c243004e0094045809318fe12b4010842701c2001c1ab8289017a016c01c809d03da14342858523032610dc2468497011e03a47d680cc81d33fd45d68397061e03a2049c2430126016c0768d7f013903b601c8ea900c5024e01380250116024c075c0e1004208b402a8243004a02ac0038027084e125401f83f681cb02ac0108427058606e412140e18042109c069c09b019a08b43d480548197034c01380cd01960384375805481c308ec04584ad01220bbc04740d38196)) (q (ReplayFast.packedGroup 4 0x8400180c90019000e004831d0002012400080130012001422580110006027c16b818119f23c446dc801c8007000c06980130002001c0044013801235c4008c0130013003c0008011002d000e0008021001e0014001801100120064048400380020094001802301b20f347a280850062006a001c003095a009a001c001000636e406740079e22017a001c001012a003c0008025098e0f4437a80070006009c83f8072800f002c0038029045a2e3c02a83d5019900960078001013a01840ad8d73001e000404e806102b60094306870a804b003c000809d001602fc0ad84c707a22e3c066820f011100760ee8325051a0a4c08782af0176020c1c086db0cfd00260078036800300740048f11000100260718001804a0004007809080030094004803300010096007809d011e0ddc6ab818f1c62097401280050f0a2efc0f28eec804b02740478021084e0ddc0c0805c80373c44022400380060262005c0630016042c667902b0605002e007800b01820362005c01d1e2201c2002c00f004200bc0058025001e0054008808b015600ac002865f173e0a0c63f400b801e009402e8005001e008421380ab002a022c000802b00a6001c26680b7017a0e340138e9d173e387c7838197032a13bc0f884330d5e023c099830d04be0de41af4005802a) (q (ReplayFast.packedGroup 2 0x178c0078005006e00a40484001800e00040078005008e146401a40078002001c004800d00f61dc400540078052001c00080390015003614480290012001c0224009800e0d5c00d40078002197c10d800a8007008400080050006007c0078427001600e4014400380ea003c78884268003008400184990002) (ReplayFast.packedGroup 0 0x30cb60002001c63b0003005400080070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30485 : (runProg 6 (evenMask 217) (s30485,get4 s30485 0) p30485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h82 h84 h91 h94 h100 h107 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u127 (R u111 (R u107 Z2433 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2439 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2444 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2446 107) 111) 127)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30485 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4734,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z806 u79 79) u112 112),(R (R Z5488 u91 91) u112 112),(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨(R Z1788 u36 36),Z6833,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2930 u116 116),(R Z7734 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z268,(R Z4881 u109 109),Z268,Z268⟩,⟨(R Z1072 u69 69),(R (R Z5761 u109 109) u112 112),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1984 7),Z6984,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3373⟩,⟨⟨Z440,Z5054,Z440,Z440⟩,⟨(R u84 Z1227 84),Z6042,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2278 107),Z7177,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3793⟩,⟨⟨Z589,Z5371,Z589,Z589⟩,⟨(R Z1579 u63 63),Z6674,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7356 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,(R Z4319 u91 91)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4784 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z5519,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1859 100),Z6870,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7806 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z298 u69 69),Z4927,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1126 u94 94),Z5783,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2068 100),Z7041,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z3427⟩,⟨⟨Z477,Z5233,Z477,Z477⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6218,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),Z7227,(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176)⟩,(R Z3990 u91 91)⟩,⟨⟨Z625,(R Z5399 u112 112),Z625,Z625⟩,⟨Z1641,Z6731,Z1641,Z1641⟩,⟨(R Z2766 u125 125),Z7440,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4379⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4806 u91 91) u112 112),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u84 Z947 84),Z5606,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z6894,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,(R Z3123 u116 116)⟩,⟨⟨(R u7 Z339 7),(R Z4962 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R Z5840 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z7067,Z2151,Z2151⟩,Z3505⟩,⟨⟨Z493,Z5298,Z493,Z493⟩,⟨(R (R Z1365 u28 28) u155 155),Z6434,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u121 Z2550 121),(R Z7251 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4082⟩,⟨⟨Z682,(R Z5426 u91 91),Z682,Z682⟩,⟨(R u65 Z1694 65),Z6753,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2825,Z7572,Z2825,Z2825⟩,Z4539⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4836,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1030,Z5648,Z1030,Z1030⟩,⟨Z1955,Z6921,Z1955,Z1955⟩,(R u126 Z3301 126)⟩,⟨⟨Z386,Z5016,Z386,Z386⟩,⟨(R Z1207 u20 20),Z5962,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u111 (R u107 Z2222 107) 111),Z7127,(R u111 (R u107 Z2222 107) 111),(R u111 (R u107 Z2222 107) 111)⟩,Z3610⟩,⟨⟨Z555,(R Z5333 u112 112),Z555,Z555⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6542 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2626,Z7324,Z2626,Z2626⟩,(R Z4255 u91 91)⟩,⟨⟨(R u7 Z719 7),(R Z5460 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,Z6778,Z1743,Z1743⟩,⟨(R Z2874 u103 103),Z7667,(R Z2874 u103 103),(R Z2874 u103 103)⟩,(R Z4650 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4744 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R (R Z5492 u91 91) u112 112),Z811,Z811⟩,⟨(R u107 (R u100 Z1793 100) 107),(R Z6839 u28 28),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨(R u57 Z2945 57),(R Z7743 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z272,(R Z4886 u112 112),Z272,Z272⟩,⟨Z1076,(R Z5768 u112 112),Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R Z6993 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3382⟩,⟨⟨Z455,Z5202,Z455,Z455⟩,⟨(R u57 Z1239 57),(R Z6094 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2313,Z7191,Z2313,Z2313⟩,Z3818⟩,⟨⟨Z596,Z5377,Z596,Z596⟩,⟨(R u127 Z1594 127),(R Z6710 u116 116),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2719,Z7383,Z2719,Z2719⟩,(R (R Z4338 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4791 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 (R u82 Z901 82) 84),Z5546,(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z6876 u116 116),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u57 Z3022 57),Z7839,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4942,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R (R Z5819 u109 109) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2080 u103 103) u112 112),Z7047,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,Z3445⟩,⟨⟨Z481,(R Z5270 u112 112),Z481,Z481⟩,⟨Z1317,(R Z6254 u28 28),Z1317,Z1317⟩,⟨(R u57 Z2509 57),Z7233,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4011⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z5404,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1652,Z6737,Z1652,Z1652⟩,⟨(R Z2771 u125 125),(R Z7447 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4427⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4810 u91 91),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u84 (R u82 Z998 82) 84),Z5615,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),(R Z6899 u116 116),(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z343 7),Z4976,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R Z5847 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7078,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3521⟩,⟨⟨Z514,Z5308,Z514,Z514⟩,⟨(R u84 Z1434 84),(R Z6454 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7259,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4190⟩,⟨⟨Z691,(R Z5433 u91 91),Z691,Z691⟩,⟨(R u65 Z1701 65),Z6759,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2848,(R Z7590 u28 28),Z2848,Z2848⟩,(R Z4559 u109 109)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4856,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1047,Z5714,Z1047,Z1047⟩,⟨Z1962,Z6927,Z1962,Z1962⟩,Z3318⟩,⟨⟨(R u1 Z398 1),(R (R Z5029 u109 109) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1212,Z5986,Z1212,Z1212⟩,⟨(R (R u107 Z2239 107) u123 123),Z7139,(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,Z3644⟩,⟨⟨Z564,Z5341,Z564,Z564⟩,⟨Z1487,(R (R Z6562 u28 28) u116 116),Z1487,Z1487⟩,⟨Z2655,Z7331,Z2655,Z2655⟩,Z4275⟩,⟨⟨Z770,(R (R Z5466 u91 91) u112 112),Z770,Z770⟩,⟨(R u100 Z1750 100),Z6789,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2897,Z7677,Z2897,Z2897⟩,(R Z4662 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4749,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z5497 u91 91),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u100 Z1845 100),(R Z6843 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2951 121),(R Z7755 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z290,Z4891,Z290,Z290⟩,⟨(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150),(R Z5772 u112 112),(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150)⟩,⟨Z2033,Z7003,Z2033,Z2033⟩,Z3388⟩,⟨⟨Z461,(R Z5212 u91 91),Z461,Z461⟩,⟨(R u121 Z1268 121),(R Z6130 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7200 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3824⟩,⟨⟨Z602,(R (R Z5390 u109 109) u112 112),Z602,Z602⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6718,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7391,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4345 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4795,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 (R u82 Z905 82) 84),(R Z5567 u112 112),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1871,Z6885,Z1871,Z1871⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z321 71),Z4948,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R Z5825 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2102 57),Z7052,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3470⟩,⟨⟨Z485,Z5274,Z485,Z485⟩,⟨Z1352,Z6306,Z1352,Z1352⟩,⟨(R u57 Z2525 57),Z7242,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z4027⟩,⟨⟨Z654,Z5409,Z654,Z654⟩,⟨(R Z1656 u94 94),Z6743,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 Z2807 126),Z7468,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4439 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4820,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5633 u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1931,Z6906,Z1931,Z1931⟩,(R u127 (R u111 Z3245 111) 127)⟩,⟨⟨(R u71 Z363 71),Z4988,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,Z5855,Z1184,Z1184⟩,⟨Z2180,Z7103,Z2180,Z2180⟩,Z3546⟩,⟨⟨(R u107 Z523 107),(R Z5317 u91 91),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1439,Z6498,Z1439,Z1439⟩,⟨(R u82 Z2593 82),Z7278,(R u82 Z2593 82),(R u82 Z2593 82)⟩,Z4214⟩,⟨⟨(R Z701 u94 94),(R Z5439 u91 91),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1712,Z6766,Z1712,Z1712⟩,⟨Z2852,Z7618,Z2852,Z2852⟩,Z4578⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4862,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,(R Z5736 u112 112),Z1054,Z1054⟩,⟨Z1969,Z6942,Z1969,Z1969⟩,Z3326⟩,⟨⟨(R u65 Z421 65),(R Z5039 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),Z6002,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2258,Z7152,Z2258,Z2258⟩,Z3661⟩,⟨⟨Z577,Z5347,Z577,Z577⟩,⟨(R (R Z1497 u94 94) u125 125),Z6586,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2662 u116 116),Z7338,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4290⟩,⟨⟨Z779,(R Z5470 u91 91),Z779,Z779⟩,⟨(R u100 Z1754 100),(R Z6808 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2908,Z7699,Z2908,Z2908⟩,Z4682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4777 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R Z5503 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1851 100),Z6857,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2962 121),(R (R Z7761 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z294 u69 69),Z4898,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u82 Z1109 82),Z5777,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z2052 u36 36),Z7026,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3417⟩,⟨⟨Z470,(R Z5218 u91 91),Z470,Z470⟩,⟨(R u121 Z1280 121),Z6166,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2394 126),Z7219,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3868⟩,⟨⟨Z620,(R Z5394 u109 109),Z620,Z620⟩,⟨Z1637,Z6725,Z1637,Z1637⟩,⟨Z2757,Z7419,Z2757,Z2757⟩,(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4800 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),Z5575,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1888,Z6890,Z1888,Z1888⟩,Z3116⟩,⟨⟨(R u7 Z335 7),(R Z4956 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R Z5833 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7058 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3498⟩,⟨⟨Z489,(R Z5292 u112 112),Z489,Z489⟩,⟨Z1361,Z6406,Z1361,Z1361⟩,⟨(R u121 Z2542 121),Z7247,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4042⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5415,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1672 1),Z6748,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2815 126),(R Z7477 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4450⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4831 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1013 84),Z5640,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6913,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨(R u71 Z367 71),Z5010,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1198,Z5864,Z1198,Z1198⟩,⟨Z2187,Z7117,Z2187,Z2187⟩,Z3551⟩,⟨⟨Z548,(R Z5322 u91 91),Z548,Z548⟩,⟨Z1459,Z6518,Z1459,Z1459⟩,⟨Z2619,(R Z7288 u116 116),Z2619,Z2619⟩,Z4239⟩,⟨⟨(R u7 Z707 7),(R (R Z5456 u91 91) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1736 u36 36),Z6771,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2860 127),(R Z7643 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R (R Z4623 u109 109) u112 112)⟩⟩,⟨⟨⟨Z247,Z4866,Z247,Z247⟩,⟨Z1062,Z5744,Z1062,Z1062⟩,⟨Z1974,Z6976,Z1974,Z1974⟩,Z3355⟩,⟨⟨(R u65 Z428 65),Z5045,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1223,(R Z6022 u116 116),Z1223,Z1223⟩,⟨(R u107 Z2271 107),Z7162,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3694⟩,⟨⟨Z582,(R Z5366 u112 112),Z582,Z582⟩,⟨Z1564,(R Z6646 u116 116),Z1564,Z1564⟩,⟨Z2667,Z7347,Z2667,Z2667⟩,Z4305⟩,⟨⟨Z796,(R (R Z5483 u91 91) u109 109),Z796,Z796⟩,⟨Z1758,Z6818,Z1758,Z1758⟩,⟨(R Z2926 u116 116),(R Z7721 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4735,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z807 u79 79) u112 112),(R (R Z5489 u91 91) u112 112),(R (R Z807 u79 79) u112 112),(R (R Z807 u79 79) u112 112)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6834,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u57 Z2939 57),(R Z7735 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z269,(R Z4883 u112 112),Z269,Z269⟩,⟨(R Z1073 u69 69),(R Z5762 u109 109),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1987 7),Z6986,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3375⟩,⟨⟨Z444,(R Z5193 u91 91),Z444,Z444⟩,⟨Z1228,Z6058,Z1228,Z1228⟩,⟨(R u100 Z2282 100),Z7182,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3795⟩,⟨⟨Z591,(R Z5374 u109 109),Z591,Z591⟩,⟨Z1581,(R Z6682 u116 116),Z1581,Z1581⟩,⟨(R (R Z2690 u20 20) u36 36),Z7364,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,(R Z4326 u91 91)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 (R u82 Z891 82) 84),Z5540,(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨(R u100 Z1862 100),(R Z6872 u116 116),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7835 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4931,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,Z5784,Z1129,Z1129⟩,⟨(R u100 Z2069 100),Z7042,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3428⟩,⟨⟨Z478,Z5245,Z478,Z478⟩,⟨(R (R (R (R Z1312 u18 18) u28 28) u58 58) u154 154),(R Z6226 u116 116),(R (R (R (R Z1312 u18 18) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u18 18) u28 28) u58 58) u154 154)⟩,⟨(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R Z7228 u28 28),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176)⟩,(R Z3991 u91 91)⟩,⟨⟨Z631,(R Z5400 u112 112),Z631,Z631⟩,⟨Z1642,Z6732,Z1642,Z1642⟩,⟨(R Z2767 u125 125),(R Z7444 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4399⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4807 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),(R Z5610 u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6895,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z340 7),(R Z4963 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R Z5841 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7071,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3506⟩,⟨⟨Z496,Z5300,Z496,Z496⟩,⟨(R (R Z1366 u28 28) u155 155),(R Z6442 u116 116),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R u121 Z2551 121),(R Z7252 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4083⟩,⟨⟨Z683,(R Z5428 u91 91),Z683,Z683⟩,⟨(R u65 Z1695 65),(R Z6754 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2826,Z7582,Z2826,Z2826⟩,Z4543⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4849,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1032,Z5650,Z1032,Z1032⟩,⟨Z1957,(R Z6922 u28 28),Z1957,Z1957⟩,(R u126 Z3303 126)⟩,⟨⟨Z387,Z5017,Z387,Z387⟩,⟨(R Z1208 u20 20),Z5970,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u107 Z2224 107),(R Z7131 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3613⟩,⟨⟨Z557,Z5334,Z557,Z557⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6546 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2632,Z7326,Z2632,Z2632⟩,Z4262⟩,⟨⟨(R u7 Z722 7),(R Z5461 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,Z6782,Z1744,Z1744⟩,⟨Z2878,Z7673,Z2878,Z2878⟩,(R Z4651 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4745,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z823 1),(R Z5494 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1794 100),(R Z6840 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2946 57),(R (R Z7746 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z284,(R Z4887 u112 112),Z284,Z284⟩,⟨Z1079,(R Z5769 u112 112),Z1079,Z1079⟩,⟨(R (R Z1998 u47 47) u167 167),(R Z6995 u28 28),(R (R Z1998 u47 47) u167 167),(R (R Z1998 u47 47) u167 167)⟩,Z3384⟩,⟨⟨Z456,Z5204,Z456,Z456⟩,⟨(R u57 Z1242 57),Z6102,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R Z7192 u28 28),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,Z3820⟩,⟨⟨Z597,Z5378,Z597,Z597⟩,⟨(R (R Z1600 u79 79) u91 91),Z6713,(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨Z2732,Z7384,Z2732,Z2732⟩,(R (R Z4339 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4792 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 (R u82 Z902 82) 84),Z5549,(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6877,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u57 Z3033 57),Z7845,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4945 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R (R Z5820 u109 109) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z7048,Z2083,Z2083⟩,Z3446⟩,⟨⟨Z482,Z5271,Z482,Z482⟩,⟨(R u82 Z1322 82),Z6270,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u57 Z2512 57),Z7234,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4019 u109 109)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z5405,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R Z1653 u94 94),(R Z6738 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2800 126),(R Z7449 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4430⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4811 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z5629 u109 109),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1924,Z6900,Z1924,Z1924⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z344 7),Z4977,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R Z5848 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2166,(R Z7080 u116 116),Z2166,Z2166⟩,Z3522⟩,⟨⟨(R Z515 u43 43),Z5310,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1435 84),Z6470,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178),Z7266,(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178)⟩,(R Z4195 u91 91)⟩,⟨⟨Z693,(R (R Z5436 u91 91) u112 112),Z693,Z693⟩,⟨(R u65 Z1703 65),Z6760,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2849 u63 63),(R Z7591 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z4562 u112 112)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4857,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1049,Z5715,Z1049,Z1049⟩,⟨Z1963,Z6931,Z1963,Z1963⟩,Z3319⟩,⟨⟨(R u1 Z405 1),(R Z5034 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1213 84),(R Z5990 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2242,Z7141,Z2242,Z2242⟩,Z3645⟩,⟨⟨Z573,Z5342,Z573,Z573⟩,⟨Z1490,(R Z6566 u28 28),Z1490,Z1490⟩,⟨Z2658,Z7332,Z2658,Z2658⟩,(R Z4282 u109 109)⟩,⟨⟨Z771,(R Z5467 u91 91),Z771,Z771⟩,⟨(R u100 Z1751 100),(R Z6791 u116 116),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7691 u28 28),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,(R Z4666 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4768,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z5499 u91 91),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u100 Z1846 100),(R Z6844 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2952 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z291,Z4892,Z291,Z291⟩,⟨(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150),Z5774,(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150)⟩,⟨Z2038,Z7016,Z2038,Z2038⟩,Z3390⟩,⟨⟨Z462,(R (R Z5215 u91 91) u112 112),Z462,Z462⟩,⟨(R u121 Z1270 121),Z6134,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2321 u47 47) u61 61) u173 173),Z7201,(R (R (R Z2321 u47 47) u61 61) u173 173),(R (R (R Z2321 u47 47) u61 61) u173 173)⟩,Z3825⟩,⟨⟨Z603,(R Z5391 u109 109),Z603,Z603⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6719,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7394,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4796,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 (R u82 Z906 82) 84),(R Z5569 u112 112),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z1873,Z6886,Z1873,Z1873⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z328 71),Z4949,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R Z5826 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7055,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3471⟩,⟨⟨Z486,Z5275,Z486,Z486⟩,⟨Z1355,Z6326,Z1355,Z1355⟩,⟨(R u121 Z2535 121),Z7243,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4030⟩,⟨⟨Z657,Z5410,Z657,Z657⟩,⟨(R Z1658 u94 94),Z6744,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2809 126),Z7470,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4442 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4822,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R Z5635 u112 112),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1937,Z6909,Z1937,Z1937⟩,(R u127 Z3246 127)⟩,⟨⟨(R u71 Z364 71),Z4989,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1191,Z5858,Z1191,Z1191⟩,⟨Z2183,Z7107,Z2183,Z2183⟩,Z3547⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z5319 u91 91) u109 109),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u84 Z1440 84),Z6502,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u82 Z2605 82),Z7279,(R u82 Z2605 82),(R u82 Z2605 82)⟩,(R Z4223 u109 109)⟩,⟨⟨(R Z702 u94 94),(R Z5440 u91 91),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1729,Z6767,Z1729,Z1729⟩,⟨(R u127 Z2853 127),Z7619,(R u127 Z2853 127),(R u127 Z2853 127)⟩,Z4581⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4863,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,Z5738,Z1056,Z1056⟩,⟨Z1971,(R Z6961 u28 28),Z1971,Z1971⟩,Z3351⟩,⟨⟨(R u65 Z422 65),(R Z5040 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),Z6006,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2261,Z7158,Z2261,Z2261⟩,Z3663⟩,⟨⟨Z578,Z5348,Z578,Z578⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6594 u116 116),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2663 u116 116) u123 123),Z7339,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z4298⟩,⟨⟨Z780,(R Z5471 u91 91),Z780,Z780⟩,⟨Z1755,Z6812,Z1755,Z1755⟩,⟨Z2912,Z7706,Z2912,Z2912⟩,Z4683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4778,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z5504 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1853 100),Z6858,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2963 121),(R (R Z7764 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z295 u69 69),Z4899,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u82 Z1114 82),Z5779,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z2053 u36 36),Z7027,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3422⟩,⟨⟨Z472,(R Z5219 u91 91),Z472,Z472⟩,⟨(R Z1282 u91 91),Z6190,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2396 u109 109) u112 112),Z7221,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,Z3974⟩,⟨⟨Z621,(R Z5395 u109 109),Z621,Z621⟩,⟨Z1638,Z6726,Z1638,Z1638⟩,⟨Z2758,(R Z7424 u28 28),Z2758,Z2758⟩,(R Z4359 u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4802 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),Z5578,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1894,(R Z6891 u28 28),Z1894,Z1894⟩,(R (R Z3118 u116 116) u123 123)⟩,⟨⟨(R u7 Z336 7),(R (R Z4959 u91 91) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R Z5835 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7060,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3500⟩,⟨⟨Z490,(R Z5294 u112 112),Z490,Z490⟩,⟨(R (R Z1362 u28 28) u155 155),Z6414,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R u121 Z2544 121),(R Z7248 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4054⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5423 u91 91) u109 109),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1680 u161 161),Z6749,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R u126 Z2816 126),Z7478,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4458⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4832,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5641,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1951,Z6916,Z1951,Z1951⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u71 Z368 71),(R Z5013 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1203 u20 20),Z5869,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2188,Z7122,Z2188,Z2188⟩,Z3606⟩,⟨⟨Z550,(R Z5323 u91 91),Z550,Z550⟩,⟨Z1461,(R Z6526 u116 116),Z1461,Z1461⟩,⟨Z2620,(R Z7297 u28 28),Z2620,Z2620⟩,Z4243⟩,⟨⟨(R u7 Z710 7),(R (R Z5457 u91 91) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1739 100),Z6773,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u127 Z2862 127),(R Z7646 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4627 u109 109)⟩⟩,⟨⟨⟨Z263,(R Z4877 u109 109),Z263,Z263⟩,⟨Z1064,Z5745,Z1064,Z1064⟩,⟨Z1975,Z6977,Z1975,Z1975⟩,Z3357⟩,⟨⟨(R u65 Z430 65),Z5048,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,Z6026,Z1224,Z1224⟩,⟨(R u107 Z2272 107),Z7166,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3696⟩,⟨⟨Z583,Z5367,Z583,Z583⟩,⟨Z1574,Z6650,Z1574,Z1574⟩,⟨Z2668,Z7348,Z2668,Z2668⟩,Z4306⟩,⟨⟨Z798,(R (R Z5484 u91 91) u109 109),Z798,Z798⟩,⟨Z1763,(R Z6819 u28 28),Z1763,Z1763⟩,⟨(R Z2927 u116 116),Z7722,(R Z2927 u116 116),(R Z2927 u116 116)⟩,Z4711⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4736 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z808 u79 79) u112 112),(R (R Z5490 u91 91) u112 112),(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,⟨(R (R Z1790 u36 36) u43 43),Z6835,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u57 Z2940 57),(R (R Z7739 u28 28) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z270,(R Z4884 u112 112),Z270,Z270⟩,⟨(R Z1074 u69 69),(R Z5765 u109 109),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1990 7),Z6987,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3378⟩,⟨⟨Z452,Z5198,Z452,Z452⟩,⟨Z1232,(R Z6062 u28 28),Z1232,Z1232⟩,⟨(R u100 Z2283 100),Z7183,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3799⟩,⟨⟨Z593,(R Z5375 u112 112),Z593,Z593⟩,⟨(R u127 Z1583 127),(R Z6694 u116 116),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7371,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4788,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 (R u82 Z892 82) 84),(R Z5544 u112 112),(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨(R (R u100 Z1865 100) u116 116),Z6873,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7836,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4935,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),Z5786,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2072,(R Z7043 u28 28),Z2072,Z2072⟩,Z3441⟩,⟨⟨Z479,(R Z5261 u112 112),Z479,Z479⟩,⟨(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154),Z6234,(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7230,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3998⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5401 u112 112),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1649,Z6733,Z1649,Z1649⟩,⟨(R Z2769 u125 125),(R Z7445 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4411⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4808 u91 91),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z969 u91 91),Z5611,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),Z6896,(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z341 7),(R Z4964 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R Z5844 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7072 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3517⟩,⟨⟨Z499,Z5301,Z499,Z499⟩,⟨(R u84 Z1431 84),Z6446,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2556,(R Z7253 u28 28),Z2556,Z2556⟩,(R Z4091 u109 109)⟩,⟨⟨Z687,(R Z5429 u91 91),Z687,Z687⟩,⟨(R u65 Z1698 65),Z6756,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2831,(R Z7588 u28 28),Z2831,Z2831⟩,Z4545⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4852 u112 112),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1044,(R Z5710 u112 112),Z1044,Z1044⟩,⟨Z1960,Z6924,Z1960,Z1960⟩,(R u126 Z3305 126)⟩,⟨⟨(R u1 Z389 1),Z5018,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1209 84),Z5978,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u111 (R u107 Z2226 107) 111),(R Z7132 u28 28),(R u111 (R u107 Z2226 107) 111),(R u111 (R u107 Z2226 107) 111)⟩,Z3632⟩,⟨⟨Z559,Z5336,Z559,Z559⟩,⟨Z1484,(R Z6550 u28 28),Z1484,Z1484⟩,⟨Z2651,Z7327,Z2651,Z2651⟩,Z4263⟩,⟨⟨Z758,(R Z5462 u91 91),Z758,Z758⟩,⟨Z1746,(R Z6783 u28 28),Z1746,Z1746⟩,⟨Z2885,Z7674,Z2885,Z2885⟩,(R Z4654 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4746,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R Z5495 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u107 (R u100 Z1799 100) 107),(R Z6841 u28 28),(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨(R u57 Z2947 57),(R Z7748 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z287,Z4889,Z287,Z287⟩,⟨(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150),(R Z5770 u112 112),(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150)⟩,⟨Z2030,(R Z6996 u28 28),Z2030,Z2030⟩,Z3385⟩,⟨⟨Z459,Z5205,Z459,Z459⟩,⟨(R u57 Z1248 57),Z6118,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),Z7196,(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173)⟩,Z3821⟩,⟨⟨Z598,Z5379,Z598,Z598⟩,⟨Z1606,Z6714,Z1606,Z1606⟩,⟨Z2735,(R Z7386 u116 116),Z2735,Z2735⟩,(R (R Z4342 u91 91) u112 112)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4793,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 (R u82 Z903 82) 84),(R Z5564 u109 109),(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z6879 u116 116),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,Z3071⟩,⟨⟨(R u7 Z317 7),Z4946,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R (R Z5821 u109 109) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z7049,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3447⟩,⟨⟨Z483,Z5272,Z483,Z483⟩,⟨(R u82 Z1328 82),(R Z6286 u116 116),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u57 Z2518 57),Z7237,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4022 u112 112)⟩,⟨⟨Z652,Z5406,Z652,Z652⟩,⟨(R Z1654 u94 94),Z6740,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2803 126),(R (R Z7451 u28 28) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4431⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4816,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u84 Z1001 84),(R Z5630 u109 109),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1925,Z6904,Z1925,Z1925⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z361 71),Z4985,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1177,(R Z5850 u112 112),Z1177,Z1177⟩,⟨Z2171,(R Z7097 u28 28),Z2171,Z2171⟩,Z3524⟩,⟨⟨(R Z517 u43 43),(R Z5314 u91 91),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u84 Z1437 84),(R Z6486 u116 116),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178),Z7267,(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178)⟩,Z4199⟩,⟨⟨Z696,(R Z5437 u91 91),Z696,Z696⟩,⟨(R u65 Z1704 65),(R Z6762 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2850 u63 63),(R (R Z7595 u28 28) u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4566⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4860 u109 109),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1051,(R Z5730 u109 109),Z1051,Z1051⟩,⟨Z1965,(R Z6936 u28 28),Z1965,Z1965⟩,Z3322⟩,⟨⟨(R u65 Z415 65),(R Z5036 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1215 84),Z5994,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2254,Z7146,Z2254,Z2254⟩,Z3649⟩,⟨⟨Z574,(R Z5345 u112 112),Z574,Z574⟩,⟨(R (R Z1495 u94 94) u125 125),Z6574,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2660 u116 116) u123 123),Z7335,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,(R Z4283 u109 109)⟩,⟨⟨Z774,(R Z5468 u91 91),Z774,Z774⟩,⟨(R u100 Z1752 100),Z6792,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7693 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4769 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z5500 u91 91),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u100 Z1848 100),(R (R Z6846 u28 28) u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2953 121),(R Z7758 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z292,Z4895,Z292,Z292⟩,⟨(R u82 Z1103 82),Z5775,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2044,Z7022,Z2044,Z2044⟩,Z3413⟩,⟨⟨Z467,(R Z5216 u91 91),Z467,Z467⟩,⟨(R u121 Z1271 121),Z6150,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2391 126),Z7216,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3854⟩,⟨⟨Z609,(R Z5392 u109 109),Z609,Z609⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6720,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7413 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4347 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4797,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z915 82),Z5572,(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1879,Z6888,Z1879,Z1879⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u103 103),Z4950,(R (R (R u71 (R Z333 u69 69) 71) u79 79) u103 103),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u103 103)⟩,⟨(R u7 Z1148 7),(R Z5829 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z7056,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3472⟩,⟨⟨Z487,(R (R Z5285 u109 109) u112 112),Z487,Z487⟩,⟨Z1358,Z6330,Z1358,Z1358⟩,⟨(R u121 Z2538 121),Z7244,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4034⟩,⟨⟨Z663,Z5412,Z663,Z663⟩,⟨(R u1 Z1663 1),(R Z6746 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2812 126),Z7474,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4446⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4824,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R Z5636 u112 112),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6911,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u127 (R u111 Z3247 111) 127)⟩,⟨⟨(R u71 Z365 71),Z5002,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,Z5860,Z1196,Z1196⟩,⟨Z2185,Z7112,Z2185,Z2185⟩,Z3548⟩,⟨⟨Z546,(R (R Z5320 u91 91) u112 112),Z546,Z546⟩,⟨(R Z1443 u91 91),Z6510,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R Z2607 u116 116),(R Z7281 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4227 u112 112)⟩,⟨⟨(R Z703 u94 94),(R Z5441 u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1732,Z6768,Z1732,Z1732⟩,⟨Z2855,(R Z7621 u116 116),Z2855,Z2855⟩,Z4582⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4864,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,Z5740,Z1058,Z1058⟩,⟨Z1972,Z6965,Z1972,Z1972⟩,Z3352⟩,⟨⟨(R u65 Z424 65),Z5042,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1221 84),Z6010,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2266 u36 36) u43 43),Z7159,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3689⟩,⟨⟨Z579,Z5350,Z579,Z579⟩,⟨Z1553,(R Z6622 u116 116),Z1553,Z1553⟩,⟨(R (R Z2664 u116 116) u123 123),Z7342,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z4302⟩,⟨⟨Z783,(R (R (R Z5481 u91 91) u109 109) u112 112),Z783,Z783⟩,⟨Z1756,Z6813,Z1756,Z1756⟩,⟨Z2914,Z7712,Z2914,Z2914⟩,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4780,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z5506 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1855 100),Z6863,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7765 u28 28),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R Z296 u69 69),Z4901,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1118,Z5780,Z1118,Z1118⟩,⟨(R Z2055 u36 36),Z7038,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3424⟩,⟨⟨Z473,(R Z5220 u91 91),Z473,Z473⟩,⟨Z1288,Z6210,Z1288,Z1288⟩,⟨Z2472,Z7222,Z2472,Z2472⟩,Z3982⟩,⟨⟨Z623,(R Z5397 u112 112),Z623,Z623⟩,⟨Z1639,Z6727,Z1639,Z1639⟩,⟨Z2761,Z7428,Z2761,Z2761⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4803 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u20 20),Z5579,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1895,Z6892,Z1895,Z1895⟩,(R (R Z3119 u116 116) u123 123)⟩,⟨⟨(R u7 Z337 7),(R Z4960 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R Z5838 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2140,Z7062,Z2140,Z2140⟩,Z3501⟩,⟨⟨Z491,(R Z5295 u112 112),Z491,Z491⟩,⟨(R (R Z1363 u28 28) u155 155),Z6422,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u121 Z2547 121),(R Z7249 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4058⟩,⟨⟨Z679,(R (R Z5424 u91 91) u112 112),Z679,Z679⟩,⟨(R u65 Z1689 65),Z6751,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2818 126),(R Z7484 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4462⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4834,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,Z5644,Z1023,Z1023⟩,⟨Z1953,Z6919,Z1953,Z1953⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u71 Z369 71),(R Z5014 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1204 u20 20),Z5954,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u107 Z2219 107),Z7123,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3608⟩,⟨⟨Z551,(R Z5324 u91 91),Z551,Z551⟩,⟨Z1464,Z6530,Z1464,Z1464⟩,⟨Z2622,Z7301,Z2622,Z2622⟩,Z4246⟩,⟨⟨(R u7 Z713 7),(R Z5458 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1740 100),Z6774,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u127 Z2866 127),(R (R Z7650 u28 28) u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4631 u109 109)⟩⟩,⟨⟨⟨Z266,(R Z4879 u109 109),Z266,Z266⟩,⟨Z1067,Z5748,Z1067,Z1067⟩,⟨Z1976,(R Z6980 u116 116),Z1976,Z1976⟩,Z3359⟩,⟨⟨(R u65 Z431 65),Z5049,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1225 84),Z6030,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z7175,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3729⟩,⟨⟨Z584,Z5369,Z584,Z584⟩,⟨(R Z1577 u63 63),(R Z6666 u116 116),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2671,Z7349,Z2671,Z2671⟩,Z4307⟩,⟨⟨Z801,(R (R Z5485 u91 91) u109 109),Z801,Z801⟩,⟨Z1765,Z6823,Z1765,Z1765⟩,⟨Z2928,Z7723,Z2928,Z2928⟩,Z4714⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4741,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z809 u79 79) u112 112),(R (R Z5491 u91 91) u112 112),(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨(R Z1791 u43 43),Z6838,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2941 57),(R Z7742 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z271,(R Z4885 u112 112),Z271,Z271⟩,⟨(R Z1075 u69 69),(R Z5766 u109 109),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1993 7),Z6988,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3380⟩,⟨⟨Z453,(R Z5201 u112 112),Z453,Z453⟩,⟨Z1235,Z6082,Z1235,Z1235⟩,⟨(R u100 Z2288 100),Z7187,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3800⟩,⟨⟨Z594,Z5376,Z594,Z594⟩,⟨(R u127 Z1588 127),Z6698,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2692 u20 20) u36 36),Z7376,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,(R Z4331 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 (R u82 Z894 82) 84),Z5545,(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨(R u100 Z1866 100),Z6874,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z3020 57),(R Z7838 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4937 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R (R Z5817 u109 109) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2075 100),Z7045,(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z3443⟩,⟨⟨Z480,Z5266,Z480,Z480⟩,⟨(R u82 Z1316 82),Z6250,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2507,Z7232,Z2507,Z2507⟩,Z4010⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z5403,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1651,Z6736,Z1651,Z1651⟩,⟨(R Z2770 u125 125),(R Z7446 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4413⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4809 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 (R u82 Z997 82) 84),Z5613,(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1922 u69 69) u109 109),Z6897,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z342 7),Z4973,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R Z5845 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7076,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3519⟩,⟨⟨Z505,Z5305,Z505,Z505⟩,⟨Z1432,Z6450,Z1432,Z1432⟩,⟨Z2560,(R (R Z7255 u28 28) u116 116),Z2560,Z2560⟩,Z4114⟩,⟨⟨Z689,(R Z5432 u91 91),Z689,Z689⟩,⟨(R u65 Z1700 65),Z6758,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2847 u63 63),(R Z7589 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩,Z4546⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4853,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1046,Z5711,Z1046,Z1046⟩,⟨Z1961,Z6926,Z1961,Z1961⟩,Z3317⟩,⟨⟨(R u1 Z392 1),Z5019,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,Z5982,Z1210,Z1210⟩,⟨(R u111 (R u107 Z2233 107) 111),(R Z7133 u28 28),(R u111 (R u107 Z2233 107) 111),(R u111 (R u107 Z2233 107) 111)⟩,Z3642⟩,⟨⟨Z561,Z5338,Z561,Z561⟩,⟨Z1485,(R Z6554 u28 28),Z1485,Z1485⟩,⟨Z2652,Z7328,Z2652,Z2652⟩,Z4274⟩,⟨⟨Z768,(R (R Z5465 u91 91) u109 109),Z768,Z768⟩,⟨(R u100 Z1749 100),Z6787,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2888,(R Z7676 u116 116),Z2888,Z2888⟩,(R Z4659 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4748,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),(R Z5496 u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u107 Z1805 107),(R Z6842 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7754 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z288,Z4890,Z288,Z288⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5771 u112 112),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2032,(R (R Z6999 u28 28) u116 116),Z2032,Z2032⟩,Z3386⟩,⟨⟨Z460,Z5206,Z460,Z460⟩,⟨(R u57 Z1250 57),Z6126,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),Z7198,(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173)⟩,Z3823⟩,⟨⟨Z599,Z5380,Z599,Z599⟩,⟨Z1614,Z6715,Z1614,Z1614⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7387,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R (R Z4343 u91 91) u112 112)⟩⟩,⟨⟨⟨Z35,Z4794,Z35,Z35⟩,⟨(R u84 (R u82 Z904 82) 84),(R Z5566 u112 112),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R (R u100 Z1870 100) u116 116),Z6884,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,Z3079⟩,⟨⟨(R u71 Z319 71),Z4947,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R Z5823 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2100 57),(R Z7051 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3469⟩,⟨⟨Z484,Z5273,Z484,Z484⟩,⟨(R Z1337 u94 94),Z6298,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u57 Z2521 57),Z7240,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z4026⟩,⟨⟨Z653,Z5408,Z653,Z653⟩,⟨(R Z1655 u94 94),Z6742,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2806 126),Z7455,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4438 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4819 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5632 u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1928,Z6905,Z1928,Z1928⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u71 Z362 71),Z4986,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z5853,Z1182,Z1182⟩,⟨Z2177,Z7101,Z2177,Z2177⟩,Z3545⟩,⟨⟨(R Z519 u43 43),(R Z5316 u91 91),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1438 84),(R Z6494 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R (R Z2586 u18 18) u54 54) u58 58) u178 178),Z7272,(R (R (R (R Z2586 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u18 18) u54 54) u58 58) u178 178)⟩,Z4211⟩,⟨⟨(R Z699 u94 94),(R Z5438 u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1706,Z6763,Z1706,Z1706⟩,⟨(R Z2851 u63 63),Z7599,(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4567⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4861 u112 112),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1053,(R Z5732 u112 112),Z1053,Z1053⟩,⟨Z1966,Z6940,Z1966,Z1966⟩,Z3323⟩,⟨⟨(R u65 Z418 65),(R Z5038 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1217,Z5998,Z1217,Z1217⟩,⟨Z2255,Z7147,Z2255,Z2255⟩,Z3651⟩,⟨⟨Z575,Z5346,Z575,Z575⟩,⟨(R (R Z1496 u94 94) u125 125),Z6578,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2661 u116 116) u123 123),Z7337,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,(R Z4286 u112 112)⟩,⟨⟨Z777,(R Z5469 u91 91),Z777,Z777⟩,⟨(R u100 Z1753 100),Z6807,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z7695 u28 28) u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,Z4679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4774,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z5501 u91 91),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u100 Z1849 100),Z6850,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2961 121),(R Z7759 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z293,Z4896,Z293,Z293⟩,⟨(R u82 Z1108 82),Z5776,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2050,(R Z7025 u116 116),Z2050,Z2050⟩,Z3415⟩,⟨⟨Z469,(R Z5217 u91 91),Z469,Z469⟩,⟨(R u121 Z1279 121),(R Z6162 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2393 126),(R Z7217 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3866⟩,⟨⟨Z615,(R Z5393 u109 109),Z615,Z615⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6723,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2752,Z7417,Z2752,Z2752⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4799 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,Z5574,Z917,Z917⟩,⟨Z1885,Z6889,Z1885,Z1885⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z334,(R Z4953 u91 91),Z334,Z334⟩,⟨(R u7 Z1149 7),(R Z5830 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z7057,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3473⟩,⟨⟨Z488,(R Z5290 u109 109),Z488,Z488⟩,⟨Z1359,(R Z6342 u116 116),Z1359,Z1359⟩,⟨(R u121 Z2541 121),(R Z7246 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4038⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5413,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1666 1),Z6747,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2813 126),Z7475,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4447⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4828,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z5638,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6912,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨(R u71 Z366 71),(R Z5005 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,Z5863,Z1197,Z1197⟩,⟨Z2186,Z7113,Z2186,Z2186⟩,Z3550⟩,⟨⟨Z547,(R Z5321 u91 91),Z547,Z547⟩,⟨Z1447,Z6514,Z1447,Z1447⟩,⟨Z2613,Z7282,Z2613,Z2613⟩,Z4231⟩,⟨⟨(R Z704 u94 94),(R Z5454 u91 91),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1735 u36 36),(R Z6769 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u127 Z2856 127),Z7637,(R u127 Z2856 127),(R u127 Z2856 127)⟩,Z4583⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4865,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1060,Z5741,Z1060,Z1060⟩,⟨Z1973,Z6971,Z1973,Z1973⟩,Z3353⟩,⟨⟨(R u65 Z427 65),Z5044,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1222,Z6014,Z1222,Z1222⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z7161 u116 116),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3691⟩,⟨⟨Z580,Z5363,Z580,Z580⟩,⟨Z1554,Z6638,Z1554,Z1554⟩,⟨(R Z2665 u123 123),Z7345,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z4303⟩,⟨⟨Z795,(R (R Z5482 u91 91) u109 109),Z795,Z795⟩,⟨Z1757,Z6814,Z1757,Z1757⟩,⟨(R Z2925 u116 116),Z7718,(R Z2925 u116 116),(R Z2925 u116 116)⟩,Z4698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4782,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z5515,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1857 100),Z6869,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7783,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z297 u69 69),Z4921,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u82 Z1121 82),Z5781,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z2056 u36 36),Z7040,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z3425⟩,⟨⟨Z476,Z5229,Z476,Z476⟩,⟨(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154),Z6214,(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),Z7223,(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176)⟩,Z3986⟩,⟨⟨Z624,(R Z5398 u112 112),Z624,Z624⟩,⟨Z1640,Z6730,Z1640,Z1640⟩,⟨Z2764,Z7438,Z2764,Z2764⟩,(R Z4363 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4805 u91 91) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,Z5584,Z943,Z943⟩,⟨Z1903,Z6893,Z1903,Z1903⟩,(R Z3120 u123 123)⟩,⟨⟨(R u7 Z338 7),(R Z4961 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),(R Z5839 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,Z7063,Z2145,Z2145⟩,Z3503⟩,⟨⟨Z492,(R Z5296 u112 112),Z492,Z492⟩,⟨(R (R Z1364 u28 28) u155 155),Z6430,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u121 Z2548 121),(R Z7250 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4063 u91 91)⟩,⟨⟨Z680,(R Z5425 u91 91),Z680,Z680⟩,⟨(R u65 Z1692 65),Z6752,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2821,Z7485,Z2821,Z2821⟩,Z4531⟩⟩,⟨⟨⟨Z141,Z4835,Z141,Z141⟩,⟨Z1025,Z5645,Z1025,Z1025⟩,⟨Z1954,Z6920,Z1954,Z1954⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u71 Z370 71),Z5015,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1205 u20 20),Z5958,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u111 (R u107 Z2220 107) 111),Z7124,(R u111 (R u107 Z2220 107) 111),(R u111 (R u107 Z2220 107) 111)⟩,Z3609⟩,⟨⟨Z553,(R Z5325 u91 91),Z553,Z553⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6538 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2623,Z7321,Z2623,Z2623⟩,(R Z4254 u91 91)⟩,⟨⟨(R u7 Z716 7),(R Z5459 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1741 100),Z6775,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u127 Z2869 127),Z7654,(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4643 u109 109)⟩⟩,⟨⟨⟨Z267,(R Z4880 u109 109),Z267,Z267⟩,⟨(R Z1070 u69 69),Z5750,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1981 7),Z6981,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3372⟩,⟨⟨Z436,Z5052,Z436,Z436⟩,⟨(R u84 Z1226 84),Z6038,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 (R u100 Z2277 100) 107),Z7176,(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,Z3756⟩,⟨⟨Z588,Z5370,Z588,Z588⟩,⟨(R Z1578 u63 63),Z6670,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2677,Z7352,Z2677,Z2677⟩,(R Z4315 u91 91)⟩,⟨⟨(R Z805 u79 79),(R (R Z5486 u91 91) u109 109),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6824,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R Z2929 u116 116),(R Z7733 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩,Z4722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30485 ok30485)
