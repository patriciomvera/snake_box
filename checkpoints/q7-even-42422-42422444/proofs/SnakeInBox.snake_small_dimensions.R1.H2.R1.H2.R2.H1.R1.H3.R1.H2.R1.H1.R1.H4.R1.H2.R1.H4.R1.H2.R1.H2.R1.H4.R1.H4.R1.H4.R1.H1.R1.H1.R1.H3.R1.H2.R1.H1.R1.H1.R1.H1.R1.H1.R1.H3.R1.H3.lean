import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s31873 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309935) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 864785690750451740) (lf 2885984291) (lf 2885984291)) (node (lf 4899528773) (lf 1008918473160097850) (lf 4899528773) (lf 4899528773)) (node (lf 1099005867796758692) (lf 16443375696) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 614411) (lf 963869285364187188) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 1117010363385823260) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1116998269160849472) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 7010456379322219577356) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 117656804900950) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 100067638165556) (lf 12282405043) (lf 12282405043)) (node (lf 6376054855) (lf 9150611997831264501844) (lf 6376054855) (lf 6376054855)) (node (lf 3326217) (lf 130851950936086) (lf 3326217) (lf 3326217))) (node (node (lf 85231410240267290920763402) (lf 7084369463003828371480) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 963870381587251254) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825364451415) (lf 134699570216972) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522869) (lf 122057602613296) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 11611185315) (lf 1116991671687872540) (lf 11611185315) (lf 11611185315)) (node (lf 5436416009) (lf 1117015860944044090) (lf 5436416009) (lf 5436416009)) (node (lf 1108016365787996326) (lf 1103496271471706186) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 918828891648401546) (lf 112155286781963) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915460010125) (lf 136347898544156) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395977) (lf 8412697192288196706376) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800631) (lf 130851279847436) (lf 8523800631) (lf 8523800631))) (node (node (lf 29139004465157) (lf 15301959780) (lf 29139004465157) (lf 29139004465157)) (node (lf 134153036538020) (lf 8043645206227906461748) (lf 134153036538020) (lf 134153036538020)) (node (lf 6510272585) (lf 1026938371241181270) (lf 6510272585) (lf 6510272585)) (node (lf 3326229) (lf 122056126218266) (lf 3326229) (lf 3326229))) (node (node (lf 1302559) (lf 8486367048604578218008) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 7822320307239519846454) (lf 4765294659) (lf 4765294659)) (node (lf 1004422578034032798) (lf 1103509462390210586) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3522881) (lf 14898937926) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 954846692946640920) (lf 4630814725) (lf 4630814725)) (node (lf 12282290339) (lf 136347495383068) (lf 12282290339) (lf 12282290339)) (node (lf 12175256455500754599946) (lf 7822338327135587500096) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15638241481) (lf 74771488473096) (lf 15638241481) (lf 15638241481))) (node (node (lf 1433739) (lf 12885426187) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 7527136367765052981292) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322190992) (lf 116561923440716) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905708437736) (lf 10737680404) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 118208171548823) (lf 864774695634042904) (lf 118208171548823) (lf 118208171548823)) (node (lf 1107989974220161174) (lf 8043735278220454035508) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12691792315561036808216) (lf 125359358771296) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3490077) (lf 8560145022098342395936) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 8043735262827291246616) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342723) (lf 963870384271835190) (lf 112713432342723) (lf 112713432342723)) (node (lf 1153045214564941984) (lf 134701180829732) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178833) (lf 1044939574134489150) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 117656804573212) (lf 1122313) (lf 1122313)) (node (lf 15637815433) (lf 13422362652) (lf 15637815433) (lf 15637815433)) (node (lf 44535388872717) (lf 963875881829974080) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648378493358686254) (lf 855758700689211400) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 5435957257) (lf 1026937272333533268) (lf 5435957257) (lf 5435957257)) (node (lf 1369121227842879504) (lf 8265105209906579554348) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134419) (lf 8265105231896812109908) (lf 14430134419) (lf 14430134419)) (node (lf 17248821441) (lf 14898937876) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143619751945) (lf 8264916047727113371672) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356244511) (lf 9150566944242804670516) (lf 35738356244511) (lf 35738356244511)) (node (lf 999920078253867210) (lf 134699301371912) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195179) (lf 111061815083046) (lf 3195179) (lf 3195179))) (node (node (lf 87046201075363972785569808) (lf 9150566928849641881624) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 8412670172896167502018) (lf 918839882200645690) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1859747) (lf 134701583482922) (lf 1859747) (lf 1859747)) (lf 3490139)))) (node (node (node (node (lf 548875) (lf 3391859) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 11543085084) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874311) (lf 1026937269984591930) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029942616103) (lf 1103489673596534846) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1663115) (lf 12080021515) (lf 1663115) (lf 1663115)) (node (lf 3020251173) (lf 1117012562409111580) (lf 3020251173) (lf 3020251173)) (node (lf 6375989323) (lf 8043735289215570313288) (lf 6375989323) (lf 6375989323)) (node (lf 1108019663920054450) (lf 7674539165976971395084) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5570224147) (lf 14630871130) (lf 5570224147) (lf 5570224147)) (node (lf 12282388627) (lf 900818886352912436) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 136353669906516) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260685) (lf 882787995034877974) (lf 3260685) (lf 3260685))) (node (node (lf 981871590588432522) (lf 900803493190123544) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691421873) (lf 12214288438) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025195735) (lf 2007060) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359035) (lf 107764890763326) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 954863182198259740) (lf 12148121765) (lf 12148121765)) (node (lf 114912455598217) (lf 15435874362) (lf 114912455598217) (lf 114912455598217)) (node (lf 57731273498697) (lf 1103503968455868496) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 253969) (lf 1105978) (lf 253969) (lf 253969)) (node (lf 846771849111306380) (lf 9150395803058917769260) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396644407632502259728) (lf 9150593976835685220424) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130775) (lf 720658405899026452) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980732527781374738436) (lf 15436144742) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512784544503578662) (lf 864790092957876276) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5839069209) (lf 136353804124246) (lf 5839069209) (lf 5839069209)) (node (lf 3277079) (lf 882790194058133530) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 7527172385566955733016) (lf 6375612447) (lf 6375612447)) (node (lf 6644392003) (lf 900819989488533558) (lf 6644392003) (lf 6644392003)) (node (lf 53332689952801) (lf 1103489671583268896) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227973) (lf 127556905664586) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 1035911486239457304) (lf 11074117765) (lf 11074117765)) (node (lf 15503646887) (lf 954868679756480540) (lf 15503646887) (lf 15503646887)) (node (lf 14698520779) (lf 8412634137495366893632) (lf 14698520779) (lf 14698520779)) (node (lf 16040681643) (lf 82472499068936) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695879) (lf 13422911560) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 7822320301741961707564) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 117661435084876) (lf 5839167571) (lf 5839167571)) (node (lf 2105533) (lf 936836688792256532) (lf 2105533) (lf 2105533))) (node (node (lf 6715326495144419672198) (lf 981868287690506264) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 32439015923739) (lf 116560312827956) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 136354475212896) (lf 1794139) (lf 1794139)) (node (lf 3244321) (lf 107763145932836) (lf 3244321) (lf 3244321))) (node (node (lf 14966841503) (lf 116558433779736) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 8412724203990356328502) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 1103512761596231716) (lf 1859683) (lf 1859683)) (node (lf 3293521) (lf 8560289153779092930622) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9740205143286557491204) (lf 8455946251) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 127554490237064) (lf 1117004865827602460) (lf 127554490237064) (lf 127554490237064)) (node (lf 114912724082829) (lf 981890280339488832) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 882780298453483528) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 1117009264881107028) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 9150593961442522431532) (lf 11879702701) (lf 11879702701)) (node (lf 5704933397) (lf 9150548947436481200212) (lf 5704933397) (lf 5704933397)) (node (lf 3195139) (lf 936853181466918932) (lf 3195139) (lf 3195139))) (node (node (lf 88520954929289) (lf 7084360455804573614104) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956063) (lf 1008905281033994292) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305051) (lf 1103478674856214536) (lf 15101305051) (lf 15101305051)) (node (lf 3326251) (lf 130853024677926) (lf 3326251) (lf 3326251))) (node (node (lf 106113677861009) (lf 123155503644696) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670172895966150788) (lf 1026926274868150330) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778806309) (lf 1103512761998884906) (lf 6778806309) (lf 6778806309)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 900818886352863260) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 1008923970718318650) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214755541699262988326) (lf 1103509464806129726) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 81000833945388945089052676) (lf 98964502642699) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 1117015860944044060) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 9150539933640156676168) (lf 7449862223) (lf 7449862223)) (node (lf 2007221) (lf 7674566187574735667212) (lf 2007221) (lf 2007221))) (node (node (lf 12013756563) (lf 15033491552) (lf 12013756563) (lf 12013756563)) (node (lf 169328347856932) (lf 1008905279020417076) (lf 169328347856932) (lf 169328347856932)) (node (lf 1108007568553951382) (lf 119861129461846) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211535) (lf 720660607472500762) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 981868287690752024) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197630113) (lf 7896071254737473241142) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025162911) (lf 16442900502) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522875) (lf 127556100358206) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 15369412773) (lf 1116992771199516700) (lf 15369412773) (lf 15369412773)) (node (lf 114362699776136) (lf 136347898544186) (lf 114362699776136) (lf 114362699776136)) (node (lf 1621361843598311496) (lf 5682227753418909384712) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 647215) (lf 8456192011) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 8264961094718503436332) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573321) (lf 9150611991234194735176) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577650871) (lf 747682203089190932) (lf 16577650871) (lf 16577650871))) (node (node (lf 84022336846697872777953286) (lf 16644104312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841255) (lf 8265042163909842763828) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510256153) (lf 123159932829786) (lf 6510256153) (lf 6510256153)) (node (lf 3195163) (lf 96767761055776) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 109961363914776) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 112162400469046) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212065) (lf 1103503965234642976) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227975) (lf 127558247841886) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 98965106622492) (lf 1105927) (lf 1105927)) (node (lf 11208532105) (lf 1035933474257109020) (lf 11208532105) (lf 11208532105)) (node (lf 8043708269824413548682) (lf 8043735284817523802176) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15168258218) (lf 104462731952136) (lf 15168258218) (lf 15168258218))) (node (node (lf 7600842271574581133446) (lf 963882479503720524) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 112161729380396) (lf 12819226791) (lf 12819226791)) (node (lf 6107586627) (lf 9150593979034708475980) (lf 6107586627) (lf 6107586627)) (node (lf 140753864720572) (lf 11408850964) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 7896026205551422750854) (lf 10200776728) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414162721943142426) (lf 8265105214304626065460) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275482) (lf 136354743648356) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309861) (lf 127554355527716) (lf 3309861) (lf 3309861))) (node (node (lf 53328528777241) (lf 8265105198911463276568) (lf 53328528777241) (lf 53328528777241)) (node (lf 112713432342661) (lf 125356540198966) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504023779) (lf 1103489671985922086) (lf 15504023779) (lf 15504023779)) (node (lf 3490133) (lf 1044949469739221062) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13490004101) (lf 11543830572) (lf 13490004101) (lf 13490004101)) (node (lf 90067113590792198824411146) (lf 1026937269984591900) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 1008911878103760960) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 1044909887320539144) (lf 679987) (lf 679987))) (node (node (lf 10805715081) (lf 981902372551442443) (lf 10805715081) (lf 10805715081)) (node (lf 12953460881) (lf 136350985551916) (lf 12953460881) (lf 12953460881)) (node (lf 1098999269653364932) (lf 119860995244116) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3318163) (lf 87970996813846) (lf 3318163) (lf 3318163))) (node (node (lf 10268885128) (lf 8043591147639215128600) (lf 10268885128) (lf 10268885128)) (node (lf 106115691372703) (lf 126455917625396) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305037) (lf 134699301781512) (lf 15101305037) (lf 15101305037)) (node (lf 3260721) (lf 11409080362) (lf 3260721) (lf 3260721))) (node (node (lf 864779649745617040) (lf 9150611964845915668504) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 56630687899719) (lf 105561572507706) (lf 56630687899719) (lf 56630687899719)) (node (lf 6778560549) (lf 134701986136112) (lf 6778560549) (lf 6778560549)) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 1008905279020367900) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047028805) (lf 14630469690) (lf 7047028805) (lf 7047028805)) (node (lf 1108016365787996386) (lf 134704133701702) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 112711552835717) (lf 12214255627) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 1117018059967332380) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 117661166649416) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 9395814412) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801122323) (lf 123153758814219) (lf 46732801122323) (lf 46732801122323)) (node (lf 103915996995749) (lf 98964502691892) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510272597) (lf 9150593984532266614870) (lf 6510272597) (lf 6510272597)) (node (lf 3326223) (lf 747682205236772890) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305635348) (lf 83571339903000) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9445602264933595480224) (lf 8486367065097252634678) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8265145767599913156766) (lf 134700509741082) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3375425) (lf 122058944790596) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 774702707851493400) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 112155286781980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249731208) (lf 8265042170506912530496) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16712016103) (lf 693629111150739464) (lf 16712016103) (lf 16712016103))) (node (node (lf 1302673) (lf 963875879145439243) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 918828887084318764) (lf 4228243499) (lf 4228243499)) (node (lf 123709085524113) (lf 13422805064) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956300009) (lf 84667093172244) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 87421443301523) (lf 136348502573176) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802505322663) (lf 8265060178308352278580) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120967241) (lf 126458467762266) (lf 8120967241) (lf 8120967241)) (node (lf 3326235) (lf 122056528871456) (lf 3326235) (lf 3326235))) (node (node (lf 10805829783) (lf 8265060162915189489688) (lf 10805829783) (lf 10805829783)) (node (lf 55531042086981) (lf 116560447045686) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890896033) (lf 1103478676735262756) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162443) (lf 7674728344649111994430) (lf 3162443) (lf 3162443)))) (node (node (node (lf 581639) (lf 105557411463179) (lf 581639) (lf 581639)) (node (lf 15637733513) (lf 918844280247222300) (lf 15637733513) (lf 15637733513)) (node (lf 44535388921869) (lf 954868682575216704) (lf 44535388921869) (lf 44535388921869)) (node (lf 630829) (lf 122054918258696) (lf 630829) (lf 630829))) (node (node (lf 3288473613) (lf 963886874261880839) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622125) (lf 8043735273822407524396) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916739) (lf 136353133035596) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563509310) (lf 13153894420) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1677910037) (lf 7084324427007554584600) (lf 1677910037) (lf 1677910037)) (node (lf 105565801316524) (lf 8265123228703135580212) (lf 105565801316524) (lf 105565801316524)) (node (lf 121510733373595) (lf 15436071014) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260711) (lf 8781442903887011250214) (lf 3260711) (lf 3260711))) (node (node (lf 87045020344130017658339344) (lf 9150548914451132366872) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377247941) (lf 136351656640566) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892579) (lf 1103509463195516966) (lf 1892579) (lf 1892579)) (lf 3342681))) (node (node (node (lf 7379382255801213173892) (lf 1116987274916986924) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745468587) (lf 116556688949276) (lf 11745468587) (lf 11745468587)) (node (lf 990904631520952460) (lf 126456722931776) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007251) (lf 9395404812) (lf 2007251) (lf 2007251))) (node (node (lf 14027071633) (lf 1026938372113596502) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 7084369478396991160372) (lf 3959857203) (lf 3959857203)) (node (lf 134155184283844) (lf 123159530176596) (lf 134155184283844) (lf 134155184283844)) (node (lf 3211529) (lf 10066903062) (lf 3211529) (lf 3211529))) (node (node (lf 32437673631771) (lf 98966247473176) (lf 32437673631771) (lf 32437673631771)) (node (lf 864796144030826654) (lf 1116991672091082804) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690034775) (lf 1103509461182251016) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391797) (lf 7231979454286396899370) (lf 3391797) (lf 3391797))) (node (node (lf 8265006124671624741008) (lf 136349643374616) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 98531217821735768226848774) (lf 13422362682) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1099005867797004484) (lf 16443228222) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3457383))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 900814488306286620) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 13690830906) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 16443490398) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 981883680853491723) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 1008926169741606940) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 7896125307828606435400) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 7231817308207136849932) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 117656200593419) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 9150404814656219037748) (lf 12148170915) (lf 12148170915)) (node (lf 6376054807) (lf 1026937271729553492) (lf 6376054807) (lf 6376054807)) (node (lf 3178765) (lf 855766397270605846) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 100065759117336) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028256) (lf 1008906378532044854) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825364451407) (lf 1103496267310956556) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359031) (lf 127555160834096) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 12148056227) (lf 98964502642716) (lf 12148056227) (lf 12148056227)) (node (lf 57729796874249) (lf 123153758814266) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108016365720846502) (lf 1103503968053215306) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 918828891447050372) (lf 117653516009483) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 846773498580123812) (lf 7527082324569524437036) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 101553310987325458780586000) (lf 119860189937736) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798679) (lf 7231979437793722482700) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190509573) (lf 1117018060974129252) (lf 46731190509573) (lf 46731190509573)) (node (lf 1499191) (lf 8265006135112823734324) (lf 1499191) (lf 1499191)) (node (lf 8120967255) (lf 126458199326806) (lf 8120967255) (lf 8120967255)) (node (lf 3162391) (lf 127553684439066) (lf 3162391) (lf 3162391))) (node (node (lf 2214846491) (lf 105563317338136) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 8265042165009354391606) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 1103472079396962336) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 15570108486) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 954846693215076376) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 8456192028) (lf 15503515811) (lf 15503515811)) (node (lf 120410416455883) (lf 7896125303430559924288) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016073) (lf 909801896485748744) (lf 16712016073) (lf 16712016073))) (node (node (lf 1695883) (lf 105561572507659) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 8265006130714777223212) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322158224) (lf 9150539935839179931724) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140754200461544) (lf 855771894291628052) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 118209782161559) (lf 900803493189877784) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107986125593821334) (lf 8265096207105371308084) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12691900407449786155032) (lf 9150612004428334268512) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 3522845) (lf 8560226086891635212320) (lf 3522845) (lf 3522845))) (node (node (lf 14966579355) (lf 8265096191712208519192) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853827) (lf 119858981978166) (lf 117111478853827) (lf 117111478853827)) (node (lf 9445746397716005126304) (lf 1103492970386636836) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211601) (lf 8560199081786545356862) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9739988966106397196292) (lf 229387) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 1117002666804314140) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436448781) (lf 8412697187890150195264) (lf 5436448781) (lf 5436448781)) (node (lf 16040911055) (lf 7674701293364533772296) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 1026937269984591883) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 117659287601196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 8412679184486756958292) (lf 14698569923) (lf 14698569923)) (node (lf 141303889002688) (lf 15570108436) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 2214797333) (lf 94568200896536) (lf 2214797333) (lf 2214797333)) (node (lf 69823350956091) (lf 981883683269722164) (lf 69823350956091) (lf 69823350956091)) (node (lf 999920078253867162) (lf 1103469878763061256) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244331) (lf 114360350015526) (lf 3244331) (lf 3244331))) (node (node (lf 106113677910169) (lf 981868290106933272) (lf 106113677910169) (lf 106113677910169)) (node (lf 7822338331541218279556) (lf 954868679756480570) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 1103492970789290026) (lf 1876069) (lf 1876069)) (lf 3539291)))) (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 819754091852234780) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 14227767354) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273252903) (lf 134702925660222) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155085) (lf 1116991671687872519) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 1026943867054456860) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 8265096218100487585864) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 87970325725196) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 119855828156506) (lf 10403111059) (lf 10403111059)) (node (lf 819754100241744018) (lf 918833285130829876) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 135804653068439) (lf 14228111444) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293453) (lf 87971265249306) (lf 3293453) (lf 3293453))) (node (node (lf 119857371897994) (lf 918817891968040984) (lf 119857371897994) (lf 119857371897994)) (node (lf 106115691323553) (lf 1116992771199549494) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195727) (lf 134704133701652) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391803) (lf 12751257662) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (node (lf 11611185285) (lf 981884780365135900) (lf 11611185285) (lf 11611185285)) (node (lf 128106595131529) (lf 126452293746746) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500755017) (lf 1103509466953613406) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385041) (lf 475147) (lf 385041) (lf 385041)) (node (lf 846773498580074636) (lf 819749694074175532) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12396644407632368042000) (lf 1008916276150272072) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16712130743) (lf 10066509844) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980840614172431630340) (lf 15435874315) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11437512784544503578646) (lf 7822320306140008218676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120885273) (lf 14362329174) (lf 8120885273) (lf 8120885273)) (node (lf 3293463) (lf 909811792090808346) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 7822320290746845429784) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 7822338321638029361206) (lf 13624713411) (lf 13624713411)) (node (lf 6510223393) (lf 134700912394272) (lf 6510223393) (lf 6510223393)) (node (lf 3342661) (lf 122059750096976) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 10201653272) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 963875879145439260) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198019) (lf 112163071557696) (lf 13893198019) (lf 13893198019)) (node (lf 15973761226) (lf 5903651732698609958920) (lf 15973761226) (lf 15973761226))) (node (node (lf 1433759) (lf 1117002667811340360) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 8265042159511796252716) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 9150548943038434689100) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 11006148628) (lf 2007261) (lf 2007261))) (node (node (lf 7895918115861830975622) (lf 1008889885857382424) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1414164371814629418) (lf 9150539922645040398388) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909905947) (lf 15033417824) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277089) (lf 11006427172) (lf 3277089) (lf 3277089))) (node (node (lf 1318945) (lf 9150539907251877609496) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 123157516910646) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 1103475378334548006) (lf 6913040483) (lf 6913040483)) (node (lf 3342673) (lf 936856480001867844) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740205143287027277830) (lf 94567328596012) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 127555161342088) (lf 963886874261880860) (lf 127555161342088) (lf 127555161342088)) (node (lf 121509793849541) (lf 8486511185782886891584) (lf 121509793849541) (lf 121509793849541)) (node (lf 974931) (lf 7674728314962298044424) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 116557293273172) (lf 10805715085) (lf 10805715085)) (node (lf 12953460911) (lf 125355869110316) (lf 12953460911) (lf 12953460911)) (node (lf 5704818709) (lf 963886876946251860) (lf 5704818709) (lf 5704818709)) (node (lf 3227907) (lf 1071961172301299732) (lf 3227907) (lf 3227907))) (node (node (lf 87971199107208) (lf 7379508360984463310872) (lf 87971199107208) (lf 87971199107208)) (node (lf 69823216705591) (lf 8486529193584326639668) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853205) (lf 16442785800) (lf 14832853205) (lf 14832853205)) (node (lf 3178801) (lf 7231979452087373643814) (lf 3178801) (lf 3178801))) (node (node (lf 123705863905425) (lf 9150593950447406153752) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670172896167501956) (lf 1035933474257109050) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7047258181) (lf 16443113520) (lf 7047258181) (lf 7047258181)) (lf 3342687)))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 918833285130780700) (lf 15235113123) (lf 15235113123)) (node (lf 5436416069) (lf 14362001466) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777063) (lf 134703328313412) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81000834017446539126980612) (lf 100059450884107) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511147) (lf 123153758814236) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448523) (lf 954873080621727816) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 91268860657676) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 15033171979) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856916) (lf 1026919677798334516) (lf 169328347856916) (lf 169328347856916)) (node (lf 135254360342678) (lf 9150566962934502342742) (lf 135254360342678) (lf 135254360342678)) (node (lf 3244303) (lf 7674566195271317061658) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 1026904284635545624) (lf 18143888236557) (lf 18143888236557)) (node (lf 869299194305052832) (lf 8043645207327418089526) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 122610245099727) (lf 1103503964563554326) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244351) (lf 130854635290686) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483101701) (lf 9328361479) (lf 2483101701) (lf 2483101701)) (node (lf 15369281669) (lf 100064014286876) (lf 15369281669) (lf 15369281669)) (node (lf 1044949476249731208) (lf 7822320312737077985344) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108608659657) (lf 5903588682303826657288) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 81605370723245044590002182) (lf 918839882200645643) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 100067101294636) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556937) (lf 1026930674659786824) (lf 123709085556937) (lf 123709085556937)) (node (lf 1117028512710705334) (lf 10334978068) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 84023517438318590189256710) (lf 16643981323) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642841239) (lf 8412616116499787612212) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120868937) (lf 9150593986731289870426) (lf 8120868937) (lf 8120868937)) (node (lf 3244315) (lf 104464342564896) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 9150485864056349065240) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 8043735279319965663286) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490641) (lf 1103509462792863776) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260743) (lf 130856782774366) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73735) (lf 98965375057948) (lf 73735) (lf 73735)) (node (lf 15637733541) (lf 12885426204) (lf 15637733541) (lf 15637733541)) (node (lf 1679437) (lf 8265096213702441074752) (lf 1679437) (lf 1679437)) (node (lf 130857051963562) (lf 107761266884616) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1187857) (lf 981896874993221643) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 9150503889449974857772) (lf 16040452263) (lf 16040452263)) (node (lf 6107586579) (lf 125358016593996) (lf 6107586579) (lf 6107586579)) (node (lf 69826438225983) (lf 11811553300) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1253401) (lf 1116976278524887064) (lf 1253401) (lf 1253401)) (node (lf 12953559221) (lf 117659824472116) (lf 12953559221) (lf 12953559221)) (node (lf 1558297154224209946) (lf 15301853284) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162407) (lf 7231979450987862016036) (lf 3162407) (lf 3162407))) (node (node (lf 35736342732817) (lf 8412679151501408124952) (lf 35736342732817) (lf 35736342732817)) (node (lf 125908377215173) (lf 1026920779055136822) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876195) (lf 134701315047462) (lf 1876195) (lf 1876195)) (lf 3539285))) (node (node (node (lf 10268844169) (lf 11543085067) (lf 10268844169) (lf 10268844169)) (node (lf 10994466657705893576714) (lf 1035944469373550620) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793800333) (lf 125357211287616) (lf 121509793800333) (lf 121509793800333)) (node (lf 1666396739890462770) (lf 8560226073697495678984) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456905) (lf 1008923973335646294) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544912) (lf 11543756844) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 134155184283858) (lf 9150566961834990714964) (lf 134155184283858) (lf 134155184283858)) (node (lf 3449251) (lf 91269531746326) (lf 3449251) (lf 3449251))) (node (node (lf 87971199107208) (lf 8264952076524132401176) (lf 87971199107208) (lf 87971199107208)) (node (lf 105565935550638) (lf 1035926878798266420) (lf 105565935550638) (lf 105565935550638)) (node (lf 14832804045) (lf 1103492968507588616) (lf 14832804045) (lf 14832804045)) (node (lf 3309873) (lf 114360618450986) (lf 3309873) (lf 3309873))) (node (node (lf 1008894837821472912) (lf 1026904286380720152) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 98530627489893313900199942) (lf 954873077803057210) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13134550210374361710628) (lf 1103496269726875696) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 1026919677798285340) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899512329) (lf 1117012562409111610) (lf 4899512329) (lf 4899512329)) (node (lf 9076870068535266394278) (lf 134705073340486) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 774698310208405636) (lf 1116992772206690358) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460059277) (lf 15435874332) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714443) (lf 9150548940839411433544) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 114358605185036) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 15301640199) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098981675319574692) (lf 7379562419573154644020) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5839167561) (lf 1008923972731666518) (lf 5839167561) (lf 5839167561)) (node (lf 3178773) (lf 765696603746287642) (lf 3178773) (lf 3178773))) (node (node (lf 1279039888305635340) (lf 7822284261949826400280) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1153027620231053472) (lf 105565330604086) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1008928926708973726) (lf 1103492969715548186) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3408193) (lf 127556503011396) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 810731504870522904) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 116553870163996) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 109964048269376) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 720650709317615624) (lf 15638257865) (lf 15638257865))) (node (node (lf 1433745) (lf 981890277923356683) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 954857684640153644) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322191048) (lf 1117002667207360584) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058410315284712) (lf 936833390257324052) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 100615582834835) (lf 774702701744455704) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322647) (lf 112162266251316) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510157849) (lf 136354072559706) (lf 6510157849) (lf 6510157849)) (node (lf 3375389) (lf 127554087092256) (lf 3375389) (lf 3375389))) (node (node (lf 12819112095) (lf 112160387203096) (lf 12819112095) (lf 12819112095)) (node (lf 97926090784102505085681668) (lf 9150539923744552026166) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345375905) (lf 16443015204) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195211) (lf 8560172060188781084734) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122439) (lf 109960491499548) (lf 1122439) (lf 1122439)) (node (lf 11879620745) (lf 954873077803057180) (lf 11879620745) (lf 11879620745)) (node (lf 5167996997) (lf 8265105220901695832128) (lf 5167996997) (lf 5167996997)) (node (lf 1957999) (lf 127552476479496) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 963886877550231636) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605713) (lf 8265096202707324796972) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 13691240524) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884026638398) (lf 573460) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 18143619768329) (lf 7379472332187444281368) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 8412697181293080428596) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 1117019159881777254) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309863) (lf 104464745218086) (lf 3309863) (lf 3309863))) (node (node (lf 87046200935750735069642768) (lf 963853891597418520) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747289221) (lf 12214845494) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 1103512761730449446) (lf 15504007363) (lf 15504007363)) (lf 3359067))) (node (node (node (lf 106507) (lf 864790088797028363) (lf 106507) (lf 106507)) (node (lf 11611234467) (lf 1008923970718318620) (lf 11611234467) (lf 11611234467)) (node (lf 990906280989720716) (lf 1035933475868033088) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007219) (lf 76970511728652) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 1035945571099918422) (lf 14027202705) (lf 14027202705)) (node (lf 3557187619) (lf 7822239241346715402292) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 9150593983432754987092) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 114359276273686) (lf 3227913) (lf 3227913))) (node (node (lf 50029725442067) (lf 9150395792063801491480) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015575691422) (lf 864791188308705334) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690034767) (lf 1103469879031496716) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424565) (lf 8560145027595900534826) (lf 3424565) (lf 3424565))) (node (node (lf 1008911880453030032) (lf 10201579544) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 98531217821735768159698950) (lf 109959619084346) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099005867797004452) (lf 16443277380) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3178857))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 954857684640038940) (lf 3422871587) (lf 3422871587)) (node (lf 40136939708425) (lf 1117004865827602490) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029942616163) (lf 16443572328) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 1269899) (lf 12080021511) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 1026940568519524380) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 112163608428616) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 693631313126834188) (lf 1859763) (lf 1859763))) (node (node (lf 5570207763) (lf 1026940568519524363) (lf 5570207763) (lf 5570207763)) (node (lf 12148170899) (lf 819754096684089396) (lf 12148170899) (lf 12148170899)) (node (lf 7986667591) (lf 126458065109076) (lf 7986667591) (lf 7986667591)) (node (lf 3195149) (lf 8191210135125922136086) (lf 3195149) (lf 3195149))) (node (node (lf 120407194820755) (lf 819738703521300504) (lf 120407194820755) (lf 120407194820755)) (node (lf 1441187619047604256) (lf 1026920777309962294) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825364451359) (lf 1103509461450686476) (lf 69825364451359) (lf 69825364451359)) (node (lf 3408183) (lf 130853695766576) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 15369281699) (lf 100059450884124) (lf 15369281699) (lf 15369281699)) (node (lf 7047028745) (lf 15301640250) (lf 7047028745) (lf 7047028745)) (node (lf 1908841) (lf 1103509465611436106) (lf 1908841) (lf 1908841))) (node (node (lf 139275) (lf 119852807700491) (lf 139275) (lf 139275)) (node (lf 792728653582860428) (lf 7822230229749414133804) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396576851988690042896) (lf 981894678385999944) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986667575) (lf 8560145011103226118156) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 1117018061242564708) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 105565196386356) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510272537) (lf 9150621006130030886998) (lf 6510272537) (lf 6510272537)) (node (lf 3211543) (lf 7231979445490303877146) (lf 3211543) (lf 3211543))) (node (node (lf 2214846487) (lf 9150449835259330035736) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 109963377180726) (lf 5033746499) (lf 5033746499)) (node (lf 6510338129) (lf 1103478676466827296) (lf 6510338129) (lf 6510338129)) (node (lf 3178821) (lf 15972810822) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 963853892201398296) (lf 11074084997) (lf 11074084997)) (node (lf 12282355879) (lf 900825483422728220) (lf 12282355879) (lf 12282355879)) (node (lf 13893214411) (lf 8043699256020504772672) (lf 13893214411) (lf 13893214411)) (node (lf 1117020816129425608) (lf 999873890375335944) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1302663) (lf 963880280480464968) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 105564659515436) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229187940496) (lf 954875279644983372) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105589) (lf 882793492458504212) (lf 2105589) (lf 2105589))) (node (node (lf 118209782145171) (lf 954846689523630104) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220062870) (lf 8412670159695316156468) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12691900401952093700120) (lf 1026943868799320160) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3178785) (lf 91270471270436) (lf 3178785) (lf 3178785))) (node (node (lf 12819095703) (lf 8412670144302153367576) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 9150566945342316298294) (lf 125907571876035) (lf 125907571876035)) (node (lf 1153045214564843680) (lf 1103503965503078436) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244369) (lf 8191291221909447508030) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760533807327459983364) (lf 1138716) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127555161342116) (lf 981896874993221660) (lf 127555161342116) (lf 127555161342116)) (node (lf 5167947789) (lf 119859653066816) (lf 5167947789) (lf 5167947789)) (node (lf 16040911023) (lf 8191210127429340741640) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436088337) (lf 14228185172) (lf 5436088337) (lf 5436088337)) (node (lf 1369129474381430800) (lf 119858310889516) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698569875) (lf 8486466160781729382484) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 15972810772) (lf 3162371) (lf 3162371))) (node (node (lf 1677893641) (lf 9150359763266782461976) (lf 1677893641) (lf 1677893641)) (node (lf 35738356211743) (lf 123157382692916) (lf 35738356211743) (lf 35738356211743)) (node (lf 999920078253801626) (lf 1103472077786349576) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260715) (lf 122056931524646) (lf 3260715) (lf 3260715))) (node (node (lf 123705863954585) (lf 8412724187497681911832) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412634141899923931268) (lf 963875879145439290) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258211) (lf 1103503965905731626) (lf 7047258211) (lf 7047258211)) (lf 3162463)))) (node (node (node (node (lf 548883) (lf 3506547) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 98959939239964) (lf 15235063971) (lf 15235063971)) (node (lf 7047028807) (lf 1117009263874179130) (lf 7047028807) (lf 7047028807)) (node (lf 61029808136231) (lf 1103492972131467326) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 42334217805837) (lf 1116991672695062580) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288703013) (lf 1035951066443415580) (lf 3288703013) (lf 3288703013)) (node (lf 6375989319) (lf 8412670170690432434248) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 7231844329804901122060) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 119855223881739) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 954862082686664756) (lf 1482805) (lf 1482805)) (node (lf 135254830145746) (lf 1117009264277127252) (lf 135254830145746) (lf 135254830145746)) (node (lf 3326221) (lf 7010483408616565243930) (lf 3326221) (lf 3326221))) (node (node (lf 119857170497674) (lf 954846689523875864) (lf 119857170497674) (lf 119857170497674)) (node (lf 141300197744817) (lf 7379562420672666271798) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025195679) (lf 134705744510996) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440955) (lf 114361960628286) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 1008906378532012060) (lf 15369347237) (lf 15369347237)) (node (lf 128107132035209) (lf 16643981370) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500738633) (lf 1103512765488545886) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647185) (lf 1138746) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 7084369473998944649260) (lf 1433647) (lf 1433647)) (node (lf 114912858317001) (lf 8486529204579442917448) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577781975) (lf 999881586956746772) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 15436177510) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 7896107282434980642868) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510256201) (lf 1117010363788755030) (lf 6510256201) (lf 6510256201)) (node (lf 3326231) (lf 91270202834976) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 7896107267041817853976) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 8265060179407863906358) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457250336) (lf 1103492970118201376) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162439) (lf 127557308317776) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 1116976279532273688) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 1008911876090232860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698537163) (lf 9150503900445091135552) (lf 14698537163) (lf 14698537163)) (node (lf 15973761194) (lf 87970057289736) (lf 15973761194) (lf 15973761194))) (node (node (lf 1695903) (lf 109960223506504) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 109962706092076) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 119860458373196) (lf 6107619411) (lf 6107619411)) (node (lf 2007229) (lf 11140382740) (lf 2007229) (lf 2007229))) (node (node (lf 7896026202252887867526) (lf 1026904284635299864) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1414164371814629402) (lf 954862085505450036) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909840411) (lf 1117015861346893920) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195173) (lf 114360215797796) (lf 3195173) (lf 3195173))) (node (node (lf 35736342749213) (lf 954846692342661144) (lf 35736342749213) (lf 35736342749213)) (node (lf 117111747322053) (lf 9150593966940080570422) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778806339) (lf 1103478676869480486) (lf 6778806339) (lf 6778806339)) (node (lf 3391829) (lf 999906875724578884) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9731907717) (lf 954857688062918700) (lf 9731907717) (lf 9731907717)) (node (lf 127555161325704) (lf 981901273039798300) (lf 127555161325704) (lf 127555161325704)) (node (lf 112713566560397) (lf 123158187999296) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 8560172030501967134728) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 116556688949259) (lf 11879456909) (lf 11879456909)) (node (lf 12953460909) (lf 9150611975841031946284) (lf 12953460909) (lf 12953460909)) (node (lf 1531270608053633044) (lf 8265123246295321624660) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260675) (lf 84672461881366) (lf 3260675) (lf 3260675))) (node (node (lf 87971199107208) (lf 7822230218754297856024) (lf 87971199107208) (lf 87971199107208)) (node (lf 96111964126363120197550110) (lf 125356405981236) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853197) (lf 1103486371437723656) (lf 14832853197) (lf 14832853197)) (node (lf 3211569) (lf 8560145025396877279270) (lf 3211569) (lf 3211569))) (node (node (lf 123708011454617) (lf 1008889887871205400) (lf 123708011454617) (lf 123708011454617)) (node (lf 56629748359235) (lf 12885426234) (lf 56629748359235) (lf 56629748359235)) (node (lf 7047258149) (lf 1103486374122078256) (lf 7047258149) (lf 7047258149)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 954862082686615580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874309) (lf 117656200593466) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143526567) (lf 1103509465208782916) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95117487743109) (lf 864791188308672523) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 1035953265466703900) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 8043744296414825070664) (lf 14966989007) (lf 14966989007)) (node (lf 8523817079) (lf 96766418878476) (lf 8523817079) (lf 8523817079))) (node (node (lf 945853788618670227) (lf 15033524320) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1387137825643986964) (lf 12080070708) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135254830145686) (lf 8412724221582542372950) (lf 135254830145686) (lf 135254830145686)) (node (lf 3260687) (lf 738675005982015514) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 10201022488) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231151792) (lf 8265006136212335362102) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 122610245099679) (lf 1103509462121775126) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309887) (lf 13153910852) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630585349) (lf 83571943637016) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 105557411708956) (lf 125906229502117) (lf 125906229502117)) (node (lf 127556839309448) (lf 7896107289032050409536) (lf 127556839309448) (lf 127556839309448)) (node (lf 15638257893) (lf 76974940848136) (lf 15638257893) (lf 15638257893))) (node (node (lf 1187979) (lf 954868679756480523) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 819749698637578284) (lf 7449485359) (lf 7449485359)) (node (lf 114912724066449) (lf 126457259802696) (lf 114912724066449) (lf 114912724066449)) (node (lf 2039929) (lf 855768595756695572) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546404981246148614) (lf 16644137080) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 109963242962996) (lf 100617327796375) (lf 100617327796375)) (node (lf 5704851481) (lf 125358956118106) (lf 5704851481) (lf 5704851481)) (node (lf 3277083) (lf 10737991712) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 900803496814116888) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 8265096208204882935862) (lf 1613893) (lf 1613893)) (node (lf 123710025113761) (lf 1103473179177041956) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293511) (lf 130857453863016) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 100059182235655) (lf 188423) (lf 188423)) (node (lf 11879637129) (lf 1116998268757737500) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921925) (lf 116561118134336) (lf 44535388921925) (lf 44535388921925)) (node (lf 827469) (lf 9127378952) (lf 827469) (lf 827469))) (node (node (lf 1140957193) (lf 13691314252) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 918828890439909420) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 9150611993433217990732) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884563640414) (lf 855780690384781332) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143619768341) (lf 83571339657240) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559213) (lf 9150548929844295155764) (lf 12953559213) (lf 12953559213)) (node (lf 1558295504352788506) (lf 1117018060370149476) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211559) (lf 93469628776486) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293661) (lf 8486466127796380549144) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111478853765) (lf 126456051843126) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 1103492970520854566) (lf 15369789635) (lf 15369789635)) (lf 3178841))) (node (node (node (lf 13490069641) (lf 11543863340) (lf 13490069641) (lf 13490069641)) (node (lf 10994520702001000833034) (lf 14227767324) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 990906280989769924) (lf 9150611986836148224064) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2023669) (lf 675616911396077580) (lf 2023669) (lf 2023669))) (node (node (lf 14026940553) (lf 1026938371845161046) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 1116987274044571692) (lf 1466419) (lf 1466419)) (node (lf 134154714497220) (lf 981901275455766612) (lf 134154714497220) (lf 134154714497220)) (node (lf 3383707) (lf 104463671476246) (lf 3383707) (lf 3383707))) (node (node (lf 10738671752) (lf 8412526029114077249560) (lf 10738671752) (lf 10738671752)) (node (lf 105565935550622) (lf 136351522422836) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008927827197329612) (lf 1103496267042521096) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3326257) (lf 122057199960106) (lf 3326257) (lf 3326257))) (node (node (lf 1008911880453079192) (lf 126454038577176) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98531217785703672605851654) (lf 963880277192015930) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 125909316706469) (lf 1103503966308384816) (lf 125909316706469) (lf 125909316706469)) (lf 3457381)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 55528894275589) (lf 1035926877187244060) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259970569) (lf 119855223881786) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071984270166999206) (lf 134705744511046) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 918813498284261508) (lf 105557411708939) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318390243469) (lf 16643981340) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 963880279876485192) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 122055186694156) (lf 8523800679) (lf 8523800679))) (node (node (lf 46731190542357) (lf 15301927012) (lf 46731190542357) (lf 46731190542357)) (node (lf 134153036538034) (lf 7527136372163099492404) (lf 134153036538034) (lf 134153036538034)) (node (lf 8120885333) (lf 125358687682646) (lf 8120885333) (lf 8120885333)) (node (lf 3195157) (lf 104463939911706) (lf 3195157) (lf 3195157))) (node (node (lf 1279038238836817932) (lf 7896071238244798824472) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1153027620096835744) (lf 9150449851752004452406) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1008928926708908190) (lf 1103496268250480666) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440961) (lf 13556596806) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483200005) (lf 810731505138958360) (lf 2483200005) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 125351036928028) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99739700883462732043010058) (lf 9150485886046581620800) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835899593) (lf 9126969352) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695889) (lf 1008911876090232843) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 11543199788) (lf 4228243495) (lf 4228243495)) (node (lf 8265082710607389065360) (lf 7896161338824648720460) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153058410315284712) (lf 999883785980035092) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 118207768879251) (lf 810731499300290584) (lf 118207768879251) (lf 118207768879251)) (node (lf 855784546461073558) (lf 9150503893848021368884) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120967193) (lf 14630764634) (lf 8120967193) (lf 8120967193)) (node (lf 3391773) (lf 7674701306558673305632) (lf 3391773) (lf 3391773))) (node (node (lf 14966595743) (lf 9150503878454858579992) (lf 14966595743) (lf 14966595743)) (node (lf 97926681079912863791333380) (lf 954863185017077814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942032) (lf 1103486373316771876) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244363) (lf 936853181466984510) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1237127) (lf 116557292929052) (lf 1237127) (lf 1237127)) (node (lf 15637815461) (lf 1008916274136809500) (lf 15637815461) (lf 15637815461)) (node (lf 42336231399437) (lf 117660629778496) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291535) (lf 130851011411976) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2214731785) (lf 981901273039798283) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 116559775957036) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698602707) (lf 1117004866230616140) (lf 14698602707) (lf 14698602707)) (node (lf 17249018081) (lf 13556596756) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214797335) (lf 7822194189957278826520) (lf 2214797335) (lf 2214797335)) (node (lf 35738356244535) (lf 8486484157588052852788) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245001371) (lf 16644030584) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326247) (lf 107763280150566) (lf 3326247) (lf 3326247))) (node (node (lf 87046201075363972919820304) (lf 8265123213309972791320) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840311429) (lf 1116992771602710582) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 16443064362) (lf 15504007331) (lf 15504007331)) (lf 3391835))) (node (node (node (lf 221195) (lf 954862086109429812) (lf 221195) (lf 221195)) (node (lf 11745452195) (lf 1026938369496236060) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 136352327729216) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 82472767504396) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252833928) (lf 14362001419) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3557187603) (lf 8043600170231632674868) (lf 3557187603) (lf 3557187603)) (node (lf 6376054867) (lf 1008922873220038740) (lf 6376054867) (lf 6376054867)) (node (lf 3260681) (lf 122055857782806) (lf 3260681) (lf 3260681))) (node (node (lf 50031738724379) (lf 810731504266543128) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 900819985864540214) (lf 1581121) (lf 1581121)) (node (lf 69825498701915) (lf 16442818572) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473717) (lf 11811733552) (lf 3473717) (lf 3473717))) (node (node (lf 1335331) (lf 810742494416699420) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 963882476215304250) (lf 1646665) (lf 1646665)) (node (lf 9003056068993060733092) (lf 2007110) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342697))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 1008900880973791260) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 963886874261880890) (lf 5436416071) (lf 5436416071)) (node (lf 61029942616135) (lf 16443621486) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1400971) (lf 12080701492) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 14630469660) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 7896161336625625464904) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 7453178237092054122508) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 14630469643) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 864790088797077556) (lf 12282388643) (lf 12282388643)) (node (lf 5839052823) (lf 9150621005030519259220) (lf 5839052823) (lf 5839052823)) (node (lf 3244301) (lf 8560145016600784257046) (lf 3244301) (lf 3244301))) (node (node (lf 86871821664394) (lf 864774695634288664) (lf 86871821664394) (lf 86871821664394)) (node (lf 175926222913568) (lf 1035927976698921014) (lf 175926222913568) (lf 175926222913568)) (node (lf 105784551419033653416149022) (lf 134701985955860) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424567) (lf 8560145030894435418160) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 864791188308672540) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107132035269) (lf 125352782102586) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500755045) (lf 1103512764146368586) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 139271) (lf 125351036928011) (lf 139271) (lf 139271)) (node (lf 846773498580123788) (lf 98967589650476) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12396644407632502292496) (lf 123158724870216) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130791) (lf 693636807732150292) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122309) (lf 125352782102539) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437260579116744491030) (lf 9150449850652492824628) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120885321) (lf 1035945570495938646) (lf 8120885321) (lf 8120885321)) (node (lf 3227927) (lf 7453340374375221149722) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 864774699795087384) (lf 4228128799) (lf 4228128799)) (node (lf 5570617411) (lf 9150485880549023481910) (lf 5570617411) (lf 5570617411)) (node (lf 6510338081) (lf 16442982432) (lf 6510338081) (lf 6510338081)) (node (lf 3195205) (lf 114362765934666) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 981868287690473483) (lf 13221568645) (lf 13221568645)) (node (lf 15503581351) (lf 918839882200645660) (lf 15503581351) (lf 15503581351)) (node (lf 13758980291) (lf 8265060184905422045248) (lf 13758980291) (lf 13758980291)) (node (lf 16040878283) (lf 5682272789415183171592) (lf 16040878283) (lf 16040878283))) (node (node (lf 1433735) (lf 13422878792) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 864785694911365164) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 8265105227498765598796) (lf 1728595) (lf 1728595)) (node (lf 2105565) (lf 87965628104724) (lf 2105565) (lf 2105565))) (node (node (lf 118209782210711) (lf 963853888912588824) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576050203) (lf 8486457135990288580660) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900407449786056728) (lf 126458870415456) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3211553) (lf 104464611000356) (lf 3211553) (lf 3211553))) (node (node (lf 14966579351) (lf 8486457120597125791768) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 981884782781349942) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214430625952) (lf 1103509463061299236) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3260753) (lf 8560226103384309628990) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9740205138888510980100) (lf 136348502523932) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044931881714614408) (lf 13690830876) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912724082885) (lf 9150566950839874437184) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407076245678) (lf 8560145008904202862600) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5436219409) (lf 14227767307) (lf 5436219409) (lf 5436219409)) (node (lf 1369129474381414416) (lf 123156845821996) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1744981) (lf 117661971955796) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 104458302767124) (lf 3187075) (lf 3187075))) (node (node (lf 2214797321) (lf 810731499703140376) (lf 2214797321) (lf 2214797321)) (node (lf 69823350956087) (lf 9150593965840568942644) (lf 69823350956087) (lf 69823350956087)) (node (lf 990912328639266970) (lf 1103473177297993736) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309867) (lf 127554489745446) (lf 3309867) (lf 3309867))) (node (node (lf 123708011454623) (lf 8486511163792654336024) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670170696942895236) (lf 1008911876090232890) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139264549) (lf 1103509463463952426) (lf 57731139264549) (lf 57731139264549)) (lf 3211615)))) (node (node (node (node (lf 548899) (lf 3539315) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 864790088797028380) (lf 11476983971) (lf 11476983971)) (node (lf 4899528713) (lf 116556688949306) (lf 4899528713) (lf 4899528713)) (node (lf 108203214782563847118798886) (lf 1103503967247908926) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 80999653353768227677749252) (lf 1116991672963498036) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3020201997) (lf 15033171996) (lf 3020201997) (lf 3020201997)) (node (lf 7449731143) (lf 116561655005256) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 720652910891106316) (lf 2007253) (lf 2007253))) (node (node (lf 14161207443) (lf 1026943869671735392) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 981883680853540916) (lf 29140480991253) (lf 29140480991253)) (node (lf 122060220809366) (lf 8412697199984778100822) (lf 122060220809366) (lf 122060220809366)) (node (lf 3162383) (lf 7231844337501482516506) (lf 3162383) (lf 3162383))) (node (node (lf 981871590588432522) (lf 963853888912834584) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115557105825) (lf 7822284278442500816950) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025162959) (lf 1103478675795738646) (lf 123710025162959) (lf 123710025162959)) (node (lf 3506491) (lf 122058542137406) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 12148056197) (lf 12214255644) (lf 12148056197) (lf 12148056197)) (node (lf 127557309112516) (lf 1032250) (lf 127557309112516) (lf 127557309112516)) (node (lf 1621353597059760200) (lf 630578715964833800) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 647199) (lf 136348502523962) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 7822239236948668891180) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 125357748158536) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781943) (lf 1044917583901540372) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832447000599) (lf 1117019160485757030) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503480342) (lf 8043681235024925491252) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120967253) (lf 8412724223781565628506) (lf 8120967253) (lf 8120967253)) (node (lf 3162395) (lf 93469226123296) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 8265042148516679974936) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 8412634131997808754742) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212113) (lf 1103496268653133856) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211591) (lf 130855843250256) (lf 3211591) (lf 3211591)))) (node (node (node (lf 882795696314450053) (lf 83571944439832) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11879637157) (lf 1026926274868150300) (lf 11879637157) (lf 11879637157)) (node (lf 14698504387) (lf 7896161332227578953792) (lf 14698504387) (lf 14698504387)) (node (lf 15973564586) (lf 91268592222216) (lf 15973564586) (lf 15973564586))) (node (node (lf 1695919) (lf 954875276826345483) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 9150485875051465343020) (lf 16040452267) (lf 16040452267)) (node (lf 5839151171) (lf 123158993305676) (lf 5839151171) (lf 5839151171)) (node (lf 1810621) (lf 855775192826560532) (lf 1810621) (lf 1810621))) (node (node (lf 7896026205551489900678) (lf 1035911484024258584) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1414164371814563866) (lf 8043744285419708792884) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275530) (lf 126459138850916) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227941) (lf 122056797306916) (lf 3227941) (lf 3227941))) (node (node (lf 35736342732825) (lf 8043744270026546003992) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840344261) (lf 1008906380545622070) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913024035) (lf 16443031590) (lf 6913024035) (lf 6913024035)) (node (lf 3424597) (lf 1044942872669372484) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10268778629) (lf 11543085063) (lf 10268778629) (lf 10268778629)) (node (lf 1400875) (lf 1008922871206674460) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 9150593972437638709312) (lf 121509793849485) (lf 121509793849485)) (node (lf 811059) (lf 936823494653034504) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 981902375571374166) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 126455380754476) (lf 11879686289) (lf 11879686289)) (node (lf 121510330785989) (lf 8412697198885266473044) (lf 121510330785989) (lf 121510330785989)) (node (lf 3293443) (lf 693636810684973078) (lf 3293443) (lf 3293443))) (node (node (lf 10738671766) (lf 7896017195049270280216) (lf 10738671766) (lf 10738671766)) (node (lf 106115691372719) (lf 1026919679543509044) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305045) (lf 1103489669972656136) (lf 15101305045) (lf 15101305045)) (node (lf 3244337) (lf 96768432144426) (lf 3244337) (lf 3244337))) (node (node (lf 123708011454609) (lf 125354526933016) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630151028807) (lf 1116998268757737530) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731139018789) (lf 1103489672657010736) (lf 57731139018789) (lf 57731139018789)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 981883680853491740) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 1026940568519524410) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941351) (lf 134703730999366) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552868493) (lf 963870384875814966) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059301) (lf 15301640220) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040730831) (lf 8265105225299742343240) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 104463000387596) (lf 8121147495) (lf 8121147495))) (node (node (lf 29139004465171) (lf 123154363039840) (lf 29139004465171) (lf 29139004465171)) (node (lf 169328347742228) (lf 1116991671687921716) (lf 169328347742228) (lf 169328347742228)) (node (lf 1108007568553951382) (lf 123159664394326) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293455) (lf 91269800181786) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 1116976278525132824) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620231151776) (lf 8412580088802280210486) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1008928926708973774) (lf 16442933274) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3350935) (lf 114362363281476) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 83572212072472) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 109955995090972) (lf 125905692565637) (lf 125905692565637)) (node (lf 127557309112456) (lf 8043681241621995257920) (lf 127557309112456) (lf 127557309112456)) (node (lf 136904835915977) (lf 675614712372822024) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187975) (lf 963875882433953856) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 864785690750566444) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 136352864600136) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307161192) (lf 882790193923571732) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 84023517546408279848181766) (lf 1032203) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 9150485879449511854132) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120868889) (lf 1026940570264436826) (lf 8120868889) (lf 8120868889)) (node (lf 3293467) (lf 114359947362336) (lf 3293467) (lf 3293467))) (node (node (lf 10805829787) (lf 7822338305145354944536) (lf 10805829787) (lf 10805829787)) (node (lf 55531042054213) (lf 8412670160794827784246) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490593) (lf 1103475378200330276) (lf 141302345490593) (lf 141302345490593)) (node (lf 3342663) (lf 882809985267433534) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 100059182235659) (lf 319495) (lf 319495)) (node (lf 15637815463) (lf 105561572507676) (lf 15637815463) (lf 15637815463)) (node (lf 5436448843) (lf 9150539929242110165056) (lf 5436448843) (lf 5436448843)) (node (lf 827437) (lf 114358336749576) (lf 827437) (lf 827437))) (node (node (lf 2214731789) (lf 13690830859) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 7896161321232462676012) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 126457528238156) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640382) (lf 12751192084) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 13745439023113) (lf 6641602569237720039448) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 963869284760207412) (lf 12685058221) (lf 12685058221)) (node (lf 12765570287405265141786) (lf 136354877866086) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227943) (lf 96768163708966) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293657) (lf 117657945423896) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907571875973) (lf 1035927978309894198) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 1103503965637296166) (lf 15369789603) (lf 15369789603)) (lf 3277145))) (node (node (node (lf 13490135177) (lf 1116987274648551468) (lf 13490135177) (lf 13490135177)) (node (lf 96218878664867) (lf 1117009263874179100) (lf 96218878664867) (lf 96218878664867)) (node (lf 990906280989769868) (lf 1026926276613275712) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007267) (lf 747674506507747340) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 1026938369496236043) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 819754092120686644) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 8412724220483030745172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3178761) (lf 107762206408726) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 8486313005409049673752) (lf 1269787) (lf 1269787)) (node (lf 105565935485086) (lf 12080627764) (lf 105565935485086) (lf 105565935485086)) (node (lf 1826911) (lf 1103503963624030216) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 127554758180906) (lf 3375413) (lf 3375413))) (node (node (lf 1008911880453079184) (lf 9150620972045170425880) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217821732469624815622) (lf 1008916274136809530) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 1103509463866605616) (lf 128108474179749) (lf 128108474179749)) (lf 3539301)))) (node (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (node (lf 10773348923200854310916) (lf 12080021532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047094345) (lf 15033172026) (lf 7047094345) (lf 7047094345)) (node (lf 1108013067185963174) (lf 134706147213382) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 7527046280383705464964) (lf 112155286781959) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 1032220) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 8265123239698251857992) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 127552744914956) (lf 8523800663) (lf 8523800663))) (node (node (lf 46732801155093) (lf 15301640203) (lf 46732801155093) (lf 46732801155093)) (node (lf 134152566751396) (lf 7822284277342989189172) (lf 134152566751396) (lf 134152566751396)) (node (lf 5839167513) (lf 9150611998930776129622) (lf 5839167513) (lf 5839167513)) (node (lf 3227925) (lf 114359544709146) (lf 3227925) (lf 3227925))) (node (node (lf 1279039888305586188) (lf 8043645190834743672856) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1597507) (lf 864791192469504054) (lf 1597507) (lf 1597507)) (node (lf 1008928926440472734) (lf 1103503964831989786) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3506497) (lf 13959299142) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 900803497418096664) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 475164) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175202411205714526218) (lf 900825487046672448) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16712016101) (lf 855758700151996424) (lf 16712016101) (lf 16712016101))) (node (node (lf 1302667) (lf 1026926274868150283) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 94566456180780) (lf 7449468967) (lf 7449468967)) (node (lf 941365585509941392) (lf 8265096220299510841420) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140754200477940) (lf 747685501624123412) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 100615985504407) (lf 83566776254488) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107989974220161190) (lf 7896161325630509187124) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120770585) (lf 1117012562812010586) (lf 8120770585) (lf 8120770585)) (node (lf 3440925) (lf 8191210140623480274976) (lf 3440925) (lf 3440925))) (node (node (lf 10671579287) (lf 7896161310237346398232) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115941660810297348) (lf 117659958689846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714698912) (lf 1103489671851704356) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3342667) (lf 999903577189695550) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1368199) (lf 116557561364508) (lf 1368199) (lf 1368199)) (node (lf 15637717129) (lf 1026930672914726940) (lf 15637717129) (lf 15637717129)) (node (lf 5167996941) (lf 9150548936441364922432) (lf 5167996941) (lf 5167996941)) (node (lf 69826438291503) (lf 7231979435594699227144) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288473609) (lf 1008922873824018516) (lf 3288473609) (lf 3288473609)) (node (lf 1369129474381430828) (lf 9150539918246993887276) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430134467) (lf 8043744303011894837332) (lf 14430134467) (lf 14430134467)) (node (lf 17249018049) (lf 13959299092) (lf 17249018049) (lf 17249018049))) (node (node (lf 1677910025) (lf 7895981166252251250712) (lf 1677910025) (lf 1677910025)) (node (lf 35738356244527) (lf 119858847760436) (lf 35738356244527) (lf 35738356244527)) (node (lf 120410684874907) (lf 1103458883646619656) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162411) (lf 11140644902) (lf 3162411) (lf 3162411))) (node (node (lf 87046201075363972919787536) (lf 119856968712216) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377182341) (lf 900825483422728250) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859779) (lf 1103489672254357546) (lf 1859779) (lf 1859779)) (lf 3440987))) (node (node (node (lf 352267) (lf 954862086377865268) (lf 352267) (lf 352267)) (node (lf 783720904639398026) (lf 14362001436) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 12885934144) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 84671790792716) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 1117010364392734806) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 8264961099116549947444) (lf 3959873587) (lf 3959873587)) (node (lf 5839151175) (lf 125358553464916) (lf 5839151175) (lf 5839151175)) (node (lf 3293449) (lf 127553416003606) (lf 3293449) (lf 3293449))) (node (node (lf 50031738740763) (lf 819738698957897752) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356162593) (lf 954863182198292534) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701911) (lf 1103486371706159116) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506485) (lf 114361021104176) (lf 3506485) (lf 3506485))) (node (node (lf 2617548835) (lf 819749693805658140) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 981896874993221690) (lf 44535120453701) (lf 44535120453701)) (node (lf 1099004218327990436) (lf 16443326538) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p31873 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x409411e47658b6a4012171c37f05c51cd63b28734873703e425f436d857a015c0d6836d073641f23abc6c70d9e0e521cdc75710221e4a1c9c39b0d920e4a3dfc7970f7d1cbe410872e8eb7125c23b46ef80221bbc3ad513182020554098512f80520fa2896c08503864482895c1b901a144a601583e8a24f04ec08a4fe7808e3f9a892c28b01b241ea891d0a9047f015c11f512181f6447e24a80d0a23b1d4c0494a35944a0d9c51a511b85d6034288cc37f03b1445e3d686f6a22b07c42e0510b88a612fa84dc2b720f91eee41187ba8f63021c16180d08e2703dc0f940b38166426c099470f81661c3c389882110221bdc3d8910b07e5444e19b837aa2231f04254510f80be0b14068510d882e128a885c00700cd442624a85a0a20f00bc04951058df61d8a880c47f00a60e94880510380a6440620583f4a1ff1f0425247198e3202ca87ec0b30e1e208437b80669fd716a47f550fb8df61f1287cc70f016541fe83f823e901320944048672a1e7014c879436d868e0db287bc6fb0edd43d606e806b80a601aa879c03300c543c61bf82e4a1df16a425450ed8e4e1cca3b3c7e90ecd1e560d6807d0f291ea640887a8a1d7082415347b78f2e1eda3cac36d03021e543f487368ea71d4c05947118e2202ca849c3470166424c0c04feb816612a47f5870ea1d3430c0ec50e780a60354047806521cb1bec3834271868e09c2871c4cd0af21542870c5791a89437e1638376a1bb01fc13850db86c60e0286cc82b0f1720943c547658ffe1d92386c7cb0f2e1c3286bc7670fd21c2a845c08301da0a7484550d583da171a869c8170f391bbe3f486eea1a31a5435b505b90561f7641287dc8f13416c3c448179032205a38bc71701651f3641287cca0470be4189475f8ebe408c16e46f587021bd43c450cf8d3e15fc36c50cd85f20c42865c1c106f5432617f836b0699209e414882720d51c7638e88230df1431e24b80d0a18312742ce46f181d21bc2848c2f921811d8613980b321221d82862c8110ead430e3a486fb90221bea860c311209e0d3285fc8290f1142f6066837aa1770c4485cd0670d6d427e3b0909f05c141a683486b68e0b208c38250a580fe015c10190a504e642de3aa90b590461d82859c057214942c604180ef013542660d18193016602443a9c70f10421c0a378c0830086026a373c7530eb61b9c37886f70f6a4262857c7130165426684c8066a15b02cc1fa8713215720443d850a98eb61fa43da50a78ee60b82852c203047d428e059870f0dce1dac17050a1811e0b74382909f90461db284ec0890926034238ac71501651c9e4088726a1371c9c40887128e2b1c5480b81308ee71bc43b95099800e0fd2391c8210e4541e605990790ded425e3ff8734a10f421c3a9509590421d4a398c8230e611eb641087aca1271cc4848c8230e21423e0dd82c707160dda846c74503b5422e024809a8e531ca43ff8758a1131c8c843c8210ded42163a3908390461c72840c6f10eb541fe3ad80b30de21c5a0c5c0850315063e042818ea0fb080c11e418f8216063a83dc2dd01661dac83cc8210e1d41de05c907581760dea7eec085031d0dd634a8fdc86e70dd4065837289e31a3c1e6857309e1413e82787888d7f1a3c35f507380e605ca838c34d0ce21542837c143068541b60be8198a0d71a5436c503da07a1e22834c31320cf20543bcc8250ef1419634890648de7205c379879d07014196180831ca0c71aac82250618ce20c4a37ac6f50f31417e2658550a0bb1a8436c505b8dea1e641c1505987060cac82bc7990f0720a43c1505583aa0e0a829c12d02d91dee3bd83830de61e72828c827209f20a43bb504d85ee0c4a825c077086d4126097832aa08f1aa4822c6df20871a2c35f480b901619ca3e7c8190f9d1f6e3ed88290e7541063f087ef0f1d40fe41487daa07b20a4409503b8de61e1c19550398e7e40de40c877a89a70b3413f44c58996134c1dd80110f4a208437244bb897602f426245f98d1a17e281ac6a106ce0ca2819c01700520f8a818c209052e09fa816c6c70d9e15bc816502f8d8e1b3c2b8902d83ea07cc0dd8394a0571a441a9831aa053334c813ccd90c4e335a361c6dd0d8539be80d8e73081a39ba812c2e10ea6408e410876aa04302e405e859ca03f0d54368501d817a03340f9501b883e101c73850198f66405e3ff8728a02b06f42ce501381860324016501184160834344500f8d52165a806c0f1037205a40f8500b893a0342804c57108ed401e33e86830a21401624a81bd0b31400e36f86c2a0031a9c36044a788fe129a7ffc57d0b593ff607881b902d207ca3f2c8210fc93fee2b8847a83f702dc06281f683eb07ec05c81f49ff31a2c3614ff78b6a3fd624a84c29fe7032c0fb4ff1871e3fbe07b82f29fdb128c3d68feb90421f022ddc2c90ccd145628a867f0a1d16ce2dd85b90da116be2d985af0da13f9634882310c01166e04483ab1fc9165e2cd80cd0b2d3fa60de85b5092a16727f3c05b01ea10a403c4fe588ce124c2284fe3841e09fa3f9c8250fe53f862b886d09fbf12c425c80d09fbb1adc36b88131fb720a44134189822606227eccfd919f2147468b4fd98a4614bc6734fd789b2136c0164fd585fe0d741a54c5b841e0b2c1264c35986a148c2938c38986b30d429c8c5a9fa7317c63785211879) (ReplayFast.packedGroup 6 0x181c1fa5233837e042c0a852318d56410a917c0ed013d48b681b879ca4570b1c1bd522985da0e72913c2290635489636f86d0a44715bc27b522189ba158a90fc3cf0bf1487626b84f0a437127433343eb8c7e1af21f0c3e100360faa90cc04b08da485e1d583e2a42b15ac909c4d709e5484622491a48aaf16042ab520f89ae13da906c363069d482e1ec84f6a4131ac428b52078d620d02902c4d509e9480e1e984f8a4030d4c1188320a3ff1b842de51fd80ee05d28fdc2f706ce0caa8fcc6830bf617e402683ad07c547de26a84f2a3eb0d4c36851f386020c7a8f8c353063947be1ec85fea3db1e348f5d037204547a635881430681479e2e9864aa3cb15b42248560a3c71ac40a18510a3c30f4c2fc51df8bae00b28eec57d0aa510e603b8438a3b71e9c3e151d98bae175401651d789ae15828eac68d0da1474e0e585c0a3a3434c1c151cf824a06728e6d0bf0e75472e2e985faa3930be41a851c785da0e528e2c07d00f607540cd51c389961552865c2cd21954706040848b0f7146fe04180eb01a146f62b68566a377012c04e513181f244c28dcc7050f5d46de1d28411236b0fd48d9d11700cd447e0de80f9223d1c0e01b805501ae46c440587230e0546c60cb808ea35f00d406f841d00cd46b62ec864aa35700d420283f5222e01928d4c043013917160df810b030d156e2ad81888b7f171436385bea34f400c36181f6a34b13742b485890ac1468e0ba8148a34306dc0c34113830e062c0898560a33f0a0c84f519d8066019a83ec5e120f9466e06581f0a12701fc15c9092a33315c423a5197864a040484d872902610e461c8838f0da1465626a84f6a327023c32c8090a10f421c11e51918cfa1af28c7c3010635463624187b8a31701740e280d0a31343940485187838e05228c2c2c905e5460e82b8380a303174c2fc517f85da1bc2895c05d225545f606a802f00c545ee15d90aea2f315cc3685177858e072489051758392402a3a7c20104e61d3c10f401183b61d2c00851738cce45c62ec8650a2df1354278516d8b56128a8b5c3a107e544de0e2805d226d45a63828746a2cf0ebc1f35165893a44e28b1c33b06661a22805c2d5201545862e98650a2bf1c7c383515d8bb2187a8add0c303b543c637d871f0e4e43c4032510381c6065c01b9102a2b30be41a551578ae613ca881c2852205455618887790f360e028a9c5ab03b5454609990170021453e05d80b906ed453601583e4a11b1ee484650ff8f7243fa8a5c4eb025143b609990ed0305452632885d30bc208e28a3d011047145160339143a10e426a8a0c6fb00cd44fe06f8421214144f62fb826aa2771bb43bb513985aa199a898c5b503ed449602480eb0542026a88ec027021a0c7411c510d8bee0f9a883c6fb00c543a60d18191006243a2882c0ef08e2027a881c08f21ae09ca87cc07f050608043af50f18252146c09950ef8a020fca873d10500cd427e1578201213e09ca1d7c3af075a1a22852c1af0f71428624284a4a13306ec0f8507f8f061dda3a7c74f0ec53f4e06c803905163f4a1a2c14b0d620cfa19ec33d0d020d1280dd0a907e91d7e157875e9fa701ec8504e6f80f6449261ac07b223920a602b907e904b035c84c44c589a21312373c0590dcd09c603f8270904703848864821890643ba40cc2b321e1204603d90e6901f1894737480d986a3f4a405c1a5226120162409102900701ec8834801856e42923ffc4212035019e029806680c7014c031406980a601a2032c05300c9060603e8180847b015c11e409380f6024a139c07f04e5060e03e818287ef01641fb43f580b20fd2047c07b011d10fe040843e87e701641f943fb80b20fea1fcc05907f104ce02a8132826b015409a413780aa04da098c055026110f6040843c812301ec04844418102110213ac07f04e91aee34586ba8fdf2064405478790321e1a39ec8250e791bae40886ea8e9f20443a7471f90221c7a3dcc82121f11b9641086e48f4720843dc47a18f461e823c8c7a30f211e063d187808e871e8c3a147ed8fde1fb23f0c7ef0fc11f463f787d08e831fbc3a047f9900a1fe23fac8050fe91bb641486ec8f2f1e5c40147fd8f2e1ff23f5c7970fd51f663cb87d88f971e5c3e547ab8f2e1eaa3f4c7e910011d463f487508faf1ffc3eb474b8ffe1d2a374c8230dd11e9e41187a68e9b208c3a64673901e19ca403c80d0ce51bb6403867280231bb400846eb8dd60042374c6e900211b963728010a1d3037402990e8a137015c84d5133834644ca35fc6a90d7d134e04384d28d871a2c36150018d164002818c0872061400e34590029fef03e47fb445181121142051c0830145027e041809e8bf71a342fd431f8d220c7a126c05f049909fe043827e9fc7021c7f144f38d1e13ca0a4c05d0291053e02e814e82a301740a8407980b601e204ec0830139026e041809a8143020c050414d80ba05320a5c05d0295180634686008bfb1a342fe45ff8d1a17fa27cc68f09f113d634784f489ef1a3c27b431d8d220c72190c69106410c6e348831a8d7b1a2c35e46c18d161b020c4c0850311061e0428186831b02140c64c5b80be316a89bc2d5218d1d7e3af8272a26b059c0ed50e9a1d2018a899c07d020606440c0507d8bbe00b2802c471097d1aee35486ba85c70acc07182e28f27036402b81ff0516)) (q (ReplayFast.packedGroup 6 0x3c547d04f2988ce166c90a83e29e370a2c0474f199e32105c20e8fd09e333f2c2118fce803b3cd4923801d1f3d3c262b684769ddf069406e915a803b017400e81a51df100761fe80c9016e130c992931502c20374018801d00a3441c3a4401d8b464c9498a816101ba031400e81db00a2061c74240518322058402d80c5016e017400e8013013a11c423480511dde3f748d2841b1c263c242d78fcd02da3c5628188449ddf106c7944051816e004c04d819102c2037401880c500be0174028801d05360a840c38f2b1e2a3c6c7948f191dde0e8c879810126461be2992c05b1ca94c860cb9320a64701fc10186e8a643035c048531f806e06540944e8f806e035c747531d8d0613da98dc05f0d5a187a8adc15b22b6018a049c28b01251fae2c387eb0e594c660ff823ca62f39a472a841b1f2939a620784011ca5106620684191cd14c5602d93139c7a103c76d52f5a5ea3932985d30b261f103c9875311883610947e7530f88423e7a859c2b7216549d63589274a61b09bc7ea4827904e4342985c05b261339542038e56a60f39c42008e6ca60b35c42008d6ea60705740d281dea6031a6c97fd0b920994bf679b840b1e694bee3bc904ca5f310842128fd0a5ef1bb440952f582ba141c42252f38ba217ea978c6830cfa144a412c07d104918863bc83168c3b188433e861ca5df15cc8fb510d803e004c886524780b6101c2108e54a2bf3dc41428f7c9e23491c0484e8f832e457a742ce851e2206547474e85832e064474252ed89aa482e2b9920aa5d71a5436a526b8892192a438c91d0cae21c2725c36320d538ee1d2843c9c6706ac9354e318ef20c42717ce311c7638bc0c98e389c6338c471981951c9538c60cb81911c614ba606280b702a607e496f515f8122457c09452e7a5ce39528dac77b2045003e007800523694b7e02e805b25bd4b9e20584171f2946e68dc8090a5571aac95552e388163e828aac2f722a946ae1d091aaa27744ec18850f7a1ee0b8247dc05b25c63964971805d0a2a017c7d08efd1eca103c28388c525ca1a9c47d860b0c863ec2972c6430d814b8e06480c500ba167c2ce86a909ba144a970c15d1c914b7e77892df1c7a017402d81551c914b7e02e8ef100b63932778cef102b605847554ef19d82055c7784fb39f4218347d952dd86ce417496dc38125b31e8441848518ef20c4a41ac85110694b5e2e8861ea5ab032405b84c2a5a71bf43d9840b07e6001c0324829856220a2373c6e7047d41660d581ad20b14b461d0840107e54b3e0ff92cd857e08fa965c3f5016208fa889c4a322821f1286bc04301d201e284bc7a90f791cde33185d90c311c26168911284e311b40c0c3ab08a1002e15a80d9215d000e1a3828504e20604001800b21ad09c639b90970ece1c241388005011d435e15790d6a59301540d98716a58f03ac04d50ed87661a225a2c1ab020e06440aa90ec94e316f49288fde92eb335c32c8aee929b03e42e047db8fb61e3a41dc83b10bb21744a6811f14e1217608d8125138920ee4ba8a1b023a2d1241ac8351082049441d4851a58e214408f885ca58f047408d887ca58b01740a5802101a11f6e3f0855083371f6c0cd52c389aa4b063588688a57f1b8480f52bd8376490a95dc44908f14a862e892a0a42f17ec2fc804d242d4ae6358850ca56f0c1418d43d7878a0f5c01652b580ee05c2897c017225d4ace1b38382a563012c05151718112021c8b852af9c9e3d742028f5ea55b1a9c955c6df0d794aa61148320a54f3ddc74f82851f054a9604480870cfa1942951c67f20854a8631985f8a513030c05a808901064a2294fc1ed02dd4a760f6839ca53712cc2e3529980ee05ca946c089010e45840418025002a4a32403c7d1100d4a5e32d86d6a52b18ec21a52938112021c8b052919d823acc0c98e78a51b11e423b84b307cd41261aa928e9d530bdc08d831290ff1ab4289485f8ade47da429c36b06e9210e40a8779219920f604480850ad64a3241bc83710a620f4092884290a7047408d887e906f20dc429811f10bd39d67538e7503263aa2352c6a520911f4e3c087d2a51f020c04382a6a51b135c2b3528b8106021c1545279810e030c060808922e6193a8dbc02f2077121c8db4eb5a4f23ad2786d03b10593ad675a8f0ca3eb1a448fa5289898611da943c57d0aa14a16017806521ca200a941c69b05fe0c4c83f832aa5031a6c17f835d20b149fe35490429d13065c0c88e88a4fb1fbc416522986aa48a293dc6cf07393ad675a81971d0149e674b81931e6549de025809ea4eb050c939c4d50a2549c610882130d1149be2cf80b9098149b607d84c0a4d7041c0595269810212243dc52678382061a932c69d0dad498e07b92618376034292fc0f724bb06f4068429185860a4492dc20904fd0d261a48808a4b3011403c4cb58c5a32d292bc6571aa549563158627195d494e6a8865715e1209e4138812a4a3017428a505ba0b61542197c481081646cc1fc4327864e19b4197524f88b20242926c54d0879435e14290d6a1bb1e5c3b450d7811e435c86e524b8dba1b42924d0fb0949491e8838706a48b4394047514b807e452a921c087059a0342920c4eb0a811c7620d84eb00ca1c74094523f8dd21be291ec1bb06f148ee3cd8382816701540595239809a00b291bc2af04020a0c1395235891e) (ReplayFast.packedGroup 6 0x4d3459b8b670a5a2d2a9a6d42d269a14e4595542d966214cc5a154298a7230ca5dacbb50a662e8aa13c9eb136614b44e54443892a110c23a53918932167a9b0d42926c24e44a13542b80b605caa14d42d285650a2a16cce119f6149c645542b8a3a14cc64b54299952146c68c542799d2148464854258d2a1a6c34b8bd696af175c11285fe965b148c5964b4f969e2d8c2bc8b56969f15fc2be8b4ea8470d6c1c954218a7a148c29c89ac9e7f3cfc295853f192d3cfe4d7852713a13cf679e8fc50b563cfa79ec5a70b4a3cf2a0fc5d704295076094908503b5506e32085f8a0c341842a852dba5b61b5aa0cc58125d5505e1e992a0a82b18e435e52ad8c724ab2a09c639200150463788432a81f0a349f0540d8ad6483a9cac4d52729502e0e881989a1f15f468754098236073c9cb54078d5e177434454058b0215f468c538b83aa4e2aa01c5811a2950062938d14a7ff175c11285faa7fb1ab434446f38de61ada8aac36722a94ed69da850c8f6b1fa43da53fb83aa4e5a9fcc52f17914fde08e897ca7eb023474e53f38cea19dc30c53f1902a046c31051df8c0217ec1ee91dea7df1abc1a153ed89ba4ae29eac6af27a94fae08f8942a7a31a5c9e853e98092028a9f3c65b27614f960f685c0a7c7086c9f0c2f7062143b61d890eca7bf14742978d14a7bb14bc6a253db893603429ecc04901394f5e24985bca7ab092430f539786ce4e5a9e9c26d23520aaa9e8c6270d6d4f3e83084ec9a3f350c28c8d1ea79b1ab430c53cb845a0a8a9e4c6a70c454f1e3568622a7030d549c04a5f82fa297a9e2c62d16694f0e3168a60a78303341bc466b8cd61b62687c57f1a1d4efe1aa92249197007446553bd997235643148d52a77705f48e453b983820dda25ac4b501a14ede0e58382a4971a2c92553b58d0618629d9c1430a294ec635083670dad4ebe356850ca75b04949d45353a6a645629d5d04f22b140f61b190d1207a45629d4d023274f419c86843b387660eac2fc5377a6ee20b29d2c4e100594e8e2978533194d4e86341867d0a194e7e826939da0a21b5a9cdc3b50bf1063e0df818ea73303e426153978ef641329b4c2ed26d14e56354850ca727049408f8954a6bf14c49af53918a4614e4643480f89c21a223ffc80f0ffd4e3e2be8826a71b039c87f538b870e434c35b5389a66a05ca912c68b24494e1e06581f8a70b472482790cca7070d8c609538185da0aaa9bfc4b30b794df631a85faa6f70f749bcc2370bfd1b4e76b8ee50da63b829bbc81721a14dd654e81251a114dce81b904ca6e3047c092894aa6df08b42ff536d845a1802658c52d0a5e32c29b5c22d0bf54da611682aaa6cf07540cc53658c7618729b1c1d518f94d86296852f0a32326a9afc52d0a3226b29aec523137d4d6e0db81f6a6b308ac155535785de0aaa9aac36b21924d4e86c86d69b6316942d58db0a6a3072c1ad8398a69f1a5434d8b04a69b14b42978b36a69714bc298897aa227038488940038566000a8d1c1c72345424e0d690928ebf01fc3af4f1b81c63c6a969c0e125a5002e03d800aa26b037489a526f892a49ba197c0e1065d465e0d89196a2070abc8814c8d893e3232805c08320154c7e081931e812700e4049532380ae4c8a988c40f26214aee2b692baa5871a3c9614cb58c4e32d2931c2c724c546c601b91b08aaf13342ab50e982c243a2410c0e5104120660718818a693122c2204811805e20422cec1c30b393f360e18fcc9cd3217c7345321806e4c82946c57125191c260e28708a68f0d9c82e534581de0272898c1bd2261202e02a880a900703544015343859a40c29a0c6dd24fd156e0e1855a9fc70b2c7f1533f809208e2007c60d001d4cf603e807f23914cee24e82cf01a14ce63219002a66f1a1c1a143f787420fda99ac175029d4cce07780a08dcf0a0c171400f801e1b9a97cc945128614cc4a94f198ade13ca6adc6a30d321a7c6ad4e7381f603dc2df4c8d88163c62407d2f9101d1ffe97c87ff1ce52cce5998c8d024a297a97cc40f25f132b66589255195949160179244a017016c074900a826f1ca409b533183fe0af411e51a981d246a2997c569265b135c2b1532b8bba00b2994c0f5085a01e2922c0d5248a018a2cec4990aba1672993c5df088e192a992c1c506f14c56103824ca6173b4c71e825b1d95476e025809a8077104c230803b01b612041d091db25a21ebc85587a70f8a0eec29884a2a3b7104c230803b01b6147c29283bb23b6128a97bc51f0a4a14ac67d52f5808e10ac03c48f383e64afc0f848df91e6237c29188da91e714bc28e88f2a59b130421852478b96189c97b86b6a2b718349664f1b832e3c6a883c57309ed3f3e2a485989f9b15747ee4fcb834a038c0594f158d1a4afa734c05d0a2a032406292150b3938d606280b703e1007698a8e3502b2007402e805b081e392271ad30b00b6007473483fd019202dc261910708a64c5402d8f1507fa3f2c71a803700ba39240808fcf1c9a3f340d2932109f61c1c39381329f9f3c5400e805d00b616d40b892511f9d441e78a801d07fa032405b805d00b6007c00984bd07c6217c7e685b502e23f3e72c850110893f3602d805d1e2a392400e816b25e93f2e06480b720093cae0d9850902653c56207801da64a4c5402e8ef902ae007402d83fd261e05c496a85b524a2))) (q (q (ReplayFast.packedGroup 6 0x4ce4462857f119921f643388ff12220324062805d0b3e21f47d0888d8a0e3bf243ec9390afe23fa433ce690d522444433888d0a5e21f2433c91110ce226c02e805b02e214bc420489b922214f4433c6a911d21aa435886ad125e219c092889b1272031c062805f115e0dec811836b0eee3b3c7738fdb0c1a4992a94c05d0a250d0e342867d0685549e17c86ecaa4b15ac368523fa47e019a998c35720c91bbe0ff86ef26614da61aa9368a6ff15c49bf4f1b806e3c6a969c48125a554860aa9520a8d318eca34500b8392402a049c0d9012546c606b91b0a9d315a4a7455238dba410a878c15921e11c5602a8714a0b3068c82c501b8c1a406c8ad5521834a532aa8fc417006a0192719c07d1c6554762b785c6aa37117c0ce522786ae489aa8cc5f927fe0f5aa8bc125204554561ab86d0aa270c1418e551181f2431aa87d06d207340e481151d1a3a21adaa86c2c924bd5146a2894c6aa1701dc0a18170aa1315f482e55078c9a3f8c31155058106022423c5503828a144aa80c1450685530ea1494c2a9ff04ec1a154fd8cfe1a0408a54fb87b217e2a7cc5d127a953de2ea83cb0bf1000e06c80028baf175c1128241060e0852a7ac6850cfa0d02a79c5d7044a53c61208214a9df1cc437c46178c2e1a22a76c4cb09d951062bb85c092ff0d8c4bf4bcd83920dda5d0cba11799501626b84db1fb9245ea0289171a652f765ee8c809ab71ac4a204d279ab6349a9cec363273a4332a75c53d197d53a62c49220a5c33d4474f82871eed3bc62bb86d89c9b3bc49708e4ca10b421409454e78b121702a72c66d0db1203e356880ea99b0224a6654e386ce0d8c55554e186c60d32a6fd4292581537624a859ea9b70d7458254d98cfe187a960c4dd2581535e16182c90c995356161827ea9a706fc0a554d1809a17e2a67c1bf02160522a66c3ab0059532e080813287630ec42284bb586860cfc0e2814a97432ed429c8ba08ef71dec1885475817251d2a64c78b1012152c1a6479585721e529c8d3910acd1e561a38794a3f71a848fd4bdd98620d745ee54c786c60e0aa5ac30125810d161a2833ca5fb4bf47264ba7820e3f2a5d1d3e120fe47ea5d0cba1174614bc5d354218d5e50a43444d13a96a344a5bec36316f9468e8d1816a9e7f508479f54c58686043c34454c38d62203aa60c5fb0d0a0c6aa5fc303060a00b2a14c30728514dde02f80c726ed44160259104959f2b3c574852d15bd51360e38172a8530c2401644bd892a12f24d7c9af135614f464549af8a6e14bc4d7542785a60932689cbef06d62e7262fcf8d0b563cca48bc57f1a25242ea149427289a33ea1a7c3630db243641a74901922e242c2bc890091d723ac28c8900989f313c62f54bd8d621384184868899fb15dc66f4cbb997652f467e4c3d82860cf261cc687067d2e061b1836717012f365e68bba96cf2d9c61e8c570a5a31ba5b3cb670a6614bc61c4cbb997634342968d4ca97b14cc2978caaa9674ec4a5986d6a8a714cc5fa543b86c60d2a4ccc35d13312776a2989dd0b0227429afd35f287552ee4f1857913b552e667c8d170a36329aa5bcbe306d62e3aa5ac36729670d8c5c554b1828e4822a57cc670afa31baa56c787105952ae05e80cd03f152a6184833ea94f06f42cf54a583760ddaa51d0cd06c64eaa421c84321a152860868512a6ef017406283770679349e34b8d2699bf4ddc9754c5f98be315a627cc4f0a3a313c29b899c939f337c28e8537139d527e5a985271669527669585271971526e0a19298a92314ac4e44c4f989e14ac4cd4cdf938214ac66f4c919922524429a851f1935526668489f90a3e34a262fcc5f0a3e2692a4bc96d0a7e2caa564cac90a6614dc4ad4ac9959214fc4ae4ad78a6614fc4df495f95ae147429b895e95af2b5c295895ca92b0c3c27654938d5a186a648cce9139614a464854919366146c4ec51878a26461c286548f8d2a523634c8d2aa9171a5434d8bdaa913189c5b854878dba48c2a42c0bb01720de2a41c45522255206135925904c951fe3148d56a3eb1b848fa547d8aee4d1aa3dd46b063551e61b38380a8ef12cc21c505ba5b21b5a36ac69f0b02133482d86d4a8eb02f42d048778cae21da68ac4b7095e03424f2c9e50a563452a39c5230a7a274a995c52319c51e5608187948bbb1ab434485db8bb64caa121c5dd048551c61e384f6a8df2c748b78b1aa8db148c2978ad6a8d7088c117802ca8d31abc12494678bb6187aa32c63b0c3d41be358906ea8c701dc21a5461a07e417aa2fc0e7056a428aa2ec5370a3a27423e9c7d309d950fea1f8776a2770bdc89d545b8d3e13342c0905b0db151662be857f1a21515e69e90e31a5551569a3905127c1514e2be857f139d51469168312896b12b425a46bb8c861aeaa1dd43b190e14944d5543da87a325c28f89aea89f02f42cf544d8a763242a25c10f0299512607c81f9288f033426048c7803a231aa22cfdb252d510e11885fca883137c344543fa07e1542a1ec51b0a6a2742a1dc5210a7626faa1cd27f1931183e40d87f90c1d090e121861ea86f0bdc19554358d5e187aa19c01900560f8a943c4cb250d50c61198600a85350a4a13542f8a5e14cc29b89aea85b0f3ca0d54298a6214d46544cfd99fa14e46494bcd979a14b45d3534d8476314e17b869b06512d9ea148c52966f) (ReplayFast.packedGroup 6 0x3b0e01f8ec293db1a2c3478fd91a512206347869114f62d440928ce090c31a3c34888db10c2049444049dd93ba52ec4f652d98bb21932912c573244949c67b38eff064a3e428a6c0192299478e31d8268a327530c0165169893a54328aec6ab0d790ec626e83b09eb30aec15b82af1eb13f4e1bf82b31fa5450635890978286144a842c68f2a4940962be92eaa03704040d2941c9e1f15a47ee4eef874610fc84b83bc9c8f13548f14d0786d60bfc1a5488f9a0e223c7234ebf851603648124d25810e0b3ca884d07832e391a63dcf8b0c163d6a61ccd2513ee147c6834beb8cfe30e25cccc7b17d60dac5cc400f891e003a75ec5072a413ae606a80669d63069c07287188deb3f541ae86f49d1b15cc27c4e83a5b24aca4a6c94d0b7939fe62e93831a5539ee73d819503223a3273dce83032e3c3a73bce7f1cf539d673a8e769d5b45743334ea79d6e064c7624e7f9d8e064c75c4e759d62064c75f4e479d16064473f492588020e84101848f2035223e0ca8f0a90f3249443c821b111d078606b8197264245a40f0470b8ea21c2a722c74b0ee13906017808e9c73041c0994e378ba6535c89041dda4e209fa028c1dd02c60142474c4990aba0602028c0d725ca38e40ee84e70b460df48428051039605d437081e10e921c7c98f856f0b825614ac68e4680a3168c1be80d703ba00dc71c816100a207820eec1cb0dc215bc0ee85c6888312640c041dd83964b940ba885f1c721b842208e37005e23a40ee81a303523ab4a698ebc83bb1b8406b92e51c72072c0ba84411c6e00bc1be85a303ba45043a448e986fa39040e586e12b1a56147538167034623a2720c1a502b623a271bc85f03963914ac68e371c8139162b785c08883072c37095850881390e0178eee8883035c9728e3906fa168cabf81a303ba1d1c38284411cea3902220c37d01ae38e42d192e510be072c0ba957f034607743a387bb23261104ac68e3688834cbc722859b091a390c1d2854d0881464e1be80d71c72168c97291932afd38de71b815d0a0e251aac6c85f0ade071cac5c4f309b6052a8c9c1a303ba1d1c3828e75805e464a71cc1cb0dc2064c0cb8e751c7256142078eb89d5b06a40d28eac9c73072c9728193032e1b84ac28e38ab1315247ee5587a4e2134aac2c56f0b82156c2795583892612faac0c05103bd55fe75c840f1c7155f61d2848707e955ee01780649ceb39d478c53038172033425f4e758396035c972817510be065c0c9808b0dc20df42b785a309b617042ad8e39005e059c03286fd0e964c0c0ef8e750342052aabcc10f02a155de370951caad3005cab4557585fe0d32ab9caa720462af2ab8c1c3030d55be0e3814eaadb0cdc1c9556b8e621d1a2fac5f52aa142160809084aad300a41f25085834a05540cb8037210a077a972c56f23ee4b92172c2af05c9559e23891a8a5cb15bc37081cb25ca1b842b785c70b8212540b79215038e1682ab2d3211d99558e23384bea5cb3f9c2e34a8d8d564b92528ca8d129e075c52841f981e206e40fc55618dba171a8a9c0e522a5534e08594d2a59f03c40fc475d8c124b3c3ae87fd0c5d292e2bf899d933a075c0ea8946933b26740e88a4aaabf557c63889a703a2295aaafd55f1526073c4f6555f83ae07544aa516d880e45b23dac7b50cc1557602a80570659556e86b8262899f1c9c37584cf29954f5e22491bc90a3047c428458b8b164f5c2b05559828605caaabc0df21ee019aaaac2d326295286a508688aaa711fc2525551809a08e2aa7c6a90d814646118954f06361b248c885faaa9f1a142fd554da97e0c72aa5c43b0cb609bc327527da4fa1b62aa4c49908a1551e34386810a215516aa289610a5e2572574cadf15d214c44b255458a7a14dc56d47e78b0e060c39887e6aa87130c2228478aa8309bc8ac553f83c654f61b88392a31f0d4c8c7537d8ba64df2a9dd2ad0c7e4aac62d8264aa73039c241907aaa6f0134a6655358dba1af25d1c6a1174554ce30686091f453c363508f0d20b954c688f850caa5f07cc0f88571072143f602990fcaa5b1f2c3ba552b8062040c0c880dd030653bc032542b8366140ca65532d891a4b4297dc725210604aa974c0f10b8d4b3604382cb01a1438e24383a507e53f3608181a30305084e13f82130c953e4e0858fcc8e3b00c438e4ec38742100427583ba91ff03bc2498469013a006c22848fb8c82472a477c64111d7174c9b548cd8ba61932457c8ef0f35225e2b5932c90fb037c033474f8bd21d3a433c69f1e1a433a00ec01d1222017402d817110ce21f4292884d115e23ea43ec05d00b605c447f884520861b7c974486780ba016c0b885230a7a21120fdd2fb1055007600e80c7018a219c35583790d5223ec46689110b4e017402d81fb02da485445788eb106a149444b8ec2803b244443e8523003a219c0fd891110fa14f42978f931cd221027c9c05d285524e68289022925f4b64a6348b786ba23d244bc8b706ce225a480c64d04de4722468cf930c1a3e2a44dc48f03fe406a433c86711a2226a477c78b11e9237e0be90e291a32444291801c89e30494826401d803a231433f80c9016e016c46f84f111a24b3400e88c507a623ba47ac2f9069923be32a88f491d303740ec90c300c9233648889010afe15f447748af909e15fc422489b90ce244400e887d11f6)) (q (ReplayFast.packedGroup 6 0x1b028afc0c1016a0bca742c60b22be3a6273bce851ced4a969528934a6f315a42b352a5a54a4de2a0ec6ab26f31894360531d81124b960438650a5a7064c0ed51c786aa471a95bc02b00520c2a923c13d02e146e61a992b6a22f15cc1ec931d23dd443e1ef9378a1cb0aa482dc0ed01390bf61b1905b298d045e17e8117062542a61b188af298d3f7624d91389c6343944014e2796ea50746844df381e249626ccc2490c892a56311864494d7189c4fa49ed88163872440d48916d91fce0dd920689d31fcc718866f0be512d607080df1be504d60808134840b07fc1028310865f1a6c85c93e0861f1eb43ea423fa22e438a0a0c46901de560a002c68f000a08fc0a0811b14e90506347869116910016002832f152a00140a0830f0d1e04944e4430f8d1e1a44346883b0d1625144a992f9127a13ac27484b5129e172c34b86b7248e205418787f30be512d631d84b490c31b2c362959501a10cbe3488978847f1a2c3488537023e047451041418d1e1a4497292d30a6e29ac08d8b3e800b0504002807702e205d443081ed03d249e44408d99065e08fc4f6432f8d9a1b1431d825704a6316c1ca82a305a2462c197824c9b3349e44408141000a01dc0b88a950d9a1b1419b839504ae3812440c1410cee1b34362888105d60e54658c2cd05aa1932440c14111021b343628395000a01dc0a0817102ea07b40dc89ed2a160dea440c141000a01dc0ba81e903da1a3433a867b0d1e0bb41c5833f1b3232c44404d9982e205d443081b901a20cbc1fe81530d1a1a3c2188d9907a20f04809813d11032204969852f28da195c6714d9990c206e4068847d0d1a19d43478679225e054428691690b2612647ee8d6b006201a46cc86f6865f06e4365868d0cea1a3c33c8019004e00ac04d81510a1a32c424c94c3086108fe03b817503d205c40dc86cd0d8a549493c910f01a20b441ca400582822a5434686750d161a3c33c8e051bfa1914301823f000a05d46b581ed065e4d847008ff70a1908fe36686c5047e09841ce423f8cea1a2c347867903da05a428993608283389c0a0806f23721a3c34683e707560e7c345951f0c8a097c12c82610c0636ec6e78deb1bfa37fc0ff82b1090e08fc85483faaa3f2a5470251b9a37237ec2008dfca37337ec0a0868f09d6323a898c1ff22470ac411f4fed9916049452e4e279ad605040028153152a389c346868b0d1e38146fd864507c2180c6fe840f065e01a470086f708ce5692713cd6b02821a3c275841b191d001654a868d0d161a3c0028031006e00fc01e8d791ade357c6b2864507c24864129825d0c0611c46b88d731ace35a46ba84870562101c89183f8828301dc0a081749b63445c0344daf8caa333a6cbcdb11b2e36ba710c7ad0f4936762408fed21c5365e2d385ab1c51360e23683e88a8f11c48dd414180ee0ff40a986750cf2151ca8f81412a62144c6c18dfd1ad600c403486f70df21eb484190e31bfe36746be931f1f26365a6c1c0772a3e05042a38d83006200dc6af8d9d81d607da6c1c0771b0635aa6cdc0db21c611648dc4d83aa6201dc6c19131086136663d68d9921c60fcc7108e271c1a366c00480e1058206b487e4d9980a6386470b8e1f1c16366407082c1035a47026c1cdfd152a01dc2a3951f09d6054c1fe80690dee1eb4ad184270c761c043e586f90e0a19e433a85132a1654c40a086cb0d1a1a3c0fb80bb01a603ac07b95a92b560fa422984771f2656b46c18d9d032a0242ad6c481094956ae871839f07560fcc2408e20ab53006402695a7849a098aad2c7ad21c637faad1c3fd1c2a549421b8e1d01f2130487184671c4956860d894caaa63547c33a86790a19547e2a389eca9770384a8f52d38d161a44a9845478a8e1f5c03b95a10b6a054c6fe8e0125a635aa2a3c5a303960ff40a98a950cea1a4433c85470a8252eca858513025a568c0928a53147e4a0451755a396022ddc59283672a51568633a86790a1a52eaa88c45922252186a888860ab3f0794acec5910b81566e36586c503ca07242e0553196aa1a2c3478ce9024a2a02a94c69b23a132c6a8886750cf254c2599c6910d161a3c59b868d159e086c6808cb11a852a5654a8b32aa1b17b4a2a4b33aa1a1a343478b332a5218b467f4b338d1a1a3c348853316661a449e2812514c154a63478c8e952b52ec312868b0d222a5425a95932a525666345868f1a11565e33a8679037a06e428855958b1e29c2ac9c68d2b0a14dcac989eeaa5354a45ba5593ab0a189c5b5558d8a5e14dc4f455298d1650725b5c53713e912d6a88868d0cee19d434786790c32187c289850d04920b4c0e3849d029249e400b802901a201d421b8435096a0fa254ac6250cee19d4a948a95048e187a54ac68b2b1a355c34686912b0a564c5b581251529564eac28691291256460928a9aab1b5634a86558f825a05c2ac6c6272b0a56343468a96ab1b1a34348812516d954a6a9494baab0b1a34347957f99fe189c68241418cea19e40a08511037a05b2a94c62500ee544433a86790a1a10dc93c911f02e9549633a86790a1a125421b55118cea19e4a94550d8d162a74345868f0d2234240928b74a98711dc1f454bba9761a445a9812514fd52ee3478ce693a714dc4e9541d823e27e29c1c6cb0d8a4cbe25c81eb0b8d4b963478691137f25bc4a38125137d) (q (ReplayFast.packedGroup 6 0x4b9c7cf56658ade1b742de56638ae212cc1e78474ac631b7cb1851a7a34e4e22b30c7870651597e2bf965aacbb196c66f565b83aa3a0ab2cc3d509e9595e31f86c0acab521c0a85653aaf213caa18c641286159462e891eea76b1ab49da536d879e19049b651df8c82477ab27c22d222d59360e794c6ac97092419e4fe18d1a3f82b24c56f0b79591e24b89988bfb08942fe56458ade4f92b21c17d06c6466a31bc63720014f2e1aa82ed279559064a684bf0b7958fe0928198aa4b34f40be8a9ea87b34fc0be8aa0a6bf54947284ce1892e130a645cc59024a295a185c10d0615276e675853713b5321e328864b15af0b3c33349ad935a149c56b49ad935a14ac29b8c86935b26ac28e89ac93874d7ca1e8c8b138614a4670476180fe1d82b1ec23b206958ee17c8314ac7318fc95556379e5a3bcc0ad8e4e868f3d541a38f5aac6b098cb19c2d1049958c61a9831b2c5f1a04821562d8aee225ab15c17d2ae9415e82b8328ac5307a4b0d562785fe2022a4ac4dd23c94a5e3e69495101119a62e48669252e1932b12d5d32c471a0c9eb56219e1a20ac41887790f161e8481194c7168a5382b0fc8310db15876ae8861aa19f0d8c867561b85e20e72b0cc1a503b5585e0b19152ac2b058c8a5552b82c254aab09c11b023e2922351c5cb0d4619caa97c0f72a5d3f963208fe4a3bf0f3c30050bb8c4e1a5c85d519ba0d641c6415878b0fba41c265ac187031a070c2b0448b891632d25a3c0bb233525de013802b2866477c1f3494f929e2d1c08e812512ed2d1e4e3811b168d584607580a0ac1f03c495e40ad8f5e1be41f980ad00c930fe1ae836b187d583624984508e3b040c38e560b880a5822926c489249958268d990e2ac0f02d405f81f6ac0b09048375291a5220cf2839c1e920e5580e122836f187956b62b784f30d0e136426d95acac031a44a5f868897231a1c28942a997022e42138c6510552126c138547f922e3532656ccad28fe18b43158d4ea8ff51fc6a855ff80ee18ec13655fd8cea4afaafdc02b04fe0b3c99355198bc2574a2fed1d90bf950c6a8c93ff23b20f5ca185051a7c241449d855f987b6441aafbc353064157d6363847aa6cb09249b2559f8d921b3cacf55f39f223ddc1a38f22abe31a5469e55ef823a047c50c55edabda047408f8a1eabdb29d408d8b48a5ef4bdc536811b16814bde08e811f142d33a697b8ce90a6e14f467053db8112017c16993daa4bb022424c925cabd72a7408d8b7499d34bdc6748d18abd312cc7fd4ce9a5ee14c467455e7999a195469a55e58afa345aaf1c5791a55517669894591a794d767f1864c9d574d744fc4e49a8ba3aac0b28e48a8bb057c0ac8e3ca6bb4d74a2e89c2a6bb14bc9ae49b9936e26e429789bcabc319fc3438340abbf17642e98644abbb15b4a8ac6912a29576e1e68e8ca3c319f48f055d9889e192aaebc32b0a06417239acd07219209cc39a8182abab07242cf55d388921942ae8c6850cfa0cfaae7c22d26f9498624181b50f71266616a926092ff25fc4cc836706d6261a7e9c1971fa5573608083250ddd4636072918cab970d4c8324cb5874610fa656ccad196a32daae4c66709361942879c445235942262369276826304c484490f2ab8f124cae34c778ee631daae3c4272ac5571620590dc8ea307fc01990dd043e1d4437f55c38ba617faae0c4bf0ae2130a863c0fb218d185e192823c8c2b185430b55bf8f96344aaded0fb1a2556ee2d2848314e53fae0d48feaa18f0b2486355b981ba059c0324db187fe45aa1fcc607082236c41fc554581c243f2a71c1c502a150be07b912aa52309541c94c77855e31da7f5c4831fd548e60d382b30f710ebe1d79238a3db071c0a550dd81c2019a689c0e7095131de14182e098570aec13990dd0cc1309e07382bf0816003a5f4c28310012f9e8f688f49217242c4d7c9af285e14fc29c89c2929725144a5852f12a52f5e4479290972f269c5cb865717a52e665cc8c2b06ba2f5a5e9cbd318ee0d746134b978cae2e1e5638b9706d62fa2563c36706c62e1255bcb9906ce0d8c5c349a7934e2ab455b836b158d269ea718ab506ba2afa4ccc97f1332269a4c2d31504d925fe4bf898497bb344c5ee4b95972a0dac5f34ae99ad20dfc6b64ad38a5e2c8c297812514992a9662b8a55024a2c9a502c65515a527f6aa28ae892bb4e4c4e6495792ae2574502811f13f9257608d811d1549255e4ae893b024a255aadbc88f1d8156d61bf888f1da556ce071919eab630e8491a55af890216ac20384a88e2b040438a553180fe54c2aa9c04d07d14a1606a92849b07012c346868f0756360a9fbc4552aa544a6346868f003244a2539c0e1084212a487d80648e1b1c342524a1d801a0fca4c0c1e50b81253e4a78a73023e28724bfc97f13014e4e9c993f714452e0e1b1836717053186275840113552df61b38b7c982b2ef4607835d18b12f0660a8bc106ba3182ad6d46b063d39b620583ff1cd956ae00c802b07cd56a60ea906ca7fb13549fe513b8d3644ea490d29312415696124826aab4708c49be52a584b610da496c08d024a067a490d171124224b495255838ae60f64a82519587a64652901c56f240524b6313892c9d073a0c9a3553185721c52820d0410aa9186634086850c315496799815b1de9547e0ab8ed6a8a30be4a2854c38d56) (ReplayFast.packedGroup 6 0xd2c9a0835506ae0fac0fd8c650d9e1b242e081cb0e9e2e7c58d8bef164e2a94836873f206e545a58dc53317be2c6c4cfc17d130f049481c474f86aa0d5c1f581fb0d9e1b242e081cb24a225342de937f096214540a1813d24f205a4895899f0e9e4ebc26f8986948b19948d6498785d23914aff474f8d921b3c2de835509620d5c1f58c650e9e10ec2cd83b1086a14343128693130e1ada4cfd69f1901261e26588150ef21f742aa8a5302fa2dea3a7d3a1190d07ee1f5835706aa1b242bb81fb0e9e267c62885370a6a319c4a0c6bb186d1d3e364874f17c62c7c524899b02fa0be408d934118ae14fc83083131866072c3bb877f194a40fc3a08c412a36154a3a7c6c90e9e250429a94db0d7629123a7c6c90e9e261c29b853517de2e4e35d8bde8e9f132c3a74a5782fa2e4a0fdc35518fe0d541f58c6503f6050c3588a57098e144a52bd69d06ae1b2493f857706aa295c62b8b1f14921a5417c817d0aa21f7c3f187e10fde1e4441785c923924bac5f8c26f0cb6193252bd69d06ae0d542bb8a56973f29542998a4494af294c3a7cb2502fa1d3a0fdc3eb0aee0d5c1aa8a57268207ea5cec17d09962e4ea1f9022857305f426596a083f70d5c1aa82812d3a294c0fd8b9305722e3a0fdc36b03f6315cb4d8c5083f71a841b582b916421b6409281fa8e9f154409291eb0fbd0ae6265817d0aa21f7c3f190370e861e448649693239223d45ce82f9024a473c15c8695062a1fbc01c874e94af2e7c52b8bf1165231a462c8c8b099605f42a893730fbd5a863ed9574ad3f2fbc52a8b2718ce315c5ce817d2c7e47348644b7b96f613c4583569d86aa2fb2b4dc17d23355a660be9060ad2f02641e895e896ff144caf082d125cd2bde1ab9620944b2bdc512812516fd2ef65828a33024a2ef251aca2714693916110822b0059301607182dd1c8a077a513cc0514ae0dac51349c1a5ee27040928970ad2b5a54b3f8966ad2b046c08e8b0c86970d2c88a544188c611fc61a506183321cfc39d9037207e4182939c6b124e544564a69114869706e428a417f83965102008c0e3069a0d2c0bf82010021536e5248a550a6e250258cd4db16315a4e58390c915f15a3e81b968ea1b3392c86c9674ad230d6c1a054e5a9ca5382b47caa520462c9aaf5d5eb13f13db67b688011ef559e61ae9574a78b4f145ba4c0586c60d745194a4d948a14b45264b3d83aa531a36dc1cf28a10fae36d8c05151a5a3cb3c85890db61ac490a83eb09ba0d5c1aa909713722cf4a75c53729d55a3e36d86b109ba4f5c2e28512ad1b35242988d08980b1b6c35884dd212e59e42c492150d9249fc4854b3d94d2330c59e812518095a2e24887eaa07340e4b1f56898ba65a1e31f936a981f303c2978c30acff59fc51d811f127d59fe092811b131958866058a3f024a2c529eec35d05fe58849a3450f8b12143a36dd21507d60d5c1aa86cf0db522de09293dc8db71b6c63f8cdb17b6137490893d71a16352c54f8c2f16ee05dc0ea8125116e47340cc46db89ba1b6c5f68c4b17360dac9eb91e502ee15dc86490d920b91b6e36d85770a1d1b6e36d882b0ef21e2cb3f84492d0d429ea9080e305621cae853872aad0f2ec46608a6709e22ceab3fc4dd0ace46940bb967f162a302c5c48a3f183e04949fd567facea59fa36dd34717622e241b186d90db6112434e865b235a2f52b42ced71e66055477a4cdd8d9e47da602cb3d14d230146268cd127ba3372b41c2bd05723d521f5d21507d559f64f489a303aa25429b1cd4926c62a72b3dcc5b049a0b4c466458b8d02144a1f5d67d0b161b2435483ea8b1759f4b3d858b181630b429988ef17f159ee1ab8b75169214bc5b294e7a9d21624b3d458bacfa114c1aa86cf0d92162c54e8d0918fa04946ae945103960754a738d488b170d542c5852f2cf215dc2c48c6d151e352c09289399272392a2c5c8ef09ba1b3c3648c8f0a7233e42c4858b2c815a060c894c6acff432458051a1a9d216248d085c2a7bb0754a284bd3a7ba340a5c3cb8717a559f63648655242a59e42c48cff1a8214bc93f8d50acf7171428a56798d9e143e26e92210b8a143ab3bc6551aa559d61b188f4ace732bc29c8d40a7874f0c54b4729aaea0d2c71c872921654e7e1b5939e996b32d42b3567182220632b37c9171a7d4b4e0d192d2ac8f03e4b23552b834654aa30bc2bd0c2d56be07295ae9cdb102473653fd8d1e4ff2b22c1ed02e9162e2b4858aa9b31a0ca6c4003835a000a71dc4871c75583e07d8ce0abfb1b84b2255998ae257f2ac2c05b2c1d36c62408db0a8e303ec8c2541b8ae651c22fac5d32835083610685f4aaf75614acc54c581aa55ea75cc02f1d7107e60b481f8a8cf1ab4a33542b82b250aa996c50126593f360c88fcca59b017c9664c918d6a32428ebc56b23ad464631f91908a8f03bc2a354b58ade13e2878c10121e1517e18494c4a80f1214a2f529b81be40ea88ec0172239349e34894b499231a5469349ad935a3242652c5712535110e2b68442993f0c1ca034c95992a32942bf8c9e8fd71faca654985930a09aab36c0eb237559ae075809ca5a7035c9694e39835638e2720c2851c8159a602a81b10e2d599e02583ab08da0f92ab1c4932ac556c60e09242871b0e241c686d0a66f100cad852e78cfe4cda735d2e7081e101c2008e6aa5cf))))) (q (q (q (ReplayFast.packedGroup 6 0x3c3439195208aa30d741d4877927c21e2c7ea82010d361b3c36484cb09d64a5c2a781cb0b8215dcad992dc8a9f1a6c1ae82fd2a523a0c248860518550d3642f812306ba0dcc1a68a792726567c0c595251e390d3627d885f05721a6c1ae89e1111e1e143cd881502fa314c1c086b7212208ec16b8625042e099215cc35d0d9e1b241a6854f14462d8c5a6817d057255d42bb878b0b821e6c9db454f8c4a1a6c1ae85a307521e2c7ea957504de066450a8a170a66132c50883490b92179450d85f922c223341e283cf070b126c228419985fe1a6c82c817d03224bdc17e8e832d164a02091c85f06ba1b24367837309f6389cacf818b03322de45b08a2111162d2c350812302fa0ae427590c90aee16142c18f250f221e2c2de85c10b36151c418879b03963c9c74094b3070a117c06c82b5186906660cc8d0d024a2a820ccce2702a60d7417f86a10332531c8548e830f361e6449f878b1fb62a247ea94c904de19a20ccc35d05fe168c0e585c10aee4d1c96e8f0d1056038c0d295210f161c9caba8749127e076a0bdc01103f604641ae82ff0d921b3c030934107d613ec1ab819902f60c4c3bb87791fb61e0c85f879b1faa55d499e943d0d425144a59934723f6436c24882bb02ba2e9a0bdcb7916c228840be90c90f1e1e443a0883102f605fc9a34199802207ec08c835d07d61b243679341132213ec1ab8281024e0d340cc8b7707521e2caba854f03961f6c9408577025a14522a7c92106ba0bfc27d85c10b8e15dc2c88fdf0fb64b7478682ad01c605743958e3887531b3c364879b10560e0c0bf8e4a869b1a6c1ae95290d6e072c40a88130b821e2c7ed85772aea392c511817d16c5066614084fb03f6004408c812703321a6c1ae82ff0d921b3c1ab834d0a7e18b41d4854f1c9615dc2e081cb298e4a043cd879d0f161e1c39483288a9f2dbcae78b7287530bfc415882d0f161e1c194872906550d3614084fb03f6004408c812706ae2cd20ccc3570c562cd2093c69b06ba0bfc94183130eee1de43c190bf0f36314caba838307020ac482c810702ba038c39581328233217c0fd80110d921b3c1ab934106aa018408c834d07d6049c0cc434d98622c5c9cb904d03961ddc2e08fdb28f906661aa806106e6046476b41278d360d9c58c8c15183a0bdc265904d20d21ddc3bf86250dda1f442e485e509da4e6c5c3411986ae217cb10401183f60d5c030835507d64d045c486c90d9e06641b1834d0aee0464008893914622f140be866b2ce900461b181190b46217c008411995fa282cb4d8b028023004409285511776064486c401185f20d8c515885710aa28c451486951c9614dc2658119024e20ac41688310fde1de43c587dd0f420c442a794c721b60ea4008434d8d921b3c2e081cb069a217c5808a2f0aa304945d9817d21510d361b1945115fa282c581817d20da1a5439d8fdb207e42fc36b834d241a196c338826f0aaa10ec3274199978e28cc58289e302fa0be481187770efe40fc85f8741069a06640e585c10aee1544265885f1829278e42f8bbc93c30bfc3bc878b062655d40be885f111d19ae3c787910fc220c4335855093230d5403080c506e602dc02e805b06ae1b3c366885f02e220d447992df12fe3b5a4aec5912961255604182a4927f05f4679812516c124f61c190d321a101861aa80612b3e24960a186b11549223e67a812516c51f6e1b1945107061e6c3cc873d1fb641ac0bdcb6120da2882030c06103f60fac1ab83550d9e1b243f9885f0fb6223c0bd8577124a255453c85371541249649289e3139a2e744be4925839e249429b8d3f133e2de2492cb4d2d3233d2447c3572726257453c811b16991f6e1ab83eb03f601843f9885f0fb6389c447857706c641ac41887a1298e058c4a889c10322466a447c3550d9e1b240bd47db80c207ec1ab835507d61fcc42f86cf0d921f6c2bb817b8b8244540a3817a8fb70d8c3ed888f127a14dc4928a14911f2d84510897b039e223a3edc939127e272c4a989e102fa132c3ed9674927f24e4a2881cf153924f649e969b12e124961b181cf111e2d84497906a911f0d8c0be906d0e763f6c85f94e48fe71b2493f40618d9249fc4568060852f1a143418145022909d660186551849018636786c900c216440a385c102f7551c3f9406190be1b24367835516f644541f5818b03f60d5c3668281127e5a54759807d00c238f4029817b0b8e3b7c47980e1229e03ac07b8ed71cf23b4c0d682b3005e510476e888f052e3b4413a90b50e22120476d488f9da6014c14082a50c92501c772417b80a601f41ab893f2d2a16d476081d3039e064c4c68997132239e4299817b11fe0a6c15085471dba3b447658ed907460804020923e80c30d5c1f5818b2d2a3acc1aa86c90d9e44549bb858f1722171c07a80d100c2010c73c81931d81018636786c90b8e03d47f3806106ae07ec994807909660914174934516fe099410b8297141a2e7c89b888f1cea39dc76c8ed1124a3b9249fc93f147614dc5204a0d941a3c2c7978f312b6e000c7454a0d86fe56d4985967f14192e7e7998ed71d6a59fc0b1893c96ff1ac45bf4b918d9e1b3407888f296f71ac41aa959f02862a965c88aa49637016c0b84aa5a3d241bc16883768e9f195462541fb90be07ea1a5d5f120d107ee1aa8c5503f61b3c36485c106aa) (ReplayFast.packedGroup 6 0x3f34a77876e9313316c326497daa3e39424b9c357255125c628e9490826f06c419281370c2d25a6803949292cf021c99d494180fa429249fc033222524f62818e389273037c87b91ae915f0354007488f81720334261488b946a289c52148858d9e1d5c1ce81e91331215e5b4858116a12156a018d448fe715f42bc8c9c8fe31a3c8bc47db959e2b74299852f15950fa602383e88fa30cdcb19451189ba14423afc2850ebd1f3eaf68951024a25e23c4c48527191dc61b98f8c8edf00c406e816100c51d3e03f82af215d1cd607d84c28e5713ec79f8ca90a4a26ca2d6cf3f13b2326c29d8d188b0714042818f028af711dc8ed84748a9f153c66a865915d9153e32b8a0488b7195c32a8ad087d709ec2f094f086c301cc13140618612449a008c7f300c22a74008806107d61fcc2bd85ad08b6308436783611a6605f409295170eee1dfc85f87410b05116e1f587f300c234ec3f9806108b605f4616445b8b5a153c09284e70af6075403083eb0fe658fc39f873b206e1f3c81f872b250e303c22d963a8e57545c60d454f8af6075403083eb0fe633746798c0d02fa01843f9857b181a153c2d646bda0ae0e0a2bdc01106aa31b41f5835500c21b242bd8c670d7e314429689408af701841aa8c7d0d920d542bd86bf18a915ee00883550b5a1b24296857b0d521af45c9866b0c862932335c17d133e545c2d394610eed15ee273806100220fac1ab835517de29540be857b20be5a3c3ef45ad8d9249fc2d646059642283c0be8b068b5b0d5c0308b748b0b070c0c5457ba95e3202276d04d209e59e222dc4cb20be470c276852d0af6116c2f880411ddd160eb3a93671a99153e8548d0c86c347dc67d42a186ba1e24b3c411985360a842ff92190ca1018603085390b05018636791f700c204641b0854f20461dfc3a0858307d616b4ad485848b5b160c2978a748b0b14bc81187790f3629b459e8cf48a9f160c1aa854f0a5e30ec62a806102320d841f5916f20461dfc3a08777207e0d543a78a4f18c631240be906d033a169c22f85528a9f0fac1aa858300c20d8408c86cf0a9e465461d454f8a5e408c3bb90bf207e0be46288a4902fa153a2c1c01106aa31b4030811906c2408c3bb90bf00220fac547858302fa34c22c1d6751a950d860088c1f19ba0d7e2978c0a8573262c32a899283f72df45fd417b8caa300a030c01106ae1b3c0308b110a5e2c3429c8b0922de46545858655162501861ab801116ca05ec0fd83eb06ae0d5435a811900c22c840ea82b906be15dc3ed8b6286bf13547238afd06ba4a04a948383025a189429c879d0a222cbc40b86ad23c22d749e88b5a85730fac1ab80610022160a030c17b03f600441f5835706aa046403081d5057214bc58f42b986aa0d5c08c801103f605ec1f58061057207541af927515f20dac594435f86aa0d5c0fd969b16510ae60ea835e80c305f4836873b0e861d0481f87f10f3e14bc0308b1f05720d7e2be8b288573154c2d6853908ae51ba030c17d167a0e0c1c3835d06c20d7c03085770a720ae2030c0611c8e2c1215cc5530b5a020422b847f01ce221487f417b83f600441f5835706aa04640bd896712e225cc4b4817d26ce1d043cf8b3d12f905ee0bd81fb00220fac1ab8355023214f45918b59039e41b43a0879f298e2da20fdc01106ae1b3c50c85390a5e284450a916f232a0ae208cccdd00220d5c0fd86b5166e18141ab801103f6337408c85850a7a25b2302c357002207ec66e81190b0a1ad49a54585968657bc4b94119aa1604622c1cb590a5e2d02030cb4d06c60184b4d411983f604641ab8cdd15f600442978afe8573286c32a8a1283f71b3c8fb801106aa07ec08c86b52c260ae45c7899b2a162d9a2a7c3510aa2153c2a94551887609bc8b0454f8afa316215cc35503f600441ab8ad283f70ae408c86cf23ee04945dc82b903f61b3c8fb81250236542c4e443a98c664bca1a6c36312790ae636791f703f6046415c852f0a7a28a4a8589448573004436791f703f604645168a6f2a164dc20fdc6cf057247dc0fd81190d6a00441f58ba102860ea47f6853319da29bc0be85510a9e0d322a8c6cf23ee00440fd86b506c632ea2a7c1cb02dd0ea635a80110d9e47dc1f581fb0a5e14e452d8c8903aa05f48548cba869b22bc1c142b98d6a004436791f7121507ee36791f715ed066651b811b131105ee1ab8b1482331b3c8fb83572c4200441aa811906ae1b3c8fb8ad318a9048e2cd864a82330d7417f869b002213ec1ab86cf050247dc08c878b1faa55d4091838325021e740ac8e390f0e1c9419490b502530adc101827282470bfc34d835d02321e2caba905902063f543bc86b502c606444a5812306561e1c3ce838101c60abc170876f0ee21c7c3a581db0a5e2854094803d27c1048e0c881630396040c03f877900aa04b4a908b4502da1c94841874d00ee452c59b93e1007a080410f86e9025217a4268929682330d7417f869b0f0a1e6c194832b0706429c1c04061968615f45a0401187d613ec1ab83550502168c0fd80612682004408c82ff06ba05ec42f81230d360ae41a683a90ef21e2c9f08fd52aea080408190590332153c9ee87e701621cd22a7c35d07521e2caba81030ef24f847ea8201007a1a6c17f85510b063a0c2a794c88b071b3c36481cb02c6170409485770e36)) (q (ReplayFast.packedGroup 6 0x262e5d28bf916fe32e41b58cad1242189417f869b0e5230ec4c586bd1d060bf4940823b0aee196c096850312d232624c5cb2313152dfe5d28bf90e522dfc65c8a6121a2209c40a85770f1655d40bb817d112e328a52fc2ed2ab64e02394ccb7191e2fe452f8cb9195e2e9417f836b17224f1492a8a61024a413429b851d25061ddc3c190bf0e512e465fc8a5f19722e9417f869514c22cd40929068971f1b8494e47298e52314a52fccb7191e297c28e93a329ce326252fccb714be2fe465c8ba5191e0dac1a98537194629849d189b12d361b840f6801f073a15dc9158e730b8216fc06695c0971b15c4a8a4b7f86d632e252fcb7f17f207ec1b988350452489c7a396710bda3c7452f8ca096ff32dc0fd8b7f102a1e2c5d28bf9194658ac5304b7f8d6e434434d8ba896fb198c33280d096f732b47c841fb83f62e340fd8c3f17bd07ee0fd835d16fa2ea25b9c2f523d1066e0cd855496d322a41524b6789aa17725b1c84509e52d8617482ef01a12d7605d8ff296b3038481d4b4f8372053a5a6c0bd019a07c2329c0c90ca52d2e4d8853d194d2d1634193d4968736641364b0d823a4faa519c2f11619004e0098a3292cf004c4b34a35802628d2271c01309c528c60098a3090ff004c43f4b418026391259bc0132c8d2cbe00995b09647004cad64b21802649724bbc01312ed176e00985da8bbb004c2ee4b1f8026580258dc01321390ebe00983ae9633004ca9b4b178026431a430c01310c12c4e00994209623004c8ec4b0d8026446a57dc0131c6d2be60098d2495c3004caa64a27802645a2498c013286124a600994cc923b004ca6f4911802652fa472c0131a29236e009942891ab004ca3543d780260f5a465c01325791ec600987b0918f004c92f48c58026490a457c01324c522a600991be910f004c88f4877802645d2427c01322ed2136009912c9097004c89040d180260342424c0131fbd00b6009802c908b004c7eb411d824a04744b545fd8ae217f2420c1cf023646d2089c1130ac913b60be84ec907f1e0435148398bb2541a41accaf0e57195c56645fd990a195465745ad8892574c32785d922c908d631a921682631a24064c01320f9031e009947a818b1cac2d640b7802617f202fc0df0261004e46380132672212a009c0130cae196448e88d50ba650b4463401395f2004c42582ed15c220e202ec2bf115d016e11a94c0803f0d4c00ec6e103da0e5a009c8451262017c009805b1cd200742b7801f084e13e202dc05f00ba016c58d8e49106a2124420405f8026017c42583530dc20e7434885b280bf004c06480c5016e244402f92d515f213040f9916f1099017e02d805f04c608c446d884f10ed004e009883f10961b841a980c7018a0e54ae5837a90db15c48fa4013907e24c4009805b086210dc3208afb0c82236c488852f10d9213e488852f11c9211602f805b04d520fe44389310026017c02d826b04c6190431d8217123a22a449482f92175004e42780131196007e42f805b1096591400f853f0a4e211200fc83f0a562312009c84f1cd2213c425805d00b6007c0098af9003a39241a98321063a20fc34382311cd613cc2b983e48b171a1c2c5484f80ba016c0b8805f00ba016c724883f04d6098c8868e6a909b017402d8e4d109e213246dc84b00be016c1768a269083236c422851d10812c2624083f2960b15242284b038a92060a57fc68709ed2bf611888fa945728ac7824afb879a247432a88d491c30f3c2fa40a981520192436c86d0cae2382513c22904c5212e57d8af9109521c65138ef4909f148c4224849a4a215dc02e92f11636017c4278edb1d9a21c4424860d0c16337a57dc05d00b639340a98e3491b714dc29588da95c3017402d8e488c1f172c3074acf87a617d2491d26b0d064792438c05f26364f1c312965c889747c4afb927912e60c14225887128d521de43b8922910b2bac32c8cd2889757dc4b991f10d0e1a14340835324f22b3c57d83ab09ee007c22586c715c22bf41ca888509a6193257ec2910b761932570c6c72a0e2214570824f04ba3ab257dc97323e21a1c34286810d1e2b6a57bcaf715f3016c02e817095ef57dc8f8868709ea0c14567868f2a6e25cc34286810d0e2b6a576c25315292b8636380cf0592221256dc64b0ca20b3c0ee4ad3991a39b47384acf860647c2565c3731f152a963549656954351b4570851d15b52a4e549819503263b22549ce7903223a42541ca8314f616045494a89a33246a2001c1930005215e5a7885716b129e653c8e9b01ce3a5253cc0d901b63dfa527c6c50d9a0e72526c6c90b8129266a493a319f1290e0468e78948300441554a3b80f602047434a3782fa516a51ac6b10a264bc43438a3094673f5c27b4a319ab6464a516cce91d5528ae28185071f7d139602c848f21590efe275803f077d138e27284e290ff21fc26f93a489c7138c0164a278a0e3e2a511c1bb03ed288601b8195249d12a624284a8943306c4a984a158b8e06f42de4a0f8ba628365228c86941718fc8ae4a0588e646ea4f1c5d326dd03f603981eb01f9267e4cf8c3a93c314fc29389d68db727e4af58c2d18fa2dd436d8d5c9367545c67f499f996e32e459a903d17f1266e7ec8d491a521464684499987e239da4c8c35506ae2a745298a9f147e40f450f498b987629840ea8ca68edf) (ReplayFast.packedGroup 6 0x4f845c2476f8a9a1dba55bcab717312dae9ef8b6a9d93340c29b89f28c0b1814b494ead87aa0f0c4884eab8d0e0c148c34e9580ee05d40b881b903ed29be29b8a6e80b70d5c02d4cd599aa0a8a2f3c5e71a093a4607582a69d171ad42254e878cb2258a740d525185d39d62e894fa96cf1a3c5b34e738cb22eb2738c6950dad39b62b48cb49cd3138c0c291bc9c8f15a4a8a4e458176091ca4049698a6633fa096c2f704364f8c828945517461ddc32d8577025a1e0cb1e8968986f04ec618825102e125d6177807304d925462708a588497092c31285d326d646044a883d907a625d43158acd0cb232124bac24b0c4a174c9b5892123022544a7b93ff186e0f644ba4d99a446180426c84db1a5d34ce32c8b3a92a3092c31291810ba64dac6cc89511a0a2b743158c8f079e196466049519a662544315824b0c4a46042e9936b1c8a0f3c28e8e349c8b147464c49519b3234cc4a84e378cb2336a71acae30cb233226ccc24b0c4a53e2699cd33049535364ca8537181534feac68cf90a7a2722699c6b10d1a248431285d32396460467a936b27fe34bc58c83ad15b534be1198225005934961b7833c9a2b02ec06784c097c70f245f14c378ba20f7c61b4a498a72292267dc3910b8533de0f2816a99eb1a342e994bc998b19646624cc78a5e14746634cf3924218941eb8b110bf133961b8813f0679338e12892d694b31ac4a8149e794a2073c0ea89e69407280c32c8a5899ab4f641534c49879217e2221c4430b3d275605e80cd03ed274e62489d319c5271e4ea8ce50a56271a4eac5370a3a2752654cc810af5326e2b486d0992f022c153485590aa34ba109c2130c9d32260f6951c8b2b13742ca94b0990302e4a274c698d1e135c3444c6787aa013a61bc68f108a2c4a60ec3d509f12a0e08d8a8296d74cac67b4b458ae613cc59fc573108a0f6c27c496f8b3e070c2b3496b8a6e14cc4b5496d92de25b42958b3e92df147429b896e93b7276c4fdc51d0a5627322edc1c901a1092e35a824b0bb6322465689fb0c4e1ad45a2862718d22daa4fdcc890496176c35a8cad0c4e1ad44fd8b459a0a45bc65449fb8c4e179e2978d468bb7092c31386b5183a176c6568d230bce3204313852b13e9179e12585db0c4e31e435a8cad183a24844fd8d051646522461486271a46523c35a8b451a7213342f3882b19ba35625a2d21d195127ee2ed824b0c4e254628e8d228bb7092c4a88cd50a56176c4a8824b12f24cc432b89628bb7254460e824b0c5a1ad42ed8c3f278a4cc439545db84921abc61889210c4a30dc9e28bef0bb525461258c1d0c5a2d144a88c99187e32ec347856f0cae4afc5714951849618b44a88ced0a562544125948f132a25c490a89df099a179c67989fa92a32d1460e86e112a20924357824b0c5a18946188c67187e32e45fc8c971936328c2c0969b0e560d6c8e34b4592a2092c3168b451932317461b89d70236073c29b8ce7242a3444a878c1299db14ac4d84b45849618b460e8b4512e214ac90a89a313be33b44ca4cf39056506432d936499db1334125948f0bce20ac4fd8cdd8b02392a5a2c625186e14746478b451e31254653f895119ba3074125862d187e298266eca7f19ba254629589508bcf1de417c90cd0bce2022674c4c71e31337661b93c2983b092c3138c1d1a8e148c6914ca98caa409a60ec24b0c5a307465385231931307660e8ca899ab2d4c998865715c530ce28e8b48983b1abc4908625049251a403b8c312b4a09a46198b41183a3fbc0ba4c1da8d2248435782491862189403b826916822354ad28c1d2ba208341b89365162e10ca65dcce70a6e275a654cca91a2e14ac4f44ca98a7a148c4eb4ca18cae28225dec65715e5092e35a8bbd049632246568c69191b217c645ccff0a6e27ba634c625028601dcaac81ed03ca31a4122833d21be09aa634c9210c4a31a2644c6250bb24f52628c58927d9295e2668a56849734746288a97177a092c35a8cad190231cc68e8d531912323223ac3c108e9322668e851d242a33fa628c52b13dd092e12589ef0a563472125cc8b177a07b461286250496347454b89211aa631446444c9b8ad2536465a4c978c3a126c7564c5183da1b846528c5119a634d42c0969b0cb20d6c5758355072d323669a85812c863092645cd1d186e32262938cae9903248431281ed00ee05cc09f8c6718d321248254c6786de0bac5bf4c59908a3c6262bc1ef05e20e4a628c5690b8e17042c6884884970dbc1258c3307253126295851d138930fe0f691fc98671abc6194c37a8d2092435789210c4a01dcad2826918622d040ba8fef18670b1c164961c98630c24a7f4c21a19a48b486d4c1d8c4a4f522edc5db2869306e09d8170981f04ec0164bfba8be2ed25f7c22f23e52f8e46d8a3097bf14f44f74bbd978e350429e89ef24ea2ef25e3cd41178b14bc67f4bbd8a4634722eec4df0bb92ece0f7961a82ab055480d4ba986d654242be817d20e12e9e26587d320452e460dd907503e52dfe0f683928a231624288498b8ae2171a433cc950afa160464b444b889632da394c581099a262a097c12f10cd112e394844b16fe2fe465c8ba5195e4f145308b9d17212e7e8fb8c98973b0dac0be8b938bda42425c8d21519452d2e2b792be931749f42f3945488971ca44c5844b136214ac64c885f1695))) (q (q (ReplayFast.packedGroup 6 0x14ee29d904700b914ee356853b05d612ec5648b91046248ba5c8d02b04d20c0c1264ac9a4021912356c4bb0d5a2b24ad183e1244d2b2625d8b908d5b0d4c02e91bf27fa1ab457b8eaa8a772b2425d92010a752e4631a853b87c214ea564c05d06a60c84111897306a60c7418286850d020c8426a8af70d222b2458c8ada9593135427b86c70eae2e441ce49c9aa26052220cc9ef076e27220adc16102b63aba20bd311083247a20afcac902be101420b8fbc95933ee472f840b1f6d250e97c85350a7e29da407c5d90bb9064e73b8e2f080a39ec73c894303263ada2eec80f0bba00b24d4c181190d256e08092fb2995250e76284051d8d1cd62ec93fc8ca72b2456f853512c90f1e01483e682bf39841ff8e628147211427a405d86a6057c57b805d1a320bc40788bb32432031202ec15f06a6017439a8943014641c44ad91b9231e40ac8e5826d24f20c0c488844b29aa0bac17883c70ca5256e93c805d06a6057c05182231cfa26a4838894315ee2b842ef95cb12b63914807d25b0ca139f6838808907562b824d4c2310e6a057c02e80a305d60bc4ae5927906a641c457083c70052112c14886538ffe4c0c32940a386a6028c190495b84d6482c4c296330dc2497a4a1c22920ad1cd6801805d86a6017419040c78c26098a02ec15f00ba4114aef835320e21a44114927915c2031c1d5831d0d022b6a0a6ce7d13d101760af805d0146463c81595c324f21a1c22591e1244612ec73540a382be08a41189279018e478491184bb249d0176b18815f06a6489495686df15ee08a4117822304a60974ae592790146211490c814d281a488c8218c95203a403c33387350fe6250c02e8e589287256c4d493f51285490e9218e4e8a7739ac22540c58a76031293ed1072b06211292fcc95072539f625089ba8a773cfc29d415f86a60c840af825f1cfa400c4d64e7d9cfa057a8f5c089088e2b8273ec35304b62e3c8f5936082bf0d4c1908231045e088c114925f262e20d202ed26302be3be473e805d1e01498e0af8ef2a4bf0f841f383ab264e177c91c8650a4bb4974304860b1f4949767af86071ed14956ae1892922c1194e25f84971636030c329525181c201aa927ce6b1069490e7af840b1ec548feae4864ca4730b3c13f522f8ffe112a916c64d0c9e02240645227883a112a90cc3530dbe0e72907cf451d260a1c7aa51eba3d6400a7f9cff3072d325605d8c94a0eb42f444790750985325606581f290cf1ad49b047f390ce32543f98caa8e6b1cd4735520b84d658cc1ca51f5ac6a0e528f5c25f2c6147a6988930695a712542e0441d883a2b4c21184151ca5346692c832097671b845d9453b9a3214ec29089d89a3327ac2948d18a3c315cc06384f2a3b74c3c98451b587b212ea891c1ff1d7e448a8d7d1af236947662bf8fa0a37f1a1418e51bd8942336239ac73527320e728dacd171a961604a2e51afa8b2578ca2e50bd819e42f28cdc1c92baa033c1bd5199a5c63eaa8cac0f90981464e7d28f690c163ed2822c353208a1a0418e441d9f5a395c20e8f96a31b190c36151878d4e5052524d3a31492323a6ccc64107a636624f9cb1111b64b0a295cd210a5627ca8bcca9702fa34d28bbd6752d02408a5dbd3f9176d32fe605851d1825301e681851d1a412fce5f98527180d32f665f8523197945d66738527191d457e1ae9679032254a202dc23100ee190480d826d00b6457a8b6d583167f0f649058b57167d45a637f877305cd457685289b0a25b251428e8946a24f09bc6834ac383a22b0a890c1cf2229447e15995388f9f1f3caf689c8961b1a04755474d8e9a087a508cc5b04c5047608e8b0d14210b16162824ca2370a8c1558c5b2ab5445652981d7151d10e63208438a037190480d510d8c764f52510c0db144112a607384a89c8303547204977804625da73ac0e51ce932263708c88a1ff1b7c8e34c498baa312251dc07d147543de26c941aa1e31a7caeb470f80b21c3a267c109099d3afe1588ebe84e309c432650df80ae5732377c0570ddd0fe624783f88f130ad43c447e7835e1f9a86cc03121e1435601a960a92ef00644bb471d82ca1c72869c56d241d431e0719238a15b06a48c64c39a80a13ca4f6c42313d9271e4e38c38801f0afc0074e75890245b257dd29315f5263e31a8e74829b053418291f0931b263428e8537131d26364c6852b180d42a604b9356a14f1a1c26d84d911aa0c7a4e6c5330a7e273258fc3c107a22c7a524c6b514914296299853f1391427635a8f3f20fb3c644d65071845e0c82830c687283657e448840c786a61a1c26d84d9018d3a568fe863b1d2a03e4825505f87aa316282cc22d20af0bb413649e5a8e6279221cc4b30871406e118901b063d413e6a986271ab140e603b8ff2a0371a14181830507ae510a14ec29d245d401e639862718f129ae53589ee9faf3f5c5dc4ff3a71207140b94fed845e57da7efcb490a6e25e27ebc53713053cc637090d499771b840f68ca492e325c465d4439879e10e2797cbcb0a5e2ee2793ca9b0c4e2a5a792c24b17a2189c5ea4f0d86aa0bb45c7487f8d5a2484312946304860f041e8802d027a21fa785ccff0a3a3472782cb651e0714bc5a44c15981630541b194b69ddf0bdc5c4497d92fa3bd276ec24b1771343e1589556973300b41e1801290ab343c42a4b85a19a) (ReplayFast.packedGroup 6 0x3fe412f81eb0829057e1b98b970c8a32b40af4b23a2ce32a41f04affa5463c624a1c3210b221b3c111822f1f0e13ca309c929201116461908287063e1b24b1744159f6e103c72f4403a89a4e22143c32106ae1a4414385d3063e1a1c3408303060a4112143c06d0c8a064e18f832106ae0d4c34283030b1602eca6b8ee9131209920afcfbb08023f0209ccaff063d01b60c98ed506a60c841b983570d2245c42ec95a3089610540368223045e0c64522880f172e22145c8844511aa0f9c0af84b7135a04e4143835306420d5cad18b970b2104e6123825101a204e467b428786a60c841b981931daa568c225841500da08bc1ab8a45172e17644428b9107ce057c8588603050e097c12d861d0c92184c2018f8a8c273dec7b6428786a60c841b981931daa568c2258357172e07ae20d84011cc101b6ad1841506a60c840c98ed5089617648b8837306ae1b3c3648691063e1a1c3408303060a2b6c5918911089259c4036806f172e489c2cd828703ca07ac5be8838850f468c2e1406d8892112c2ec8373234e01b414382471fc6193430985910b36011c063928720ae3fbc8dc81491c9916461b98f88850f112c8d385d90b460dcc1439667008e098c82b94d71fde052475a8e42850f112c8d3860306e6489c7b586f112860a1a036c44b234e0dcc1da92270de201b422591a706e617648b889430c9a16444d64943889609fc5a38eb5128516465be8591275d0a1e14388011ef12c8ead18fc6882b45c45918193882a0c847f88319045e08c41ab83530d222dec0c9916719530f9c33e8b90832720d45cb837302be223c8589219257603e407a818b0326328454b4b7b86420d5c7f88223082a39943679289045e08c41a986c921ee3e1c46a8b9716f61afc654859706e641c2654c44923ca39a4a6e8ca89ccb0c64117822306ae1b2434891870a761764941844926c2165c1a9823108961b3c944822f04460dcc1ab801308ce2e5c8d78e651f8a3efc12f84091f9110561908ff104623d4a0afc15f0829406e4ea93989fe30c7c181868506421b3c905928906ae0d4c48892ab1fe23b9e773858b0c9a535c80d4ff186420d5c90586cf25120c7c48892ab20c21a1418183530d92461c7f852ab8de2011c03692189fe3242c0ba8b5d04fe3fc4063864ca44f1124913804ea4331b3caa1847a9333222c0fd82a913322ada757ceaf0191482e18f830506061a14340868706420d5c3488885208b472c31a95c32cf6497c2c5804729ae098a7e3c3211ea70d5c4424b7b86e619145bd4eeb89c6158a751cf3b02ba3bfa143cf791ea60a1c7514ee9a30a509c1324ee797ca461482282d304c5390e7288f331dea390c74b4ed58dba461a767c0cf278138fea2b8d4a984f3b547748e3f1d9e3b9c6138eea882b3f1c9058fb7082a3ef27e3cfc124323f1a638c5df17212d660198b589847308c638835d179d4aa664380cf0b152f9605d80bd0ccd2f06217849717c9057e12f815e85530aa45e04be58982345403a92950ccd2e0635086d72cc220b2154c2a906d62e045f2432192e60c8294ed1a703f54a1e7338fc708163f02732ce651f7e102c7e2522791fe057a063c0c704d947ae32a8cd8a1cb43941514a11a35228428dfd57f1a11469e5ee8533182918de03b86430c6e553c9139389234e03e421b42c584da0b1413449c984a2187a190c9c9237e0c82757c08701823aba8dfc22f044647ac8df92838ca248e4325525fab8624a456d524f8d8e410a114c22912c5413e8278d5ca45f57a4442522b968e3fbc131826d0c76093268ccd3f1a3131be0e881cf18dd3d067a08a6b94d627e2913c0cb20ae2612912cbd711153e1e341931d10893dee7bd8f87050a3a924f5c9eb03aa269290cc3ff1f75482e20484031f7146e68dc89f8a40326ec32a89eea3d32ec466d836b180547862b8924aa37318b44f750e18caa2ec2838d1af1f1d3fb607982aa92232444afd8fec93932724190444f8bbe162a014c0290ad6113c65a5057819602e41794f4186e607d44bf967d1e8126864f389a0a08b0bccad3501b9fc6098a02ed01b00ba08a280dc96315ba14c45734fed8d0a2b2448846198c761862731cccf0a5e3302570d0e11a6d0d4e00f927920360d4c19089731fda2b8473191eb110939b62278e6ca05706cc790500f909210da763c6850d025192762c42f04be10c275bd31d14613abe2ef922d2026199a755c67d247d39f632192aa9cc7177c3258651059e403a722c07504d534b69c88562948b1764522900e9a335a344fc4b8f99b219546a843b9877234224e4c2311109056e72d815b1e75221622d8884922f195c6a84579922e51fcb3785791a59162e13f923e8453195c4f7405d8cae35042988cfe808b509435b401f808a007c1a98bb31a322e3c12d8320808b572c4b9801f2bee094412d804524f201741a9825f04460c7434386810d0a2444a33822909a642f420ed1390c9908a61c98ffd0a25007eae582290dc201741a9801f171e0e740f389c90b160c7200fc05d04520d4c18e95f7003e0e2c118825d0dc210744368e44883b4d04225885f083a0f842b885c30b2248aa00fc6810d0e1b841a9801f072e079c4e485129c8b4c0c915453ba2e2203a114d2790a760d4cafb822f063a1a144888229172357ec564c4470ca114eeae5853a8d5b3bec7c683251ec5)) (q (ReplayFast.packedGroup 6 0x324a680c04b013a2f9414b4ccda06650cc1f184e31cd9332e36782aa96a32d442938b308423472c31a82108a1f421428786e29953337c4da4a0382ea05c40dc81508423084402d8c2711f632a2108ca032b86174c8f79215042132c666d8bc18cb22bca108c9a914ee033c108923e9407570c02d8c271782280c1e78ca9a84a1adc40a8779195214cc5308b3509e22e92654c6b7102a1de46544a039782509402d8c2711f61adc40a8779172214cc5bd8a0309e22cd25e0d5c307a6174c8f7805b184e2f0442f8c69996219646428539199d2f06a1286b50d6e20543c586b318d226a45e080cf247e09bc5379159293d32c65738539159932a66858add17722d2462a836727c20a343794ca5892e15ea650cccd0cb22b9264dcd0519ce0fc46474c9393aa05ba63acaa714122acc754896298df47241a882ff16011d467288f5b1f1a3d1c8ed8750939b45748528537191d26d64e68c930a6e26d261bc6e11935309e31291ca984715a42b147eb83661faa5f7c8cd23ce09fc067818097830aa429381fa94df29bc55e4b978172511a4d2c27b04e10c669298319134a2f125cad09b216e04a214ec04905392e46660865915b929be32c8c029297252c29e8a6e970710ec8b04b7b956619645d84b239092171a548ca9119a12c7e68f8d00961b195466042a183aa0a8254ccd431532075463a4a918a32332a46ac6252301017646a8af080b7016c02e8a9120c92bf6726822880bb016c8f9933100b908c61ee85fe80bb08c402e9252958302d403c4a918d9248c229dc56f0a76592253bc58b019e26a2526c24113d709142c543b9877233624b9ce7b1d4e39e24aec27b21c9250e3678a4c91ab196466c405d92e601720a6c14d1361017602e823112850d8601995c486a73a1c4dd431f81922e440164301a7722f342b14297a45a021c06495d90059088e1b080d080bb016c02e830117de419418f86cf044613e4279868309b6429c49492e480bb016c180835300ba1abc12493ef067e07142ec86230cca0dda117d1750a3a14cc64c405d93d61a4402d88d512e20c044a18223045e3adc341805d12ba062c14b844a93d7016c4f5888491ab250c111805b17de29dc225931d11aa2e444424a77827630dc0b8867d04a2162c658833c928747cc02d453ba8ea14ea0ebc1d7128527ae180869108920c7c11192830d0619f49eb91e50b8a27aca7a4a55893a321a503cca10cae05f457249ebab0e16b24e9c6571565269618286570a5e2b724becc250cae2af231bd6790c6e3f524afc9d30cae257a4a1c1cf140d24466118b831729203e2ec93cc8c6f09bc0bb96248b2331bc2c881d71521186632a8657158116464d28c6f14a90bf6a6382fd0f36196c3c5930d11991056562865718e50fa61b1836717110c8632b862715dd0c0e2bb865b12450a1e0f885be83d703ec0af41938cae2b7209cc971293101b64f5895280b70c8403681eb082a01dc0b885c502ea07943678303050e0d4c02d813906ae1b240c98223045e44941f4912f027a043c259900927ae16f422285a0882b0c84367806d03d601dc181828706a604e41ab8637082a088c11783e902e204f44cd4415850e064a18ccd41060b195c5734303a3ee05d40b881b92ca50a1e03681eb00ee0d4c19083570c760a1c181817503ca49e4807824704d6461430e43038d9e1b24997428780da07ac1a98e9483d70c64143835306421b24367806d027207ac18283570d222bf41818223045e0fa489786c90d9e12cc29d8be5142a2e5c1b98ca5168e54bc98a8c270452059472843e99632112c9544319827201b41ea81eb0606088c7c38f188607064c143c1eb06a60c8436486cf00da04e418283570d2245c4ad18303044608bc18c880f050d0c1603a8fe70a750c0ead185d9064245c40f5841500da18ec09c835306ae1a4418f86870d020c0c1828adb163e0eac1f4826d2456415c0a48e4d24011056036813922e23ab482f8223063d07ae03683210d9210542c8806d06420d5c57e89fd1a7e245a0c9c13900da064c21581ea8b2304e4036832106ae0f341e98884827304e403683210d9210563218ff882730c841ab806d1fca04e420a88850d9257a48928ca4882b105409c806d06421b3c3648353032607ac216807700ea14ee50a81f10b8d1056190835700da3f9409c84150de248ba143c6cf0d922e5c143956f029e06e42e0428786e625f41144139850e01b41908fe506a60d5c36781390a761bc403b8b970c321644516461983ea0dcc12f86190b8a5a147a0461983ea3ad469f8ed71f1213ac53b459180da01dc586831e8a770c84367828702720d4c03681eb0a7628b48fe81712c0e27545ae912b01f23b1229dc28703d608bc111806d06420d5c1a9853b23fa05c4b038b5d027a03242c5453b86420d5c0368fe50d9e04e402e41eb86420d5c1a981ea827304e427b8223045e3e1a225c5e11d5d0a1e036832106ae1b3c34884f9050e088c11783190a76105403b8a2c882b4a540364287a2e218ec18f843500e224445e0861882bf535c179406d8642057c036919106ae1b3c3648691208619fc34084f3063e08bc591406d80da112c118828682bf0c84036835702be464441a41eb863e1a141818ee682bf01b422582312b8501b64a183210b220c64117823100da0d4c1b983570d921a44591815f172e) (q (ReplayFast.packedGroup 6 0x48025b4c4b11b5d1db63dd876c96870d5417693d2932709244c949eb89621d444f58bc693531d444b5499380ee478a4b8d1a9237610c24b5c9af16d914ae4b5949689631d446048c3d180e092c37087510d6a2fdc1aa82ed238e2d0c5d9839d06b60dbc1b88b69096232344b896490aee209c29549718ea2301c61e824b12e2264c4d44c3d987a27045fb4c3d8ea2480432a853719812d0e1768c3d1686098a61ed1a92701301e02d8751187a1d446048c070ea2322a603cc070ea218b47458c3f180e1f3c2f68eca980701dc6014c078ea2301c61ec9c1110930463bc865718e9301e3a88c0718133c344424b6991962da2603d48b00b61f3c4018fde980703d425f4bf78ea22212014c4d700512fd61ec927c816f006405b4ac98bbe2b225f9c6e119f5133e02a84ce979b016c8a341198ba604625e0c6a1273d2d2e01e90de95ab03947f54ad38856338a4f3c37d13cd02de01180b6941f033c5074a7b8342166253bc65519b529663c5915893e743444098fdb102a1f743c58d4104ea4854af39179204a4724aa591dc93d7195473149b3a1a220543bc827513662a5a4c9c30d10764ea44c98537181127063478b4a935f195459d49a9a31e2db24cfd3332c2255da4b8cd030a5e35147648c070a6629646594949810a02242b248678dc24f92406cbf30a3a514a3a8d37d024516565e08ad48a232b4c2e3418da52627ccae1412382460a5c0c6805b184e1ad494995c30ba60f7c1e983cb11b64b0c64886b7102a204c40f87790f163f6c3d0859513d6203428887508b2b06342e981232526570c1e583df11b64b0c1e9949d052e016c0c685d302464a4cae183cb07be236c9618c2707a63164120941f04de1ad4a4f899f0a4e304c81e8c5c8b27300c59d917714cd144628885230a4e2fdc8bb8a5c8a231444a6391771c96169c53d4511982214e45fa41238a22048c6488c27052e1adc40f87a1102a1e2c3bc805b1a16315453a8b4922ee302a288c123184e016c28e8c910d6e20543bc8b531826545c53f4271899a549a091c1230d6a063414b851110cd048e0c6829710ce570c2e9827118a226a45a6858f0b7e125c091457593822522288ccf50ba6570c94980110d1a1b8c8ea857509ba4b041838d0125720aac2ca859316c109c62e995c302860044358851104e209e49d99141179a5782433c86712e223ec4d7486791f629dc4b895c30ba6472c14b818d0d1a219c3588143187a1a1c904958722ca233261ec14320de4b0412c89a913aa05aa53bc5d3031a23ec61e497191f625c4ae194330ba6134c3288fdd119925c62e995c3195640cca19858b14ee032c0c394e912e132ae2e9818d187b293461e822e993b3a0471f4a5983da526a4f9c4d514b20f7c1e589f293d727ac2918539193927ae4f58caa98d357f4644921522112bee57d82629873050c9784b5184c655b40b549e183da26960a1816e852f269414b95c307a627841768c6893c34df44d2818d0ba60a5cae183cb07be4a4c46d83d325863cfca9f89e1135202f48dd938118d12bee1c98169067927ae2938d1a93c34b0c26b856b187234b244bc1c7112d0a5eae188fb26fa50cc4f0829705da174ca6b858a93c34df447d85d32b8627845a8938093c32784ae14297ab8623ec819943326fa0a5c6809380852f570c47d9033286627ac023925524720a5a4f5c8fb031a570c2e9937d286627ac13149a5831a26942b7921326fa570c1ef92930796236c346856f0dc21b445a585d3239629344d48a771a3e03340138389068a3cc457d95fc9a3f15bc52689a904c602f497a8f31092a57f24d2c6e12b8626941768355055659b41ce49a58ba6570c949818d11f64df4a198a4d134a29da676c4270b7933366998aa68fa7328c1da84cb024a1f4c2784c9395ba13c45044c058dc217041c981c90b41200e83492ff05f22e220c6c18d10064e049e595cf05da28425a8d1bb017a26a2596cb650a722cd2401c8fb18d2200c47d95c3031a1b8442f9033165a15a4a7491a12606061a596c8fb1006570c8e5863510be2786a1985d314ed200e40188fb18d1200e8e586b511f6570c949818d100648544d68ccd008e5912401c6350ba626a440180cd206626b40a8929e934b162c66682eb008e098a401c56f0796174c4d4880323ce166caa491fe9007125c24e91fe8ea32d4429c8b2c843f27846768c98842305f45af418d831a08442e9937d0ea21c2c00885d32b860f3c9be83c926f60f6494986b504e2269462d802d253a0dcc2e995c3079e4df400883d908a6472c61385e3043e11b48f38c870cb612741ba8515027a26d23a8d5c3031a0f3c1ec822e843f0a0415582611e8e3a5c7ad8e51007207fc10f470b889249ac2b68c87093a0334089421f843e1c2c401450f9c6245f20fdc2b306fe30120c6c1fb0422324c00895c30502472c2e985e30d6a4df447d943320664a74b3d818d1a020aac13083730ea2539c25d418d86e60a044d4818d017a46ec15582611dae3a5c78e8e51032a059492241fb8ba6084488795c31926004487283d32396178c35a937d18b6143c0fd89a88a1f15ac28741fb80220dcc14080bd23760aac130885f0976476c0fd87509927324c47d822e9927570c1e583d30ba6084488792930d1a1ad49be86b3192648544d44c93819e48fc13d884520261a24086909d1e32) (ReplayFast.packedGroup 6 0x186486844c786422e6a255c32104ea4d3c35b88150f162c0425584c7162a59e41088a1e89572ca458396930956164c0bb962288870c8413a84430d6e205440f87790f161e842f586570c0a4c0456287dd141213c48af8abb103a2afa3eec5e30c6e25f23a6c5d90b25181655a89ff155a45dc55545eb8642110c35b88150f1609d42f18b010bd612ac58a8a072cf117ae3c58415098f18dc58a4303a7620c0c9a344ab8c0a2ca222dc5771245110e34a869b0e990c8602d948b04ea116c31683210bc63a2c25584c7088645bc2cb91af0c5a178c74583cd0bd63e622f3c627291235645ea8d3918522e7454d44c784ea116c31683210bc63a2c25584c70c5a178c74582751fb221fc69f44c78c4e179a255c35505020df422985a30ae21b844e08cbb09661b443e78d8b05da361c07382e72a5a12aa190c4c708b6178c13a862d0642576c745432188b618b413a85e31d1634fc7ec887f0641131e13a845b0c5a178c2638e8b079a52d2263cbbd04ea116c31685e31d1612cc65d85711a9a30444158fd723fe0dac778445b80b6116c4078355100609d42b989c116ee522c5ed8c2f0d6e0cbc40a82170bd21e2c3ee962723ee0bb42638c9d05464f5c137817718dd200e429845b1a16522c54f81251005214e22d8b76901f116c5de47ed8cae2a9a3a6c6571569116e02d845a8887112426b916f079a475c9eb81c30885116e40782750fda15cc3a6845b21a220543c58695103a0d54429832f05ee085c2f4880905da0a8c1378d07183213348fb8c1290a7287c5af8b6517522c5240ed0d1102a195c13a85730d2a2a9c572832f05ee17a440491f7099a2b8a407c7ed0e9a116c13a857321a220543ee8bc3145e2f2c8fb8bbf11be2e223f6c45b21a220543c587791e5e1fb41aa8f05065e413410b82ed0546449cb10474d84ea43444098fdb102a1e2c34a86b50bc6112440784d723ae4f5c3a6857702ee176436c8cdf06b6196c32790d30b8a09bc62d83cd0c8a31bc9388b88901f116c7978275101e13747ec480fa1a220543c593d702ee43241af8c1e8fdb434440a87790cae324c553445b84ea15c422d92bf138221b478687898f9e36223a6d26b23ca196c67e4593a1a220543c5885317e2341a22dc27510da195c86888150ef2204c34a8ab3154e324c5518abc84eb178c02d82750caa1ad43a6862d204e333c745853d1376148c2c98cc884eb25ac32a8109042e1ad43a68625124218b422d90271762299c6258e8b05ee4f845a18777198215bc60e8b63004e082c5b38cc904ea336a22dc65508b627047868cc10a6e48023a6c96b0212085c19790e08b2701dc312880f086e125c26080f923f90da617c8eee86a3300c20141098ea204240908cd284eb0d9c39e412180b61d44084812104ea0d441258a9706d21a6435b88150fba3c2c6128d4111be4854af3436982121d4468e43518ea2042413a8369184a048412581090ea21d3454b8b6f1a420be434c86b7102a485478c878b0fba34dc263868302fa15541a8843b04de19421b4c69504ea092c35b812106d204243a885930f121fb430c896a8fdb1d440848c248f13204c7ed88150f16286c53e8a3d2cea337472581772c5a2a123a6c1090ea23c2a39ecfdb0f0643c213ac59306d204843a881091aa61d440848ac704ea347490a917928b634d230cc815103e1de43c587a122ed164e3a881091e16048602d8120854320c49d8412186d20a844d487510212186432c81211aa6092c084875113e5048627d81090ea2164c6a08bd1184a0d744208121024d186642f82a18542092c3a88109135226cc6a942a186d2196430c41218242075417b869b06ba0a8494086bd0ef605e4a6581ff0e9a1c9230cc1090ea213ec2c9896b19fe2f4409281271849164e0848751152d0da62588751021231ca15cc01106b1042602d8a770cae164c4f586550212092c25890d114262054409881d103e1de43c58fdb0fda1e8430c8a47057215ac1b4917718950da634a8be1113e22846008bff03aa4e2c82a90251ffe0da429c87888573092c868881f0f4220543ee878b0ef2485415c9177188e311446f91f718850ae612590d1102a1cf434a875117c230040ea938b05ae0ae42918bfc85730044155808b24ea067c08d82b8948f291c58e459394ee19544f581090496434440f87a1102a1e2c3bc84b10b26434440a877910261a5458e8be1154743342f48ce92a4d27ae02d89ea948f2ce459e8b0a93d719544f58cda9473049418b85f1279d27ae084824b21a2207c3d088150f161de432b86550962284c2c98c41163a4eb45f046198cae18644f58aa29427434440f87a1102a1de45238a391426436ca63903d219a038c84f4b138bb22c4a55cc26f2875042602d865515722cec2588c4b1762299c46b8a7705ee0d9ca0485ed0bca41448aa945517461dec89d8503056a12440848fca968713c428e877719923f6c40793e719b52ae632a805b21c21a6c35b8815103e1de43c587a114ee12c42c98c4a93d745dc55c432d85ee563c19644b1896218945a18bf689632da425887511aa512c65b489eb00b612c43a889f312d52da64f5875117ee0bb45b4853d0a72148c6038655178e57fc74592751905301e3a889eb17ee0bb45b48523180e1ad45a1864500ee098c32a83550546332493a8c5a980f2da429e8bc78ea2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x396c79d8057052203747bb807f21360adc86290af034a068c77f94d31e452866322826a92c71b84914836f06fa1c247f1896321ae095412c8251195a3a7c79d8f7716223e0c77f8f51055e01540d28e6e92c71b849148fe30e1209042d1896306fa095c1278cad1e76396c77f815b1ea2037401981a52b01258e3228cad04da056c99f92a712c521360838b0720c607bc1c5884d0c8a5202426cb0703de418c4268079008e52d44d6484d8482041c583838b20c619144d6826d0ade2ca41158b62820f2c1c37090630646471c59c8393072e0bac36785c70b82212c42681c72c960cf49488e4d0c8a32b47f18f3b1cb63c8c5888f911dfe3ddc06e810714312ce658381e716721abc124964b2952052a59ccb0703ce315c8318b3900f2005c0a595e120f92ce658381e720c62ce43228cad135a38142b7839096731b848e3875716720cf45a1c2630296009c00b823896730904594c645135a09b4aa884f8963b3d7c2468f64962311f43338fa3091e3ed2585d11d029528fe3228cad1f223e0ca40826d1f623eb472d82b301be3f8c51f81b50906014c7bb92a700fe41ea583d06301892b1e1258374822b0454098420380ae080a55fc5971c9a277472c8f391e4243a47704abb8c7e530a55ac6e1072e079c1a2420384060adc3b04a9395263c4c5498e891d7529f61aa838b1d2233524ffc56d277d145e556822d23be0bb49b480990a2e297c4ff82630c5a2c4453e451784821a342e989e326f62f8a1f1d5cf0d624da455d85f5156a050c31692750ba633d44f1804b07c624a426f82750a2d2ad611682ed15692aee9b4868d01322afc3168aba957f08b4176936d156b4f2ca9d8ab512152aee2e98be313c52ad6116818c93ff1ac44ff4aad86aa4da45d991bb13c52aae24c85c2954f501478c46658cca20e2551d59501a1237e2e988df2b852a7e355953494fb01bc0168c490792284e12f85fe87bb4d0402e85d113c208562b886e10ba633d44d48a4d18e20f746438a131a5e0c1c5ab82151466098c1a284672b0a171a521c6411cfa282c02e495392a62592505c4b3079e50447fd49bd8dc2282c02e83d92969254e4de8e270142290c4a945f58bea23ec67a83c51a5d294e5268d250b15291e2e9923e947f01249634a3da22e1d421eecc71005a34bc1ee95c28ba309242e886352869286e2e9926a9203554427b48dfa866162a3f7c3c907ba236a36ac2f90d3e05f426686d511be196c3ef87e30fde1e442e4890094270dc40a3833c8c4717643114a0982fa23d2503ca072c76085c15582a3011609bc0cf91cd22b1281e3bb877f217e1d048ac819f04de325a4ffc3092a0127ce05e8445194a084a4f5d23f149a496c13149bb9a9227e42928d28889f199c10984510056113a4dcc6cf0d8e1d5c1cb901d14650fae18383ea8c472df431149b3a9a634b24d4c0bd088a12bc2bd49838d561a2c4aac6830d0e2fea44bd4d3112e203a491c6432a9d227e8ab83e509e921fe03b8249103a3394178861a90db146464c480f8ad6203a30dc5d90c3521866a491bd196d0fae11083ea90a7479493595d327ae32040e18966903b18ecad2480f89ae34b2401d1e5089209d23eec24927dd1ca66638cbc8c371abc124863b16fa186a31bc445042518b618396048c0b026400940fd896e025c17780fc899f01bc26745eb83ce54f21e8c3d10861009600a802507ce54122f3c8e501a22d8404b80fc8bcb04fc67b4593827e05bc0dd833c899f02641ed804e898f0bb41aa8bb30dc215c425991c7073a16f450a836f0b1e2c84454900889570344430858f25724e843438a308887021c4aa43cd804e0c1c1208bb48657011c1f343218bb22df49e642a1847208248a4427594aa192a108c447005906ae72d850f1d3d05e61048262825b04b48158eec825b06ac0d78efc82531ad4a7589b8824f016c0bc832b0d3604a431685e31d160c8413a812d079a1764221821109560d7409395251725049e1ae88410c4a2e744ef81271a2214742918cf1054234c2255cc2f183250244ca887f0bca17b460984cd227508462ec95d304de12ac7ea82110f1a487481b84f11a1512ae6179409132a21fc90e8cbe88872fb463f8b9d06d6319493595d30cb609bc9a943cd864204b40bc832b0252189c13a85e3200e30a42f386370f1a485481b84f11a090cae094832b160104b60bc812906560bdc34d862d0bc63a2c190827511163c9c54f8a3f14a617641088a87024e1ca453f41278c4a13ec43f916f025a1f3c09342118c6e0844935432b8c5a178c7458625064209d45178f2517362f6c5c483631082260c43f8bbf0a3a148c76e8bcb05430f34a3b417984ea0c84094862516021a6c50f82a129122c9458a817916ee2d7c1ae87912c8605f4a2d88310aee2d4c36b865b27690a862249489164a05e45bb91ad04231e4432d82a082f32c9458a8637042259e2094c32108860a0425584c70d360bdc98086b7102a204c40f878b1fb61e0c3d085eb0252457c617869b2aba51e49d892b3268e40d407182b10922073445590a282531a6c35b881510261e0c980832f043208745f68c7f0f164cf43bc8ea905ee1a6c1b585931a0e4324629832b0b9204a40bc8809099e1d8a2f5c3210d361adc40f87a1102a1e2c197888b14a60e0c1c080e3147e467c7ea44c78956131c5178b8917b6) (ReplayFast.packedGroup 6 0x267e4978b9e933b521c6538a6103a2046ca878ca30ad632e4a2893bf187524be49790ce932f016c59a49838f9a1de451c497b82360744a87496d802a2b024b1c7a10f021e448bb450b8a1653f24afc237044e00b24abc14b123a0522185ca911985082e105830a92ab1a248088111163120a6306848f1051254e02c8081090e42ba4a1c2b1263124fe289851509ba4082480c15314a2279c0e88c6a90ab44540e88854912f2b4c9504855a24231b2384c579024e1c2442a8d2090af13e49b0483f8412016c11c46698cde2ae43344823a2c2283c92d481dab9e174c385480181b21d3a3c9c47f08aa208a3bac03120751d7e39187ad0a12123450e8f2a8e1321545704703a9562f949c386668b07160c5154605933a27421e3c6dd17190e3600b83c6867319146568e5b1dc63cec0b089f8829b0ac43c9404f809e0314355898320861b1c27989c2822b098412f82aa80bf15cc442404f822a0314a61804f00a2094c12b8259138607d419c889700be053219cc1f50976165c19c838d0fe6396477081611e71013e06294c31386094c12c82410ae61c0c302804e8e0709041ed861b908a455a1c6c59703ea4bf4989955f071a215c4ee8a4b15050e368cc8e58829b39344d84115818a530c08a89c280bf12ec989832325fa39340a68e571efe3d3477d8101034a017a08ac38d02290e76333864c871b0924341825704b209144f543398b2e12ec0a689dd1f55077624b8666822b455c442405180ea014408a8d9903ba255452141dda6da2ab208acacf0739041e19c84f680a304541258901020e01d42b78f15022a174416e805124b202ec5f2925b119901460ee8115049601d4346884d020e15bc78a85d105ba186c135838d133e3a7ca5a856f0d1a01441c88f3a871b1a341c694fa8c3717dc911438d871a5742083c10700e90db61168a5e822b01d40839639022a26b20eec07503ba096412891ca83bb01d40ee864120b20db430d824b1dc658e4320824b145a092412289571416048c127925b27d24a9a30dca43073b58e4516436d80ea2b3c0eec0752c7226b4124824100ea041c2b781dd05ba08cc5b142dda22e048a027c04f0025077603a8107022b15bc78a89bc820f58e4062407586da041c08a839d0e1207741b78371109201d406882dd07160bb473e895f04c201d44248e271dc6186c2df89c710ee497216ec47d0b4639f41fe895506fa389c7668ed31dbe0ac407386af05020b74adf87748d5f3b4c76f80e71d9a0dbc1be86f11cf217ac132896324b607f43af8ed08bd70ac4191825f0f263b2a1b6c1dd0e120e7408a86e1020e39f41be91c70bd609843e7833d29a62fac6c48ee306da53540138c9f029647b482780cd0b761b4a2f5c0710dc2471c03a809b067a39f42f5814b004e08e41329329085657a408489531c4e3b7c76d8ed9007639e20eec107022a0e74384880106e21c0c519847d07120e2c176836f1092168c73e83fd03ba092c3e78e3d1dbe3b8c12e8ecb0962114c49f41dd88fa0ff47138d891d9a38f476f8ec1109a07741a18e4d103a1abca3241dd9b12534c19d814b223a3acc0ee8ecb00fa068c7688033056e5512381c39d0e1209ac31287cf107e0e74381810690030df419e94d31002250c3e7836d86463b3476b8eb306da3b424a1c6e1238e0cf4a6a8027060e2ad48f6838f1285200637091c7067a17ac5a14709873a045408382450482168c1fe837d0e1201d412a85eb1092034423e88010f9e258e7698edf01ce344c3e4877305ce0b9414084d31da11c261248e7d10021c24724881d12ab092c480c7cf107f26344ed93a912d9207671389f71396265c4f8897b13b2132417c883f2045200637091c712be1c0e73e9498873b04541ce810689b73e0c7a890f91eed0e762b78f19296a19fc26d83d5079a2e6208ac1071cfa28b4083811500ea39f41ce857306720bb412d8b10873b1a3c0388b63048221342794339a05a1e5208ac107022a1abc124881d0c760f3417682690472005c7638bb4822b041c73e8a2d073a0454083868f109a0bb473e837d10020dc41c4838b0e062c2c19c880f0ad6061c01389008e0713cc2b98702900339f419e889712aa06e44dd880104ba13cc2b984b092ab26e4279439d820e39f4516811505da0e741c5870915f90e7608a82ed1fc6095c0838e7d073a4854400c5971376092c79d8e5b1f623b8c0b089dc873b0bac80e942f0b7653d43264115820e39f451681071cfa0454135839d06e2189490a8800909b19fc4aa480186b6062c4dd8597235e3c844138e80822b041c73e811514591e56363927a822b0e7408a870906e20df490a833983162afa08ac39d06720cc4120837106de041c80e81f3115203e408a843704a64e0208ac11504da554421941158d1e1c24129921518ce062c4228114873b041c73e8a2d020e0e74af0875709e51c0e0848b8e873b39f45168757072606e4ac5410f86463e447bb8ee30f2a3c8a083c107160e0e741249063021e4b9c83e410f86e2052c087907c873b041c1b88b070dc2418c191884d2452286486b839d05e2096c1308cad00f23cec74f8019002e134c0a58ee325c21c0c77f439d9432258c370880107392c46084854e9003435c3228cad29023d9c1328be526863ed47bb92a72a66200250cc96306e20c8c50c8a330c8a32b423e8f6704d2)) (q (ReplayFast.packedGroup 6 0x43e00d802b25261a3451a40c786de174c0158d5b0b160cc41b6401d820615343f3401580b600541b78371003a031c0289341021e0bc48478a330b1e084c42f82150f9e066442485be842b00541b880c700b60074028810f05e2084c176838906de1b841ee8fe1148e0a44258410f80b600740638051002a0dbc42f810f0ba617d42e88517247e085492d88de821f016c00e80c700a2217c9a0801506e20dbc370810f07d60d549148bb304261f3c6c481990b66131c255897126b1084e3588212821f016c00e80c700a21ac400a8371021e084c370801506de0dc400e80c700b6014442f810f0472034423e93410b461f3c0cc83fd10920a5c7f186af04c50a5e2c793a1247d08e6068858f00b61ac49a082130f9e06644248a711d8a15c495c83ad2aa5084e1248622821f016c00e80c700a200541b8836f0dc22ecc0f786cf0b8e02f4358934100b6239442480f5021e042413182490671043e3669031021e45241d88bcc821f005c00d818729d2113cb068a44818f00540879049002a0dbc063410f810602148478bd710c9007600a836f1e1a0074063c0c30112021c8b98212803b07b4786801506e20dbc370801d021e1e5410982390b86127443b807322e6199c92d80c68473084c24b80d100e62f9452280c6821f0074786801506e20dbc0878b170425043e00a8371146600740f68f0d06de084c24e85be80e3208c46f401d83da1b8400e87950b8e01c400a833b06e200740f68a4f066643b409d83371e1a0dbc24988e51806098c697888480e300541b8801d03da1e54370836f0b8e41cc58d401d83da00541b8836f05e228cc58d84990b7d00563708c57238e01c4087801d03da2dfc36782eb002a1e6409f8a330472084c58d8aaa84732c5c24e85c2802b016c0428023010e0054041808912424a4c32882392ba2095caf992e110d5043e02d8051010e008404480bf029653d432840718d6201c4af0851280e305143e981e70dc2471c34384db021e016c42f86b12682315c038839505d628cc5908445093620e418f81091c4e0a5c3698ecb12622de457a821b1aa90c7e12782912ba248fa14bc05b0d0e217c9a086e1238e0f7471381998c8a1fc2038c5c529d21f4c0f386e10d0e136c0878c570d9e20d41228beb00e23fa495c4071828a1a1c3e981e70dc2315c8e3885f09b6043c367838f106a09141a2830705ea1714a7486b1268216f42bb866500e252040cc86250c8a196c65483dc80e301c42208297085d01c618f807107a10a5e02d844101423b1421881091c4e39e476685eb1da5066637091c70d62199412287d30d0e136c42f934100b6315ca4086250c8a08541ee829717de26d429582171be639ac4218695033241a241acb21163616f23f8ccad1dc51f4e37091c70d0e136c0878c57072e0e4c36686cf05d61e640a38b1b01a212645f94799867a53d4b258a4c8d0f050c0f6929102e5136e02d80230dc2471c949801504724d0442f8837251a3b2c0848878821f278435886e1238e043c343867b0d0a2b6a087c85f0dc2471c8d286b12682315c1be9207067e063c0a38249048a3f8c06891610b1e043c1c98757042627cc55181dd2c2228fc3228cad14f2496426d410f848a09249a0805b04ae09548078cad1dc657ccb4a810e8e5715e44308faa8a6309d42b04387ab9e4f2c9b482ed045a2842181c1ed0f2a3cc2089c28d070d007e5308997003e32dc0898109190a195432c8caf045a2b32089c01f196e0c0c1ad8113191e049429889cd045e4c0465c8ba50d2a2dcc8344531803e32dc089824b174a522c2984113822645b465745fda756408a181ccb906062fe2298cc8f024a044c657801f196e4bfc3128a49045e460490887d28607044c65785d3003e32dc1818ba50a62323c092951717821ddc32d90bf2a821932298d1ef29f6085c31288428607044c657801f196e092c42193a9042e04948f78c8e8227007c65b81271972092c86888151306323c32b8acd11920fac5a2401f94c204bc2988b35003e30ec0898ba5266220d2089c113194e07540978caf1972596c959857d0f3219546518fdb06063212298c113194e14c40978caf0bfa323c4369047187607544c1923a8bfb044c6538cb90bfa2e94831923118761b1c0ea899f17f117f60898ca7197217f461d81d51d0648542be8ca28bfb04bc65786df0e5619541aa87f11909044e0978113187617f478688348bfb29840898c3b003e2cd4a438ba505ee14c44d88ea90eee1e0c35290471931044e36e811324622e92089ca61022626c465c9409132d044e36e94390bfa044c5fc45fd825e17f2089c6dd197221442bb85810b7a25344c08ca30226124cab1814125765902428ca6119724d1c4188963132d14c60978835197214c45d28367133914c65fc8cb906c6418c61d412f9576265c0978aa5193104be27d8bf9065230ec1b98cb9174a0dac17f812f13621cf43bb8799209a531c0e5816f24663c740c88a60865318fc801412f932e04bc5fc419f8d420ca4a56905c825f32e417c812f0dba521c9a08ba519320dac352878510a22bfc647412f994e04bc2988c8e825f26e461d86df05f232e40cf86bf174a32641b5812e937332e41b1884114c126761ad90ff1875067ea438ca7133a2b3453081d10236543c8118ca30efe135c3a0940b033e05dc04693d71909) (ReplayFast.packedGroup 6 0x20fa048c0db0e1a024213fc15300020ff4a4092f50842393a0fec3ff1ebd00260048e9283030e847af40fb890a120c7b48a271ec9023e03d827f0c920a047b4808f05821d4a076c0591ebd034e7b08081218d00ee0b18ecc8003000474981811c9e03ac7968167088643d407d8f631ebe12040008e9301d63cb42d580ed1eae110cade400980763d7a000c1fd016a02f400080bb01a63cb44638f570302393c22180fb1ec60d84a6292850e020a143e58f55227e3da43248009076711fc7b04361830208e62358e4e83fb03ec2318f6281a70604727802f0002110c07d8f630b5656e40b386f90dfa1c143a592d31e2e07f47ae956508a6116406941fd8302393c01784432b721be438280fb1ec61184ab241819ebe03a474980f11e5a000407d8f6303023d740fe845308b23d841d584410472152478b83611f9a3b321b0c7390f9656ba0fec0fb1ec603c479680e91d2639d43e187052ac906060788f2d01d23a4c07d8f6308c239d43e287a91d863b32069c8e91ec1000607d8f631eca16940004009888603ec7b180d324923ae2000cf651ebe000474983b31e5a03c4004844f1ec100260788e4f005e002407d8f630906110c88980f71eae03c4727807b00b203ec7b184830886034c05e80b9016a373c22984610c92191c7ae8f550756060415781fd0ec642d43b386fb0e224b24a628361035e3bcc0a9804d1e2e042c4ab41fd850a0abc02c8273246e07f47a28b19095620040d781b31e2e042c77943b380f6016407d8f6308862b5400480fb1ec6120c22183b31c9e03cc7ab82af1eaa126c3e287c321561eec3248f61074a1164871924d087a14240c7cf170a92063c77943b381f63d8c241844301a60ecc3e28463094500267b480091eae03cc72780f71e5a110c07d8f6310421f141d9c4430df60ecca62400980f6016407d8f630906110c06982b509521f043dc9261128206cc7ad83c91e2d00067af80591eca110c07d8f6301da03ac7ab8f2d00023d8404080091ed20ad456a40099ec203a472780fb1ec63d9422184b100123d72258c483006a520a004cf61074a03ac79681a901da3d5c02c80fb1ec6120c22180d300123d543a790ab21dd00260258f6101da03a472780fb1ec600241b08299227a20fa1b0ce4f06c23d12004c0fb1ec61bdc3d68009220100060768f5701f63d8c24184430002344a004c60317c900060758f2d01d2393c02c80fb1ec6120c22180d30f8a1f0485584b1215a00044a0800902a658dc78b83f309f6534a258c0ed1eae0ad41578f690c923d52255c6fb1d71000602987c50f821bec856800100c9126e22180fb1a263d8a235c1651d99113e727802f01f63d8c2419511088703ec217cf6307a3101c7af40fb81de03d47498e4f07a203ec8be43e3881e3d7a1eec5c51de503ee37c870501ea393c07c8f2d01de3a4c07d8f5701763b340cb8f1b236239047a2828124b63d521e8c0f51c9e03e40b38f2c87933bcc08592668767058476643b19b1a1b421c4d1cb0892208a152c22d0ea10a4e10b8c26823b04744d58a5b02362caa07ec22d01fa472a13bc8552cf9046648089a081fb174c9b6822d0d1a47bc2ff829307120464ae7822d05260a9407e8c5b07661a342ff83890d9e098c13b92f51fce4ba213bc22d05260a941d983b10d1a17fc1c486cf088609dc13c89810bcd09de11682a50c7e207400885a10b0a06f4137862517ae264207ec3b3045a0a4c15283b10d1a17fc1c48011079247bc9bd863f26da26b407e844307a209642c988c501a20cf413b8c0e87a3098c2f292cc876708b42ff936d0d1a0a4c1c4801123de18fc9b043b18d1a08b42ff829307121b3c1d884450eb6479a1d8c22d0bfe1a34149838923de4db408c43ada3b6007a1c7d37516e90e26368847305550bbe210911285270e248f3936d045a0bbc13082e905da47bc31f95cf0b76572406682931fc207dc0ba890a871308b42ff82e92b9e1a3423586d1052648fa1b8d5170eee40fc85f91c30aa247221b7c57300250db61378b830aa90d16233859b242a0f8219dc0dd21190ce641d81271c4d0cd65ee8127170d0cc68b88b7c863f0b4c62d923e852f010c2d7829f216108e62ae9548844712542ed42158d2e183c9e842138496049a0c6c07f22f5048e091826104aa096c92e8f511ece226c7da41239cba181c3068e5b04ae393a087c5490b2d031e65686451f5901c602d929300e2031c028407180e24a4c00a83e2818f01c447796392526005411c807113c64da402582ed045a59ac8d48b5080e3174c949805b00e217d447d893100a20894184813b0fba294a038d6390ba64a4c346801500b601c402886b119ea063469784df018e2b6a038d6390ba64a4c00a810f0ba229341098ce5004e089418394f316ae09f410a818702461134385880f00e1048e949822303ba048c11ccb3f26c1048e2cb81228447165c8f386370b36048e091872a842b28cc1114213821e0054b1c85d10ba6294c526858b02760dbc50794d70eae2bec58c8856821f174cb01862d0ba2162a063d293126258e400a805b00a2063469783b304a6016c94980510ba21a34063833d00b64a4c02885d30d1a458c087418d831a242a087d63919ea174c34686b1002a00ac00d84df1ab6043c19a821306da497c12e85f70eae13dc48542138ba61a341d9936b15b5))) (q (q (ReplayFast.packedGroup 6 0x65c04881030346126c0e380d50e3e58542558f5d0e8e166c3988b0281ab1d241a340af81123b3400480af1c9e03547af840f298a0b0c78b81950e3a060c04884a91eb90b0e0578e4f00123d7c20794c50dfa1f5c37c87a70dee1eb421d82c31eca3b342ae83ff0b361d947ae84fb09d60e8496883f70a8a0efc247862704290ffe21d80af05863d942ae8e4f1ebe103c24c80d51ec63e4c80a84811de502be7af80af1eba12c47b1840707fd02be7af80af08ca3bcc766840109b60ffc7fb8f6488cb3b340048001037205a403c8017008e052c7ae920518c102be7af8ecd00120ff41ff84b1085a3d747b384eb015e3bcc0b484651eca140499687af0f66420c3eb931f0a8a3c5c12594ce88cb16d47fe40af9ebe0e8476684eb00b200dc03d80090002040428384db1eca06f423292d107ee02bc92e94cb12b645444b387250e5a0bec7aa87a70fb208041df90bb0a89119627580370f5e1e9c23283ba89b750ac80c932c87ff3d7c76680091ec6024406d81951e2e0fe4779848109b63d942d283fe89b7157424c9014890300242d183ff084b3d942ae858487ff12043af911087f306dc7c9900d1ffa042c78791fe87bb10ec1618ecd0012035c0d481970b4e02440ed84b10e923d741e4d0ab05e50b0e72780d500c73d847668e4f0062002403195bb1ec5018e72780010926018c2608ecd00620024229846908ce3a4c7ae841b00ca0f2437b81950e463c5ca1583dc80c73b3472780310012018c37b87ad0e461f94a158ef305863d74179d32d1ebd0b0e2d18e4f0b3615242bb80891d9a00c400480012b8e3d9c7af8b1d0a020fe42c38f69036a44dc7ad423f9d9a00c400484931ec23d7c207850103f708fc03241e19ece07842128e4e83c33d9c49085a3050202440458ecd0012000421480471fce07ec907826505860bcc1be81ed1e5a078422991cb041b0f848a68c5883f702442148fe703f6016c140820d0002558c32541fb9ece24842d180911d9a0024000849709b6096c7ab82851eaa19241678f6101a207ec0f28f5b1e5a0dfc1ff81e089b7125c2d1828101163b340048001241e09943d89471260607941be845303c23cb2212c42508c509a61348f4505163d5c1fe84db1ece10347af44db81223b3401b800904c212ec727845301aa3c42134c091003e109c048842904d1131e2b783e088c702442318e4f0852007a231cecd006e00241e486591021107e20f801e81233d8c2318f631ebe12041e88ecd006e0242250c4a1003d0fce00091ba83073b340ca81030dee1be4397870503063b340ca8001035e06b47b28f5b0932232c45783f288bf3b34a9087250e0a117c99044ab9d9a064408180090956452c72784b11eb90d1e0008b1b09263b343999133098e3d5c3d882c7068d131e766810303461ccc0c1854900022c6c2638f690012038c0ed85a30b363d747668103092600248a585a70e363d943d6859909f63d7c24792d0898f002416482d51eae11ac7ad44b18756011c2148f2889573b340d196171ec6037438e8f5d0b363d7c2a4840f2a55126e0d18ecd02063bcc24d8e4f01ba436438e87331eba060c254c5490b35126e0e5816f1de63b3408180091fce3d748a5871b0e463af47af446b81c644620fdc001010e21dc7b28ecd00122cdc24b8f2d165e038c0d48f17032215340ed956b1f99034e766800900023f4c1bf81fb1d26077c140908901a61d12230cecd0012071c0de81c31de63cb478b81912c31113ea5d90fb0f25110e3409522888300d4adc43ff88a6300a1d9c45308da0ecc25143f39eaa39047ab400d834a5864283800d0e890f26a6280d523110d8615680d0861f114c22e91a91d250b962a38e928473127406841338a0e3d7a006c7ad0e460fcc006813282af106c00f40fb861e151201dc40f0075023e2078507007708fca624009847200247b181531fce00ec796808f0b7213e402d95ed1d99023e766803b1e5a05647fe8ef2801300ec796815300020024047846b1c9e46a43788571205e0bb40fa408f82a6000401d8f2d01f6023c0ab81f0811f002401d8f2d02a606ec0dc833d011e435c8d486f1231a576c9b6805b06723b32047c03b011e3cb20abc0fb0b463d7c2408009093e00ec79681530002373c0f3827f1c9e490c07082e52c224b1c7668453002e012c0ab84a31eba3bcc3e283a1029642ac27d83f285cb373c000815300763cb407d81e711e509fe47986f081f73d7c02c800900763cb40a9800103e607d40d081b7037a06ec1be8f171eca3d6c03e80fb0de245fc140911f1ead03ee01d8f2d0002054c0f9808f8372498c727400984fe00240a9803b1e5a06e40a58021029e000402d805103e10026749803b1e5a06e40a982e51d9a00dca678f17032a00240a4802101f6005c27d80db093e00047af8059011e3d846cd83fd00f2490a047c03b1e5a06e40a98ecd006e533c78b8195029203fc01383611eb606b48498f550586023a1b0c1b9029200841c58ecf115d0b960048ecd00763cb40dc81530002373c38981f12682217cae58e2704963d9c12e952f02110026004827f9de60564766400980123d7411c800102a64bd4a40805b1d9a09fc1e995ec84ff00ec79681b900123d7411c800102a64bd47af84811eae0994023827f1d26036c0f981f10b460df468987c90ee60b941738f550502) (ReplayFast.packedGroup 6 0x3b342d380a5014e007478b40a7810a3d7c00685a7008600dc00d8f61091206a40408009000201642068f6704be09847a28f5701c6034c8468f5b056a44dc7b440a58a023d7a021c037001a06a400485a70086076c04dc0d705c9010e3a3870501363b3400681a9006e169c02195671c9d026e766800d035200dc2d380431c9e3a4c8d8932108a610a4023885b14ba0784106825f0c7e1d445314043806256e48619134806f3b340cb82e4801b006c7b0800d090e3d7a006c00d085e00dc7b4800d07c6393c04d80a51eb6069c7b281cb00363d84040800100863d747f3816f038e259c7af8f552d06016420687171ece1dcc12f82611e8a1b9c7ab4043815e003601b8f69014a3d6c0d38f6500363d840408ecd00020034727803101ba56e40c686f90dfa0accb4187050e963d5c4b380a708c2070c74985ab1e2e0a547b181910e3a44147ae400d806e3da40528f5b1eca072c00d8f611d9a000404d80ed00860accb418f5712ce096c0e181c71e8a3c5c0b78103032200341308fe71ece3d742f783a32c2a0efc3d58720801b3b347b280371ed200040528f5b013603b4021968312ce070c78b8191038e3bcc0048f630b5600347af409b9eca12740e58ecd0012373c07280d701c63d8c7498f5701062c5c13081c71ece096c0b78547052e3d1430090d71eba49b42f795db09d62712021cf65006e3da424e80a51eb6069c00d8f6101023b3400087110e2e1ee438287730e8a029c7498083008603ec0c8809b1e2e0a040e180d105920b8c7ab40fb834e006c7b080810e221c143dc8745014e3a4c85787a90012423423591530b463d5c7b1960f04c210a47b380fb1eb9029e0d38ecd0012065c04891b108d607641408f5706fa51c201bc0a51eb6069c00d8f6101023b34004865b05820604749803701ae065c053818d1ebe01641d284e52382048c3a2846b1ead0636029818c814f029c0c7c3e31c9d029e0c08e931d9a065c06b80a71eba02947ad82c1034e006c7b0808100123d7c02c840d0e2242347b387050b46097c13491b08303029c7ae818107a2060a0c6d0792b7106060538f5d014a3d6c1608f5f00b206040c1c5471ec5060600d8f610102000407285ab1d621f2c0aac3b32375029e07680a7015f10047af40a780363d8404080a51eb6069c16080a71c9e02bc06b80e31d263d5c1308f6701f61e943d693371ebd03ee00d8f6107463b34275803f077e0eec2f78453053a3d12057c01b1ec202040d382c1014e393c1d18ecd09d600fc85787a9061e0eea053c0530836037483c8440814b3d9400d8f611d9a00040e480a5092a23147aa80a71eba00fc27583a3015e393c029841b01ba110437b86f90df61e8c3d383bb08ba3a4c04188771ed206349a481a3034a063a057cecd014e3d742758f6500363d840048001015e3da480588771d26021422e8e8f02063c5a057cecd014e3d7401f8f65039200040528495118a3d540e5801b1ec20aec057884f010a020c78b8bd71d2620cc22e8824815f006c7b08f551eba00047ab80af085a097c7a292370ed21efc885848a815f3d5415d8f5d1ece3d7c99b86070f69029e7b281c90002029424a88c51eaa006c7b080a71c9e3d7c1d280af1ece24842068877109e3da47ac925d0f6a48d2057c4290392000424a88c51eaa097c1308f451eae080476680012206401474940a787c63b3405285471d26065c23140a59d9a00247b185ab014a393c0188a72814b3d8c00d8f611d9a3d7c0528f5d08aa029c07d40a59ec600047b280911d26020c43b8f6907a23d7c00d8f61074a02bc7b3842b014903ee22a8ec2815f48d485587c52b5d02967b183d1003d028640c90c70ed502467668197012102764b7859680c73cac284872d0f6e45aa00dc0af1d26018c021801b1eca3b340008f5f0a020274229846908da3d8c7ae8db11c423b0a031c01b1eca02bc749843b1c9e018c0aa80df1ec63d5c234829d1ebe103c024c5011d9a00242a381091eba13ac07d932c80373b340578e930012006c229846908da3d8c7ae8049003602bc74980a11d9a11b47ae84691ec6104c23780a51e2e00046e7818103223cb40de88f300ee007a0c0c0af1d26006c766846d1eba13ac7468a74814302bc749801b08da3d742348f6308a6000404d8ecd0012010c024ce4f29761be43d38ec31ebd006e0578e930002028476681831eba00fc24c80a51e2e040c03e80af1d260004140829f0036010c02484511c9e3d142a48053083654ac7968b21055a09e47aa820104e61d8c0c086ea853f02bc74980010139060e05783f31d2503562da84c0814b029421240a78f521f1473a40a5814a02bc749843b01aa3d8c0aa8ecd001246a42368f5d1d1a13ac2098a5b00ee2512052c0af1d2610ec06a8f6302aa169424191a908a611b47ae8413014a128c1e487c4814b03547b180af1d2610ec0aa91a908da3d742098ecd007e114c37885a5090605dc00480a7014a03940738f2d1eae0fe414a908b1de63d547a2850304021fac262819a82ab393c070806281ab02bc749843b0002373c23480d51eca05542ac91a92666393c03180df01ba3d5c7968391053e16cc9ad4155815e23fc74940d58aba23fa057cecd006e02bc79680d7032e0f740488f6501aa3c5c2ae859b1eba13ac7c98ef302aa168c2ce40d5815e3cb41ee8f651d9a)) (q (ReplayFast.packedGroup 6 0xbf20c6c5d9089506261fe86528307046ca0541818996201ca76416f86c619a20a4c69b22aa0d9c10b814882ab085c51e40fd845a03f43a84149984e1bca099c24b21a104ae0be90412419048e4f7853519fd048636f8910823f35741b18c7c823b1b6c54e410d8ad2492a07dc9651552047c56f40ed8c56007a06dd1ef0ea1035e91c8bee811f3f0c7838e671d4a023c7e040d589ae47e2069ca25062d02be08e894f07e226fa056d4d10bf500361918fad1cb63a7c7bb800108420032055c69d25b502a62ea85fe814f05f41b840039f223c8c79d8f771f06000c74f409b851e0c52048c04701e201e2042c55f03110196048808500c62d24299801f014a0194411408580ca0244116809b0ea1019621d8b770d2a2c540428b5f00c62d2450f817d23861f7c3f188170f221adc8648064814b477c3a84085812202940428750814b112404dc09100c62d242998f052cc6007a048c09116a6018c619409196da02445b2809b014e007c0318b490caa2cec093853712f232ec0528b24814f018c2998b48814b4ecc2bb8b77104e0d8c58a409b84262db2048c0631e0502161168ccc80c7018c666808516da018c1524085935e018e0318b6510be576ca4f406584962c02031c5a30a462cb48b78b52809322045ba404381be48dc01990e6807f538c0b7403ba0fe433201bc363158d00761b392da8037533cab7944b0ac500368a18eb880170004a999192801331ec7c84001803a002c7af800d1e5a006c7b08ecd001200dc7b180011ffa393c921803101c207ea000c0371ec600740068f2d001606e47af801b1ec200046e785a3007605a401f8e9301b611646ce83fd08c900fe8d4827f08e62a2201dc0371ec6006c7b08f5f090e393c921803e806f00740058f5f001a3cb400d8f611d9a002402185a30b6a16e47b28037009205a4727803b081e3a4c87185470f663d743eb92408093003479681b900363d847668009000207c40a78149299e47dc8d2810d1e2e47c42a68574806f010c0058dcf009200dc0068f2d0086000400581b9009207c4ae585b91d9a47dc3e74049801a3cb402185b51eca00740058f5f00363d84004800102d2050c727803b081e3a4c64c84b327b20122021c01d001a3cb4005801b1ec23d7c1d28ecd001200047fe8e4f006200ec2078e9321c602b42a387b30f4e3d743eb8ec309d6114c2a293d9024100760068f2d001606e47af84fb0a023d94021801d29ba3d8a00ecf5f0016003479680431ffa393c2078ecd006200040dc81f303ee13fc28284fb00363d841d2848700b20204004801d01c200fc7ae80650a46146437b86f90f5a1c14841957d00c60544919801701fe3c5c372812b1442173c17d8e93101259b450292c70f0a4efc1968bbb2af2455a031cf5f0016003479680431ffa393c207801b1ec20024766803101c2019437b86f90e0a1e8c243801d1eba00040dc81f3074a04ec0318e932cda114c21f4063801a3cb400581b91ebe006c7b08ecd1442116478b95891c75010e7af85011eca13ec0068f2d001606e400d8f61090e373c2d185b51ec6101c01f8e4f02d2053c01bc84d006d00fe0068f2d00363d8476680090062038422780651eba1c043e584a308a61164b368e92806f3c640068f2d0372006c7668009000207c40a794d320c6572c78b93791c4e44b44e7817d1319002e7af8ef30a0e3d7c00d8f61074a121c0058037007e1c9201bc01b1ec23d7c779800b00860e9424383fb006e3b3408080590102002400081351e5638e4ad083231eca3c5c7ad808510ee49747b3825f1e8a00f421f87bd0dd608048658f548087006c7b083a5090e1ebc01fc7bb087d00de7798f5f00363d8476680091c9e00c401f818f006e438a01fc1331de5007600d8f61001252ec07087010f964fda005cecd1de6040400d8f611ebe121c0068f2d00120004229801d1ec6002c7ae845d1d2646a495780631eca125406a40378f661edc80b87010152532a005cef3003a3d8c2298f5f001a3cb400080371d2600fc727842900863d940d9800a808716d425e400b807e393c28384291d9a006c7b0848700b2002400094cb0e5a1c9c3db90e3081a3d9c1308f57097e002c24b8f68807f006c7b08009011d00de0c1801d88a6006c7b0800d1e5a116422a8e932cda3d72006c001003a0244749803f1eba003422991ba801b003400e8f631ebe101c00d8f61074a42ac00e8f63006e2c22006c01d001a3d8c2d480e500363d843e284a6807f010c00e80911d2600347b185a900363d8424481a91d9a00241d18455089e393c0fe805b007e0ed407284a30f8a1f1c3d4874b0776076c0928a891661010e7af83fd003a0244749800d1ec616a4072801b1ec200041d280431eba140458490ab0f8a0552021c01b1ec20e94006801d1ec616a4072848908aa128c3e2803721562c2200ec0430faa3b34006801d1eba13ac2d38009014a02bc2a04043803a3d7400687ad05e500de280800c803b00747798ecd001a140ca9087270e9200dc004809b015658642d1804307fa006c7b0845f1d2611c425d409b801a007477985031d9a040400d8f61091206a40408009013602ca00ec037003a393c0538f17010a06fc06e805300363d8400684890352020400480010b4e08fc1b0833a814f393c766801b1ec21dbc006401d806e006c7b0800d0912) (q (ReplayFast.packedGroup 6 0x13342a988ed120615dc9ca430f80fa020418791c50e7640fc8ee82fd120d0c3e13f88c085fb24dc13f82fd11810c2632a88be85fb01f403f82fd10c6471439d90bf241a22aa17ec93304fe01f403d82fd10b222f436e85692a2a227443d933d0f1e1d048e7921511690bf6455807d00fe48343c7874112660bf418488891c8e244a184c07d00f6218c8e7921511cd0c1e10b9384860724cc13f889d116622f499e83c710f50bf636e891285e715bca8e94b51e32151c2cd85c10ab628ea164c89506c6224a161c65511a50a7e361863f123d09fe01f893284b709fc5b24239a526257c4ae802c84232a6432a8a69189a07546684147803e101c79a4145a1d60aaa083c85f001a05140938107240a0f4c8b78b8e828b041c051920507a645bc5c78bdf1a81041e35d86c723ed028e90284d52cb245bc1e1810723ee15bc2b580a3028a145494c89d52029051609e92790059028e2f080a2820f47dc083916f001a1b1c91481bb026329f413c837a820f47dc36391c6814709ec04a402981120842006c0290456003204ac64d070a1942006c02909aa57e4006810903e61a148878b8e8097435c7f6807880530034342931d001a0c1c051800d060e0c24016885f0d0a00a402586b109aa24a43258513028e4302025c4d52571003604a804b10be4b0c2ef85e10e6a1ac400884d50d1e48148ab91f70d8e49cc0a2800d2516042401683d503ea174c25d923100da577c6568238801b01341d79013010e020c490928f049e49b412d825d0019025661c92c280971ac426a90972586177c008804b12a20252025c95100950256176928f1681012e358801109aa1a3c945813105da4e0404a804b020d08e64308f4280db1644036421f9efa3e2c1bf8f3483870ce40decd890da1064e0de82388303135c884412f8caa2f42091c4e1294100fe02d812f024600fc4bc8529059104be01f812f00b60ca45b6412f8dbe410c01f867d0cfe4ab4831812f15ee087c5808b77143e2c545b28ba916be200c4d7412f824600fc831812f007e016c5b281c3135d04be09785191a1504be32a8657025e14645a4412f8dbe14645dc8c0b14ea2b746608ba92bba33c2091c03f0dbe49fc02d8b52807f1b7c93f9043007e04bc14f82f302463fe4321801f19ce18fc68e83b70b960bdc34981810cae344432a8ae313fe3322091c29f02461b7c7fc86430c7e007c161851b0a4233e4786819285e70a7c36f8ff924fe418c5df8bb90c860b9628d801e853f0a7c36f90430cfe13d2164d339003d048e14f86df208619fc27a86df1ff2190c31f829f007e49fc76c801f024610641db852919cd0a7e14f86df1ff2190c31f801f05871b7c93f8d1d0a42146c6a0821f19fd0a7e831829f13a61b7c14f9063025e172c2f183b5007e3fe431282c3042e17cc3fb87812c762e22161c2c3277e11cc9c042c385da1b7c91483551ff2190c821867f255a418c1f0914d23ea03c42798a0505550a7e17b812f0b96178c1da803f0dbe3fe431290430d2619f4956927f20c6195c189877d0eee1fd42f982170dda190c14f835505da4efc88d93812c52281214fc88515c61c2c2668ae480430084ab4412f8dbe49fc9568ff9025e190c109cd47054a348a097c6df208619fc78c92ad1a0a1b7c9568ff924fe04bc691851f038627d2097ccd70caa348c6a7863d0a3604ba0e1c2130dbe49fc83181ed0806410c33e92ad1ff256642b8870b03860984602421f8dbe2bfa109c1ed0dbe3fe493f90630b821b3c3ca82611fe500fe01f86df20861a048f892ad16e200fc9569591255a00fc682803f255a2a6c01f92ad1ab21b7c821867f007e4ab478c92150426351c69c8ba9185100fe36f927f007e4ce464c821f20863fe433f8ce71e32455c25d832923b6097c8d49381110900fe36f8ff90c86087c821867f053e00fc8ab82c199f20a96290801e807f1b7c7fc863f043e0a9483186df24fe410c33f821f1ff2190c31f829f058213cc90a84f50d9e165cab4803f14063ff416183f10fe62232161cfa10a063be2160c2a5242a007c1f885971f4214a44ee42a59982195467f429f8dbe410c34091f10cfe3c6414f421f843e139c36f90430d0247c414fc7cf0dbe3fe4321927f20c607b4b22929f1e1a01cc130839306061e54a7185110b82009c2698c050b5a12fa10fc6df20861a048f8821f053e1b7c93f8b52843f087c14fc1250dbe3fe4321801f0a5a2a3a10fc6df20861a048f8851916c9084e831829f0426049451742138426418c5dc42138dbe410c33f9063242a455c78c829f043e49fc1098bbf145e2f0c36a8b88853f418c36f90430d0247c4580421fa0c62f6a01fc6df20c600fc1cb411d823a0d5436481f51e321a0ca5a9215168e004429d859b0c96504c0ee411d86aa1b2436795150022087c08e429d882e007a14bc7ff003d0a56314801e851f007c29c828e8527016c0d1428fa802007a13fd023183d09a6535805b0092046c7938a9c83af075c49d895903aa25820ebc1d71586280211fc04d1799084e5d683290caa2f22106c63f110900860138021168a0e32027ca8d298618fc02741fd84961ada0fdd037102e4f8414986b683e747dc36386be83c31a6ca1b41218dba04820edc8970751076694985f4838715c44d441bf8836110205bc027016d068e0328b748323198c879418f8d42) (ReplayFast.packedGroup 6 0x19dc044865081c3038412b813f0372057c21586cd0d8a09547f9815f03720954070825d038a04fc1fe8ce5049d095603b815e838b18ec070417396d62c7a09fc0e104ba095c31d815f00ee06e41fe8173049e071409f8334849f10ac9c4824f0646369c0008d6b1b760374212803301620adc15f8ddd1c0e2c5c32491651c0237fc6cb845705dd093e33a867b067e4e220e1c6750cf60cfa0dcc1b901c219d433d868b0d1e095c0e18df9067e04ac60a851d17b9070e16394a48373057c0f681e30cea0e2c0a980e107fa10ac365867b0cf237e40b58d6b04ae097419f80011b7607fc01980690dee425430b8d91246634b42cb843b1c0505ae0b48d911bfa141c095416184c235aa0afc68f0d221e22070c15f0d160384702816b02c227e412581c282c335ac6d386cb0d9a1b140b081bc82d7381421586770cea09540008dfd0c16187c345868f138d057e070815f0cea19ec0dd81b90682070a0afc67729ae1a2c0708e0501ee1b2c34686750d9a1b14068873704d206f2070c0e1019a02f4067867720962c5c58d864a81c3038433b816b2706057c0b580770d961b145b081e5289a26020b5c16b16c2093c215868d0cee19e44428853235d093e0b5842b0b3e380a0b5c0e108561b2c33a867b0d1619e4065816b027e38141a0824b03920c042bc8e0282d703840b581bb066905ae070842b20720cd2070c07702d60bac36580cd01c2212479840e19c0a0bb403b81530cee1a2c070887f0496355c6fe860b149a0002070c0cd05e20bb4175842b0d9619e412780e11636212c2b091af1c0503866b583fd1c02494438087cb0dee03840668dfd08660b14013912902a2114c6c890a10ebe381c24e8e02858b1a3434895510589093e066842b0d9619dc33a86790c06187c9f9824f162e12749ed8561087635dc7158e1b1b8a38a45ac8e2282d70bc417586cd0d8a28cc0f18397231605aa21dc68d0d161c220e1c6cb0d1a1b34362868b0d1e1a440e143358d1a1a2c19a41f781ee07da217c6cb0d8a565cace442b89f604aa212c1ff210e467220ccd6b082f38042058dfc866b0cd46fc415582aa0cba201c21906210ffe0938d4080cb07f440a877900ca43344be430b954219641854231846608c21fdc1270d6a46fc2978d4087f32b7432b8cfe878714cc1e143bf842e0efa076c625243e03b468243f380b60192185c72906150b76b2882dc87c7284c8c0417b92d643340bd43dd8212085c3bc896b219a30921eaca33038e0d02097c12f175d0efe1df8ccc87a3197c1b843cb92923baa022c1fd00890f2631f86c281530f2c054423184621d421e3c5711e290efe8668a6e83fb092c86883bf291a07f21dfc3bf001a092c8688af3078e092c8689256878f0efc97683bf001a092c86885950496434471b43c38a7233e21dfc1fd0d2e092c8688d59049643442ec8d0b0a66443465c40a18cee1a3454a407b80f602821ddc07b22a10ece03d8714875f01ec41443a980f659a21d1c07b16950e7603d870e872301ec377438980f643f21c2c07b280d0dc603d8fca86db01ec96440b380f602ca1b0c07b0dd10d5e03d86e486a301ec38c434f80f642ba1a5c07b0e2d0d1e03d86ea867701ec851433980f641ea196c49d2ba90ca631994f8863b2f940ee84972ac6283218ac1ed2bfa322424a8350861f42fc81f817d06da4722184c6850d02097c4e443078f22341a181c65514c90bf62978cf085e72b6432b8cee859304941a542c3a306314a14fc22d014909fe09283172be242e20cdc22d147904ce1128c58825700146c4411383722be203ac05b00e90206350935480ff062c06580cd073901f610b810880f701ec095807d123e04cc093407d80f604ac03f890700fa434449b407d80b6222403d807d0102092c61388d51132085c116887327c219643bb88d7207e0f6418a407f80b6044c03d819b024e04ac03d807d00fe09fc49594250d6e03b448f88ab060e029213fc07b04fe4344312891f00fa01fcae7937d0712085c9c28a6e84ff01f403f892711620c1c9be419b825601ec099c133126d04ae455805b102a1e2c99e811380ca01ea03ac00d00e901ee13f88c1022601ec439411380b6222409589131266195c0898abb123d044e44c8863238a1d043cf873f206e075408993e0825724cc32b829e80f70bf4499807d010201ec187812b121a21a448c819b11da470c3f18743239e22441ab84430639066e499830f0256246436e886905fa243403e808100f61afc48184cd0336072c179412b861e244c499968912661b7443182fd04fe01f403d807f025622ec48282c30d9e0d5c0088883114a23c41b1920d0d3e21043c7834f108e1d042bb9487239e26041b988dd154e3c72161c2fd12664784161412b92661b74431830f0d16020403f82c906060c2432a88f700221b442b788e3099604ac453430984fe0c22181c93304fe0c2403e80810aae1f844178581099a01fc0959347290e224a164c93304fe01f404082c911664784008830311721e3c3f08556859324cc13f807d00fe0cb43f187e10f2220bc906833906521604a2d9487268e0b2219cc93323c22282196c07d0102470c2ab832d002223f2196c9330dba1a2c36891e10ade233a194c01111450c568e188e6861f218c13f82fd126601f4040807b061e243446191c503aa1cec0cd903f0996))))) (q (q (q (ReplayFast.packedGroup 6 0x55f41fb932d07ea375427d8dd7091e022401a8dda808700bc04580051ad6024c033842700820ff402180870226050437b87ad1b4e03740b38dfd1bf646ac1fb932d091e13ec70180351c0d050607095b910fa3692089c0f91195010e02180698dee0ff443e806880870b4421383fd0f5a014c0218ddf1bc20fdc99683a12afa13ec6f283f51bc60724247808910920cb46f4405387fa37046df83a12afa0fdc99683f51b8613ec6e2848f0112221c01a8dc880871eb402983fd01c208040218df11bde0e841fb835709f6141c07f8d8f066e538a021c3fd0085019e1fe80e11bee371c06f803300ce1bdc3919095226237640d682d101c21b34107811301de0aac2694113810e088c8c588cb165e38ac6ca815b127a368204ec0e104d9024e345868f013a266c01780050c06024c33b86750cf2144c08987d1041e1932089c0e104c50276002808b012612e404e81c9118a19dc326409d811612e400286cb0cee1b142e088cb0c99024e301913881170014017868d0d16007c08986450c0602749828d6501c235a400f86cb0d1a1b34345868f07c211c422980250556357c045828b012612bc25b81890e0e566c86280d122620b446b3409d805e007c0dc809c822735e40dc8dc6807303846f891311ba50016002802f0072044c31d8dc6822700e400281130c7635e2089c039000a044c31d8e1c822700cc002803907fa180c07086770cea070c2138df71c22187c9f980df0566044c1698067028203e437b8e2b0f5a2c84abe8e248387001494a8038828306d40a0406987fa038403481651b0d06fe0ff92ca807300bc00f809d003e00bc070868d0d1e06e46b48d6d1ae20acc02c84011ade0f84233847108a635cc6af8487007203641458c35034e06d46b18ff71aed06e600f80e10d1a1b34345868f0836103c7098df107c211c422982ab1b020a2c2878153031102766b2840f1b81022e00f868f07862cca002c08b005e02740dc80051c5638440da8d791b8e00cc0708df70566037c0a08e1c835b010c6f34141881e06fa002c6c50cea00bc07086cb0d1a1a2c33c864507fa33b42868041038a05040028dc51bea386c15981df034206c40d688491b26367c91982450385077e0708df501be019c37d838912a6123c7118e2d0c92010c6f2400581c206d40028def1c26037c159848d0a020e720a0c0e11bda050406f91b2837f12341c44005836a014c070800500ce1bdc3d6932d1be2370415981bf24d2387c70b864900863782002c0e101be37c428080051b0d07166b88d770a0200146b041bf836a12441c441b98cea022c33c868b0d1e14344cd41419c12382c9968e0e813b19dc04380c1247d022e33b931d037203840458d79005e371c0a08e151b6606fc37f877304ce03846fb8e110dce0b8c6f382811fc5022e017814100821a34345864507fa06e40af81c50966022c06f80670dee1be437e86ff0df61e8c382874b0ee6084406f845301c21b343628399092a024c04e82b303be36a46d58d7b08d236b486a8e3b12a613ec2a48a7a813b125436586791c12382c6bf84691c1a435427d809c83bf059c06f868d0d161a3c34881a706fe0b8c0ef8c550a5e2a6410d8b2681171a2c070868d0c8a12cc22983fd005e01046b78d631ada35c40718ae90566069c04580590742357c2348d73090e254c19c87a90cae0ef20e2c02f0082057c0e28d6a842336f440c8da2838b038436686c50732369c346868b0c8a0ff406f80670dfa1d2c6fc816701be1a34345868f034e0dfc0ef8c550b4614bc108415f81c237aa020c15f1ade01046b241b98d8a06e42da8887238e2d720dcc5b50d1e1a34345831881171a3c345868d01c21b3404582ab06310506346868b0282109c3224141805e03846bc8df71b8e384470e80df0066044c7fb88870b6a0ff468a806708a611c437c8d850e0a024a089cd79006603846fb82b30d961b343628db3034e044c2438e251b0636147e983b0822735e40708df701be103c1c440358d961b1416a81c916460cb2017c03501c21a3436686911ad637ec0a08253040e3814aa88dfd082206e430186072af6381caaa824b005e360c0e2402f9ad603846f580df0cee1a2c6ff8651053235f401796090a0e147c6c889f9022605d20dccdfb1bfa03846f580df0d961a3436686c50d1e06e4aa983ab1bfe1dd40de41b981c237ac06f8dfb08ce05848db8dfe828300d46fd8d6b01c209ac213801f081e37f201ac0e10d961a3436686c50d161a3c01a8e05037a13ac8df8cff1a12569409340359ad600d4129800101c237ac06f8e070d1a19dc33a868b15da37f41fe800e806b03840a0826b0cea19ec6f58d6b000237f406f8035056210141d0801f10fa18ec37b86f90f5a4cb47019165067e37e40dc86491bba4514991832501fe36440e3842b02a106e66b58405006a03846f580df0d9619e46ff848721aa0e2427d81a10a0e364499a92330ace1d920a0c68d0cee1a44129820703724cfc14c8651076a10d40a041b985a6081c12980e1037219246f58d6b1c0a35f46ee8285055e24e20e2c649054d06e60dc824d0c0638140708deb1ad637f46ff8035253506e61da86cb08f21a3434582491c0a35f46ff845d205105866fd84711af9057e01a80331b7d03866fe80e1003e103c0af81611c09057e070813f881a007a070c0e1010e) (ReplayFast.packedGroup 6 0x12201ac3b7003d00ce03389df006600ec0fe8035150e010c40a8d35130633c2021c03b150e00d4678824b006609fc2998217014a007a01dc049008600cc01a8cf1007614cc21c801e806b30640198069024e07f440a8779219a0be401a8d3d18ca01ae40f87a1102a1e2ca6390db2b6650ea034c05b16be2a1c034806b2c9e01ac0248109046e089c4848c5880d745b46504069808607f440f803518c6305c4b18d3c80cf012402d8069003e019c03580872bb6042410b920300862a145ad93f103f9021e033853719e101ae02280671a7a016c09381fd103e1e840358a172c9a2c3a035c069003e01ac04395db0605021e033806b0a6e29b2035c067024e01a40fe88150ef2007c29b811b062e085c08495db19e101a629f80679a762a1c02280490066521c69e94091785014e071833a809334c402d8b5f18320be401a8c65150e075469e8b3d06c624bca28879b0ef63444092878b042e0ae4678943b240a09bc14492ef15ca579c1ef90e4808b319401ac0451a62005401a4045807e34ec02285231a210116022804915ca195c65092ed1a69012601a8071008a00fc69d852f05e5011601a800d007e0bf469d4035807e00d469d8043824e34d201ac03f1a7600cc01a803b8212085c5e1832f0c4a23ac650403580662f0c543803511aa0f641e78cf1007314cc00f403585ee05541648cf08067016c5af402f824e31ca00ec323024e31cc19181271aa61a6c1b3801d005e1adc1ba882723a2204c40f849103521e0c3d08381056a038c0198660805f016c1918127005d00ce3cb87e906a20db402b8326803b180c1b3869b0d6a016c019801d28f21e7440b878721a2182462980488067016c1b3869b0066007c3158375104e474432f865d0352038c19181270d6a246c0d1833b051a0cba019c05b06ce0c8c093869b0d6a246c54b81a3281200cc35b91d11026072c3c1803480670bdc1b3869b0072182432f865d18a61af43c281d3039a1de401940398c56007c1b39265105a20c43c387a10706072c0e7805b006b1ad40d189ef03c201dc8294033a81e0cea017cb870d6a068c6128369006a2f4435a81a318e62e1c34a803325b600bc16140338d6a2e1c63981a3184a2f441b4803312361a5416c82db007200bc738939d10560a0c52c402f84761ad45c38c73034630945e880331a9e1764312865b292600bc68e87770a4e1d745c2403997021af40cf84910cc206a43f4834a80671a54312803305ae0b6c01c8043233e00ec629403597a2246c6398035008a00ce05583810c1200ca022c6950c4a0b5c01c82af00862e0435e819f0922038c0d4833a8087189411d860904ca085c9ce4039a2b2528c3c682170f0e4d3413240358d2a353c2ec8035007245642fe878d0f221e2c3c388310f36314c0f086d720d643c41c182b102b20404020c49106e100e6137864d0cb64e745f48b80806b1a5496d8c210dea4b742488201185500ce3ce878718a500be0d18d1d17a20da439e400f98964ec466d4005801e0954002400f803e37f42068e05001e001433a868b04b20282007c00f005e001403b868b0d1e3462017c00f000a00bc6fe8e010063101c00f402f81ea3382007c02f003e003c70084071bf900be00780e11bd6196c00286cb0d9a1b14345868f0d2200bc70285c7142a16f4078816b12ce15dc6ee803104be06f46dd82a3050603ea018c68f19be27ec095402f81c2003c49080050d9619d433d86cd0d8a1a2c2e38a150b7a03c443b8193072a37e4169833f17ba01dc1989592801f001433b86750d16125c007842d096638146fe802f0002187c3058d571806564a017c005001e10b470289210966125c345868f05a621242178c030271003e24b800501ea03846f5868d0d16007c25f800f04be19146dd8dfd04b2180c000912308020582007c01f1c0a10346fe40078826007a002c68b0d22068c07080051ad612d4007801f02be001c346826304d6085c312863b00020ac4017815300d61bdc37f90950ee60b8448b832f047a01148338204805f1a2c34881a30d961a3436686c50d1e06f40188d0f0cae2172007c0050831001e0028e01001e03840028d6b096a001c136868d0d1619141fe862501c237ac6dd802f051a467438087cb006603846f5868d2aae02c415a82b3094a0dd4b3b402f8d1a1a2c3228dbb01c237ac1fe919d0e021f2c019868d0d161a440d18d510436555c05886550949003e6b58007000a03840178deb04a63814007824513da081c07084b5006a0a04348868d0d16012410b8677209e48fc1378299185a35f4a5191691d7100d6345868d1aa21b2c34786912aa24cfc6fd847b077100be003867718b6555432640079ad6001401780071c0900be31d8417003d001e301802f000a00d41fe82491c0200e43fd87fd0f5a1c046fe90dd000e201201cc3fd0c0618c4093862e806b007c20884231c3100be0028d75005e007c2048d70805f18940028436801f19dc125831f1311001601780050c4a0272002c0050cee124c24b864a800b35ac04583fd000a00bc0498067084e0104021800f022601a407087ad212a00d401c80df10fa44c437f8c771b9500d66da90b31b6d003e1fe80e102821bdc3d69095006a36e46e08db500a6037c00782d51b9100d61fe80e1006a00e66f88dcd1bde0e840df403587fa44c401c8dd10742)) (q (ReplayFast.packedGroup 6 0xa42b684490216138c0958cb48053049c089811701060114091821701320faca858993025600a4064802d04ea0f0408691af0be23e62095c0771835048e09381fd102a0fcc3108779219a576c1869620822f044c0a9812704960114229828107d601dca8581ab022e048cb4b84b32012306c01441238b2e46bc74e850f1cb1045e95d8449084e3c22089c1132bb6049c0fe881507e618843bc9023062619bc338866d0be24a5c6054113abb60fcc18687ce82230fcc18687cf07e6049c0fe88150f9a1de40888cf914721ad44a5411187e6049c0fe88150ef2408c1af410d896615c42238474821709eca8c41058cfa1c2a081c2e904f20a8c5648b4081bf07f44098fdb04962b1c835938f0cb6037a022c657008a2bcc34a886f10ea1ad402d81a3024e07f440d87f9102a1e2c3bc881304960df400a8ae7157a55cc866803d0caa0864568810304763f8c1228249149a2bbc2e486850cfa085430895270cb6197c08283a70c9e18dc1ab834708921dac3b1803305be09cc2be938f1ede3dd41ad83d4820700f41918001172a47248ac817702060d6c1c88beb0b9a4f5ca9384d1006503ee2b08032808b195c2f18415008a049a070c69904e101160fe85e300b601944be87ed008a2bca051c62d013d00be35a830a8017526c004c009001607b40f289248017002400583c32a16007a005d275001300240f681270015002601780090146576c442402f81c200bc09381e903c6016c5e2812717922d9467c8a8b121e0494980862506420fea070c12706fa00745db40df88b600ca06ec12517cd036e2b8809281af39ac218801e81ab0f84026838d0c2502c636e898b098e5582002c005047d02ae002901e81430014589409f800a28c204ec0050da1025600291668127001495f408b96aa046c5404087939a010e0049293010e01e412f94f7045a174c1f18b3f242a174c0214089845a01e2043c00922da002404384bb00f202242fb8296810f002403c8087252604ca044c08700f20024044856f09ee503434184d9252602541048c58811312ec735801e810f01e4119800880f3007c0048c270ba6036c35a805b034601e4a4586b710261e0c40f87a11fb620543bc95c30ea24c04af687cf0a4e14cc1e1822f14ea342c2b89211022e021c682808918aa4ec40a491fb256619741e8408990ce3cc42cd8274810f342c3a68c0a80f314cc5dc406b8ada00ca00dd47916f500260938009001700745e84009824e002400f800b0035019eafe81c7253d006e09385271a39002e9778885024e59cc4e08127001325a400f40038066006c8c0807907a6019c36385d3015a472c94980030c9a08241eb829100d61b8c043800901760b2c135842900ee002c1438589138d021e2c68185079501ae00285d3000619348e5918100f20f1410480ad00d60a44325844d00ce1b1c94986e10726021ca53891d2cf646041e9826b00ee3462043c5d30c9a472c8c08209015a0a441c9929307ae0f2c0858009256a3252004c5d30c9a00248e5406b80f2472c2e980030c9a0b34004c8ef24b5000e36385d3015a4a4c00193ff09c63f742984003800a460403c83d300d6019c36486c70ba602b48e5929317ca4ffc9b584e3104648e493b858b0196535c169826b00ee021c00186b312aa158c69685b7186e271c91280088007019c03c826b00ee00048c092930ba602b49ff84e307a61b1c19e80711366534c61185b70006271c627860b043d021e00292931262174c091808711d2042c28a40878a16488203cd3ff00d6035403c86c70ba602b48c089290a6101e603580d523021b1c279903280d7174c05691cb2526112450d95d30412138c52a91e4803700cc00d95cf00f201ac06a86c709e501e68e58449148901ae2e991cb242e291200dc0330ba6472c9b5801b0c3a4b64123925a803700142e99293239602b490f832927fe4dac49884e30d921b1c331806b0d12177430a8079003649b4952401b9c8a09ac1988077030a006ca7e4079800a30dc03c8e45066216340c28c2280f307ac952406b8ba64a4c8e580ad06524ffc49884e300b61b1c340811104160c241e585130ba6487c3648437000a16bc93740699f4614047d84067aa9e019ca0986c9021a174c94980ad27fe138c42986c70a62485490b406780ce4a4c2e980ad27fe138cb44805b0dbe1b2408686c72396085c4918abb2826162cb3d80cb29ae34b4135817700ee26544bc897f2121019e36f86c9021a1b1c0a9806b12462aec00d80670d4e076c03440678dbe174c05686c9021a4ffc94984e30d8e01ac4918abb06e6054c00d853100ce348c55b887080d7054c94985d3015a4ffc2719689003e504c40184bb0ffe01e405d858a80d307d47264067889a174c94980ad27fe138c30188032d1204340a98067124601a45f287031fba16ec3338ad7013e032c1698abb029e000400489a71d0a3a8a034c5d326ba002a033c6030ba602b48e5801f09761ffc03c825117ca002a024c2f706ce1dea022c2f900d500de868881f0f42204c7ed88150f1659d481e834d1c96436c01b81af0576038c24887608087025406b827d24b500ee1b387770ef23f6c3cd934702fe0e0a019c045006634ec01d805b16be010ca098d3880870124a438d3d0d3a2a1c69a8bc318320da42e5835d12c64d0433988311a2213f436c403b8792) (ReplayFast.packedGroup 6 0x7f440a87790072002e02d8013005e0424116800b03fa0f7440a400b801e00bc084822d003a002a017c045001200bc01695db001a007c0098527051e23e41f58c58808b020c004404189ae00ca017d16d0011003e0078033242a0022007c00f005e010403880448083003c01781fd102a1de401c805b0f16002400980630082085c144804912fa4eec54b404985ba0022022c01315d50106007802f00b601c4032403980b60efc084402f805e00245678042805f003c004802d1109003e004800f002602240178043020e27044f2402f801e002493c802d05da0424110822b16c61e543ab81e30261003e1f583f30072085c01781fd102a1e2c00481092bb6133c03f800e807307f440a87790012016c00790cd00c5003e0078044805f0024006805b24f20142007c19b0013003c01780090026322a004c00f001200be14f8039005d002e009812e801300bc0058009001e3c3429783fe8013016c0078f0d07e607f440a877900120494297825a801307f440a801300b6003c7868bd305da2a3c1ee804101be0024a11400b803a004c5e8802f0082002c01c404180263c2a017c00f0082007c017822d0ea201241e383c28093342c62a800f005e03f4364822d0ea2309c044869500a62b1c379865b05ae479c4f1846d055501060078013053e33fa017c01319fd006e02485a728a9003e35a807d001e01d400d80b50fb5006e007807519f201f41e1853d003e238400d8659136d006e007807500360fcc03e832300f2085c1978921044a0f0c00f88d507ae03fc4708cf90a7a148c0178c5500823312017c00f003601f41918079042e0fcc1e1801f00ee0cbc490822511c2174c31291fd03d2078c01783212cf609ac175858a80eb006c1f9807d064601e410b93e10efe1d04299801f11c214bc0078a8f00ea003c35a81290cb227f203ac8e123fa072c667892d15cd006e03a801b04962abc007807d0d6a19645d588e1174101d603e801b001e092c35a852f17422ac44708e72803701f400d800f00ea0764470802e80eb006c01c8d0b001e33e403e8b9100e2037c029cc5506c6302a00dcbb900fa01e410b800f07e628bc092852f062e4e9c5e7400f80fa003c03a85370a66007c4708c3f06a5003e043807d07e6003c86888150ef2006c19193e1042e01e200dc087001e434440a877900ea01f41f980530142028c2e982312526085c112831105ea027c00d8e3480a7147403a400f80fa021c1f9824b184e085c0078052808341440a48ba300820122029cac5156621bc828814917460124a2a8491056a06cc029400f80ea01f4125800f01472dec00dc8e10071003e043807500fa0fcc1258c27042e1a5429b851d0cb218949ff85d3046207ec299879d105a007c4708cf31896006c00780ff25662e8c020d455056a0102050c0a50071021e03e80750a66007c4708cb080eb342c03e80a118aa005403c821700b6174c34a83f300ea1e0440f86b7010e03b45c8408780fa1a541f9805b0142315400a8079042e01d43c0881f0d6e235441185d30dc202fc043823503da119c4c540a180fa0284051801f017f01f405ac8e11721028e03e85d304624a4c29f85271772028c10b87512b861fbc05a809f19cd02d603e824b07e6175c137903d1815028e0fe88150ef201f42e9823125260fcc866831105ea339c051899481430fcc34a81fb0f1a20b49d8865b119a09bc7ea8c0a80f3029403c407d80fa0fe204cc571013901f64428533003e026403e807700261ad40b9800902e901f6299801f0a3a02640098cbb003a2f4403b801300fa347204cc5370451022614f808880fb050c004816c80eb4f8486680d280c3004c6a940458026309201bd697021a236a016d5db008500a600986b5152e068c30c8c72802f52540194013824e016c0fe88150ef2004c2f1807d02f5004e00980450456049c1f58029003e092c0fe881507e6085c27483b7076a1de48668c0b115a0dba009c07507e600dc0938045005207f440a824b0d6a005c267815307d615cc27383230bc643dc04c8c59005a211400980ff0276018405083b50c8a13a44ba8fa31dfe087410c935b1e76066402c84531d1e202c74f872508da0d841d28fa8813315cc98e92890d063c6203fc099263a20f4341807e813343dc01688db108a04ec030807f014205dc082969111e901fe87b85732bf23c6494480a1005a04ec0308177031647240e0826f29ea01fa00bc075024e011401b800d0052092c2f186b5002e02d405f80c1018645c441e896d03e24b14322803302b603444ca4017806e049c04c8017008a0fac30d40d1806e049c0fe88150ef20fcc81190cd008a003440980d10bd2038453f40d1823617a407089d6813300dc87b8127008a0fac016808387b63a3201bc07507e6049c0fe88150ef2020c62a803705f6100a01bc045024e092c0fe881510263f6c1f98083013200a4140803681331e2c0198c0b1a160be434a94e1207a392c0b7854b069100de00f824b0786149ca738ceb101a236401b4083805200e203ac04524f2036c09385e3010601d40884083808a0d5417682a304f24e0409390a90d6a49e41be80290496178ca9f80d108fa11140c886451ea23ea47c1812704961ad401485e30c8a114c02282810be23e6c2a38fad1f46039c1d282e70eda10fa014c113024e011408b80830132))) (q (q (ReplayFast.packedGroup 6 0x2044158177101203b42e480d312ce194203cc08d00c5014e191808d007215c40498079005a013651b80508017016c0d18045010e00440058013009a15c4029809900c200b402880a309da00ca026c03900860114043800b0026016c0d1804d05da00b41b5801100a2028c5d48a0700d6015406f81cb03a2038405a85c525310136030805101464fea005c045009a003c043802d01b6010c02d81a300a2545c3bf8741013602d4005818300d6015403e409b80a200b4007949b0cd6072c035805501be03840bb8986809b016c0308045001e00240d1805113061e6c0558383039601fc25985bf005a03440be80dc808b0a4c0228051001e0134016817d014a0372026c0a9009a0044022806b23aa00b4019c05500a2003c05286e301ba0344019404d815200b42e9808b00990116028800f0152016c0d180a3020e011401685d305f20134265817d061e1cec3bb809b0339041e06d936d0091030e0d180a30bf902ae052802c8153003c03188e105c9023628c8042802f15dc2be8016809b015408f4049808603fc0074005a98618e4a618253009201340c694c30bee094c024808d009a016c355883f000a0a849168fdd17d5023698e94c304a60124355822116822c64993924f063a11da03ec17701be0382036d04d0d921b3c01d803880a73c34055400da5de00340f98088801b00348e592ed045a01f2006d1f7001a17dc902400d801a4bb40f98052801b02a4036800d03e6041c976885f011a4e04022408d811a0422054c1f300a1003690286cf0d8e4bb400683df2cda46ec82d9077073101b60f981070d9e02a442f92ed013e12ec036920507be014406191a9256259b40b6813d0471030e09981f310be041c976809f097601b40618e9b1dbe065c79b81b726b656240399246826707cc42f810725da027c25d8e9b1e3e065476f406d83ea01b479b4113870e0172083c1072bb601f60f9805c801b01f455d800d25da01f2006c00d00b901f68fb86c724fe47dc2b9800d00f9042604f84bb1d35029e016885f00c6014401c80a51e3228dc020408b80a2029c00740678b82144407e40298182024a00ec05b007e068c0898015007e04e405a806702821ddc0098029003a018a014c0670ae21b8401491d3029100a606f808a803b1e0c014851f0d4a0074aed8108822704cc055c0ab007e0142055c015007e016c0d1806701561ddc0a040ab807e044c02d81a300ce1b840a0814f018202aa0a7d0bf06aa1dfc3a0802d14124d44836413b80ce01440168a5700c504e6089803f0dc204e42b8813b238e0e4c0e581ef0b6a15ec14980df00ce0526028950f005905060148312827704e406d81c9007e00541bd82d5059a23340434139807e017437092290b6202aa089c03f05da017437085710272079cace803f02260bb4043898f0c6a282c4d64139807e01d40898191146504ce01f805c822704cc089862505da0bac9ff94d5148d044e099803f01420bac0338015148e316c77180010c82098471e8edb0226183476f81dd1dc904ce01f82ed010d019e01f806700b6028a045c05501f5019e03395fd026600fc05a885f00b6022a033c13300b600fc42f8067016a022e084808a80cf217c6448f1900ce0602099d5db007e480c044412b9d363dfc1458f4c8107189404190010245020e04183d90246573c02e4083801204ac09185ed0106021c23385d90ca2036c1378039005a0a4ca518060825704ac25d857323ee04ac098c043054a018a095c12f0251049606180fa82470494091812f025232b2092c03f0246049425d8573111e04bc09583230c4a04e4098954f29ba594c2c181328273048c0978125027204ac1b393bc827331e414a8c728267348c14a8d1c8263521476784c2824b048c097812b0646189421495db172e345401f83790266553c098814f28920492099c03f0c4a0c8c5cb8d1506f2553c09894dd029e5124099813918da317429289a282730d9c53b41338b064d7c4eb412b82465074097812b17a104c601f954f271207dc4c2412f87a646d2095d41d02560a54aed90e0825750745ea41278082030c279412382460f4c0938129abb60222091c123024f1894361412593de354c6398bd106ce4d7a091ccad07be248431293ff18b1047e06f806b2506038407d80272ae100ce0bb8032803f0fb400f411b87de007a08bc405003d044e205801e8223103c00f410d8802007a085c421003d0426294801e820b0fc400f40ff8a5a007a07ec5490b4100ce2b1803281db159401940e18ace00ca06fc4490065034e2c6803281a3162401940c38ad600ca060c5690065015626e803280931aac618402f80aa0eea00ec02f00920dac00e40bf803e0aa428d8c1480530be417b8028801300246a8408b8012022a05ac00913f10296004811e80db002403640a380120e3a050c0091aad027e004886080bb002402e408980122e3a043c00924a5020e00491ea80ff00249b1407d8012153a03cc00917b901d6004893480cb00242a14063801234a2030c00918f9014e0048cd880a3002454e404980122eea022c00915e1010e0048d48807300246ae402f80123432016c009185900a60048b8a803b0024606401380122f62007c0091a11002e004897b13f100260058009001e010c0168acf1109003e004801322da003c0fe800b00b60184014897c8027) (ReplayFast.packedGroup 6 0xb405f40ed805a2662071cabb001102c6058800881c300b484c404f809e002206fc02d20350376090800881b75a1c00440d3a3c20022068c02d06b10336aa780088197248c00440c7805a2442062c02d0551030e01689d4818300b45a640b7805a222a05ad665001102beb2a8008815700b45a340a9805a25fa053c02d18290296a618008814700b473f40a1aac2002204fd48700110276016914e81374f240044099a682002204bd2310011025693f800881271b0c0044091805a4032047cff90011023636e800881171ae400440898d560022043c6a900110206353800880ff00b462e407d805a315203dc02d06e501e6016837880eb00b40f84071805a31e2036c6c1001101ae821800880cf00b46364063805a31fa02fd5e51a55005e00b8a7480bb005c5144055805a07d2029c0530011014601682a518d9011e0048047151a00b402a805112fe1dc202cca8d00110156004804700a7190c82540478012504c00480531f3e044409f810d1cae3eb47cb82611efe015431f825904be599c0008f4d1f4e017c023894300ba3e3416a82cd1f5e3dcc3068be8808f00247cf81111cae014c09f8fad0c7e096412f8f4d021a3e5cb338fa700be032c1d2800103fe00841308f7f008e016c19180591e6e018c0a8800d0d52025495b83e680c7038c0008efb0d5a069416a83af1f5d016600081ff00b205a477d86ad1dbe040416a803d06c23ebc3aa915a80bf00b40888e5700a6017c191806302d248f43564063805a017c1918487027e3eb40888e5704c23dfc00082b100a23cdc07180631df61ab42838e3306f2070478f4063805a121c02c932500f63e3202fc02d027e3eb40888e5704c23dfc00082b100a6250c3ac90c5202e01747c6805f1e6e038c4a981a106ed0186093809480bf01440b48efb1dbe141c09a405d874a0ac402e80e31e6e05a477d83a31dbd017684090c5090e254c1d481a71df605a479b4055827e044472b8fad04c229e474d8f7f00b2014c12f8f4d0256096400082b103fe448c75f931922b6046c7d78055059e0b547b98f8d04060d9487c4055805a0c8c00082b10cce486c7678fab1f1a1ab40da81691cde0dfc79b40538012504c7cf802d00a63cdc02a811900a2044409f81051cae3eb430290d704c2097c0958a4103ad0156004805300a2016c9a095610ade3e7c0578ede80a73e7c088810d1cae02447cb405180a2395c0b28ede80a3014479b81631dbd0146004802d00a2054c02992cf03f206ec19e82592985014e00480510646054c8c68a9f1be6435c12c82611e9a3a6c000814d1efd0146004815300a64d045a780511df5014e016815303e901460ac8ede8017033405e80cf092a002a026d5230011012e8c68008802f005c025804d1a1600b462a8cf92cbe2ee2026cd0b00962ee4004801700964634a0984fb193600b462a83671595012e0049487001233e400b8a8d0549011602d8028802f005c0048cff154a339a00bc009002e33e49a08ce6802f342c02d8ce716922c3400b80450d3a3414024d413001101160168c5518160d8c4b1961e805300b43e78028808725cc73b81171c5d00fe3218008807318fc004403792ee02da019c6571a81002e58d800a805b00fc004402983ea09dc7604015802a04340ab8e60802b397c0888fb6802700243638ff90012190c00480150c7e004a00ac00900521b1c821867f002a48c42b9800d0d9e18fcab48a0323520452014c0090ae6083200ec6390011004e02f801300121b1c9518014802715bc2b9801304be0072009c57309de004c2b786cf0096007625d83ac802b488c27b9107002a00243638ff901ae46a412f82611995005600486c71ff2190c25d4013acb213d4279856f22ae12ec02383ac8023056c4bf808e801f002436e95612606019a004c011001e0024006803900ea018a008c00f014e0022007c0090022003c00e800d2bfa034c6344011852600440078009001a00e42c0813a802300240068062801f002400895db001e505c044401180120034098400f8012003c5678128801f0044004800d014245b46568645001e3e8a008c009001a004400980150629004e25d809f002601c406340138026044c65640138026044c3224013813e12ec0508009001a003c7e840118012003400e80c4801f0414031400b80820492004c00900ba016c00580090052018401680890072003c009818f00fe03040d180110146018c0368032801f003c031805b0023002401c869f005200b403083630112174c0d180a30bfa408c1378777288a1932007c009005200b404485d3001e002c00880551a4e068c01b80c1006700cc04e4037805a018401c8043116e0142014c00b0052010c00780ff001223bc044400b85260024016808b011100260058045010e002406d80488013016c0228051005a02940058009001e00d40d180a301ba2e9c0bb82e5009201ac06f80ed01a2018a005c00b008a00240078063010e00e40298013005a266c2b88093006e02940264075805a010c030807f125d00de022800901be01ac00580630d3e021c0078075012612cc01b900900c200b41b1805100f2196c36b882b13064cc40d140798c9e09bc14d82990636030a029c06300721a7c264805300d6037c03c809309664024030802d012e0bfc03e91ad0c9e028413783070d4501f617f865b2762)) (q (ReplayFast.packedGroup 6 0x26400a801d0012005c695836700f63e2a00bc2e5002d00760128bbe802b004c046806b0cfe13ca004c009011a0264035807f0cfe0b9403e800f802613ca004c063009201c40038047111e019c004800d00fe537408291d88013007403340078012001c04c800f018e001c065800d002a007e07f8d0a802b001c065800d002a007607f807c802b00241f4800f800e032c00e800900f5001e003804b001e019c0048007093e014c025800f1a962f2c02d8b6513d25024547400f8012127c0078015002201ec79e40158012127c00380532ade012c8cd800f00223ccc62f8ef502ba27a2007c007007e023c004849f00a6037405185250151001e004849f0022000c02480070162051c20f8031021616ac7d18e5504c209647be800100ae003c10f919b1f4206a400a90bd22723e9200ac0330709003e028807e801301640078007800e0022007c0a500b2005400782590002007c037825f04c2000c00881470062039402b809f01120c8c7be8f4b0562250c8628ebf1d32599c7ce847f069e069c0d481a51f163e8477c8333021e018200fc015013e016402d804f12da003a00ac011134a003404f80448023004400f80110186004406080150042009c01f810d000e00ac0234015804e00fc00180148043054c00890bd0042009c01f817104be096400080231dee3d247c4832503fe04dc012c2e500b9008e04c8011217a0084013803f00060f842578047017e0072010c011002613cc33f804d0185007e04f80c28023008c013803f0006004407c93990736570400a81710056000c013803f002a013433e867f03ca02647fb81530092097c13082591e32000400f8021068a11c4012831d01f62394ac482ad025a00bc74e8f811f66448c7a7402f8a021234691860d1dca3e147808ea102020364059401f821a3b647a48ef71f3204040ff803d0a0606cc017801f1a4500ae0018027007e0054026867f0b463fdc0a98ef91f42140c0d9817104be01bc12c8f4b1e323b6c00081ff007a0404a15802f0e5a0e7c3ec83e700ca13ac7ca401583ca026404880af0042005472a81571f29005608681111ca50046013803f008e003c12c800100ae097c011816900de00dc001800700620044046809903ca013433f8f951df23b6c7a58f190042040401e81ff002a0cac1f08929073e114c2b88f9d068e16f423f87bd01fa10f2008c027007e00c4024800f04b20004011816902a6004489c8ad7003a3dc477c91971db50046013803f0062003c12c800104c2008c0b480f102a6004400e82bd003a3be47d28edb1efa0c940d88485005500de013803f0092027c9cc8047001e03c47fe8259067a0d0c465841c8047008c04c8054804701540218037004e00fc001809f00e602340dd8a150ae20f8401140738092009c01f8043006e027c00a80ab049a000c03a88a901ee03c413180d501ad010e01b801300aa023405a8a1501fa049a01bc027007e016c9cc839b006e0344069403991a2000201bc027007e4e6407c809f0736034c070811d007e02fc02d87cf1dad009e049805500da19fc04786c7019a024c013803700a603e4021803900e612b4a5380fb08ce10d2039cd15172e49bc58d80fa8087576c06191948073033404980a50006009c01b8435007244bc50140398126009c01b8053086a12a4256804900da19f4643403781be0a5a013c06d0126023c33f86c700ee13cc00c8026805b223ca6e84c3092603ea013c0cd014a0314049807b004e037c023402b81ce0eca013c41f00623f02001c0e300f600e4047806d0cfa02b42fc93ff0126000c5678bf5025e011c00e80dd094247a2001c0e300f600e4047806d0cfa17e406d85fb27fe012400188230b160eac25480cf160a011c4708037003b00c47c54015802a01ec00e80bf006e0252004c0311f2900160048089000a01aa00cc2e50581002605c80bb00f2006400480f500560014016832b012a008e05f801d803a3ef40868fb8803b001c0188fb6800b002407a8047011a00640748005017200ac013802d065657d40c3801d00450066093801900724ffa011ca8f0942299a00ece7700622a4a00cc0190046009c05e802b001203d40098043229a03a423b80c9000a028405c800d1f9e02ec44f8073003a48fa039c09d0172021400480e9000a009c107864901362fac0a880ed00e6160cb428eb5128d010e00480f5002603a407984f70cfe01ac36495f5028a221200ac02d2b55003e08580311ca900260078015000a02e400480a52711002600e800f002a0a5c077805b053a027400280b9004e008c0a593ff2b5645341a28123096e013c0044015801e0a740068977044a56aa007c00f003200ac01188db0112090404e833e801f00ac002801900720054006801300860f9409380d7001e12ea021c0b9000a00e400a800d2712009c0a88013017601e405e8043024e39347e780a90b06275a021c4b701410056ad580d701de02e405d8079002a00140138187008602da01bc0dd01fe029a002c0f901e200ac01b800d01ae006400e829700720f9407b80eb17ca041c045808104820f340028262810303c407b8081004e00649164107803a025c08380bb1d5601aa083c01d01e203dc040cc5b02f100de07c80f1005a56ac06b402d8072089401b401d810200741214011805a288a004c02d002100160028008817f) (q (ReplayFast.packedGroup 4 0x16402580cb0006016c0028cf9000e00247d8919b014e3e42004c07d1a162ee45a4950d19fd001e2bf8d0a800b000401f806d0cfe023c363804b0196001c02395db09ee49bc04180688003001c0238009012e027c363888f09764a2400694dd001e00040828019054a3e845a28d4b0b020014020802c8003004c0078009013e025c3638007008e12ec944800d111e53746738b45000a09042618001092e002c02f8fb28027139c07f800d0012027ca5c400f8012027c006804904250036004809f001a001c023805b001e050c014400f810e24fc7fa85148013012400780130012351c07f8d048013001c023800f20ea004400480150026005c1b38f33003212ec001805b003a33e45a48cff19ce169c00d8657012a3e3c10b8add0d9242a47fa401d801200540078013000e011c83a801706ce006425d8003009203fc6a089151a2e00d404a83051f121b241c695ab020609340ee8038802f007c6a54015801e004c5e580ff1771004e0038047001e223c83a8009001a004cb298015177e0a945e54015800e011c44794dd002a0d9c6a582a51a5500560088f330b063e3c2d38d16801f0234035867f001e012400a80991a460b946824015811a012404c80090006016c00a801d002e041464d8d1d16a634ac32a8cc90ae200ec2788a7e802f) (ReplayFast.packedGroup 1 0x402580050006139c0224005800200448fe4003800200fc036867f011e1b1c065800309e6339a001c001007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31873 : (runProg 6 (evenMask 217) (s31873,get4 s31873 0) p31873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h74 h78 h84 h92 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31873 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4924 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u44 Z1820 44),(R Z5535 u93 93),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2612 u118 118),(R (R Z6550 u28 28) u92 92),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4278,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5027 u78 78),Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z5652 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),Z6923,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4618 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),(R (R Z5324 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 Z2194 44),Z5777,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3359,(R (R Z7256 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z620,Z4800,Z620,Z620⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5422 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2413,(R Z6074 u99 99),Z2413,Z2413⟩,⟨Z3570,(R (R Z7694 u28 28) u92 92),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z891 84),(R Z4950 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u44 Z1836 44),(R Z5570 u93 93),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2664 u99 99),Z6654,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4379 u93 93),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1119,(R (R Z5056 u78 78) u127 127),Z1119,Z1119⟩,⟨Z2041,Z5681,Z2041,Z2041⟩,⟨(R u57 Z3031 57),(R (R Z7000 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z457,(R (R Z4684 u56 56) u120 120),Z457,Z457⟩,⟨(R (R Z1340 u74 74) u92 92),Z5344,(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,⟨(R u44 Z2247 44),(R Z5806 u127 127),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3420,(R (R Z7359 u28 28) u92 92),Z3420,Z3420⟩⟩,⟨⟨Z705,Z4833,Z705,Z705⟩,⟨(R u1 Z1663 1),Z5444,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2453 u127 127),Z6286,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3619,(R (R (R Z7751 u28 28) u92 92) u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4010,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z945 84),(R (R Z4977 u78 78) u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1897 u53 53),Z5598,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u84 Z2708 84),(R (R Z6741 u74 74) u99 99),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4459 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),Z5236,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2080 u120 120),(R (R Z5714 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R (R Z7072 u28 28) u74 74) u92 92),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨Z526,(R Z4738 u78 78),Z526,Z526⟩,⟨(R Z1390 u92 92),Z5374,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u44 Z2264 44),(R (R Z5840 u56 56) u120 120),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3456,Z7459,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),Z4860,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1739,(R Z5480 u127 127),Z1739,Z1739⟩,⟨(R Z2503 u108 108),(R Z6374 u99 99),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3689,(R Z7780 u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,(R Z4086 u78 78),Z141,Z141⟩,⟨(R u84 Z1015 84),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1937,(R Z5624 u127 127),Z1937,Z1937⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6849 u99 99),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4566,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5278,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2125 121),Z5754,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3306 126),(R (R (R Z7134 u28 28) u74 74) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z557,Z4777,Z557,Z557⟩,⟨Z1556,Z5395,Z1556,Z1556⟩,⟨(R Z2342 u125 125),(R Z5958 u74 74),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3519,(R (R Z7591 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨Z784,Z4881,Z784,Z784⟩,⟨Z1759,(R Z5510 u93 93),Z1759,Z1759⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6466 u99 99),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1824,(R Z5545 u93 93),Z1824,Z1824⟩,⟨Z2620,Z6570,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4303 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u54 Z1083 54),(R Z5034 u78 78),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1992 7),Z5664,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6927,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4640 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),(R Z5328 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,(R (R Z5786 u56 56) u120 120),Z2207,Z2207⟩,⟨Z3376,(R Z7265 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R Z647 u78 78),(R Z4814 u93 93),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1634,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1634,Z1634⟩,⟨Z2428,(R (R (R Z6130 u28 28) u74 74) u92 92),Z2428,Z2428⟩,⟨Z3589,(R (R Z7733 u28 28) u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),(R Z4956 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1857,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1857,Z1857⟩,⟨Z2669,Z6678,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4410 u56 56) u93 93) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1127 u118 118),Z5206,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2055 u56 56),Z5691,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3047 121),(R Z7038 u74 74),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z462,(R (R Z4698 u56 56) u120 120),Z462,Z462⟩,⟨(R Z1363 u28 28),(R Z5351 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2251 44),(R (R Z5814 u56 56) u120 120),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3427,(R Z7370 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),Z4838,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1678 1),(R Z5453 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2463,Z6318,Z2463,Z2463⟩,⟨Z3635,(R (R Z7757 u28 28) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4030,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z952 84),(R Z4981 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u117 Z1905 117),Z5602,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2761 117),(R (R Z6754 u28 28) u92 92),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4504 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),Z5248,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),(R (R Z5722 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3203 126),(R Z7077 u74 74),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z540,(R Z4743 u78 78),Z540,Z540⟩,⟨Z1464,(R (R Z5379 u56 56) u120 120),Z1464,Z1464⟩,⟨Z2295,(R (R Z5850 u56 56) u120 120),Z2295,Z2295⟩,⟨Z3471,(R (R Z7523 u28 28) u92 92),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4865 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,Z5488,Z1744,Z1744⟩,⟨Z2507,Z6398,Z2507,Z2507⟩,⟨Z3694,Z7794,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4119 u78 78) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5010 u78 78),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1954,(R Z5631 u127 127),Z1954,Z1954⟩,⟨(R u57 Z2939 57),(R Z6856 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4582,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),Z5296,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u44 Z2140 44),Z5759,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3319,(R Z7140 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z577,Z4786,Z577,Z577⟩,⟨Z1563,(R Z5402 u127 127),Z1563,Z1563⟩,⟨(R u126 Z2377 126),Z5986,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3525,(R (R Z7596 u28 28) u92 92),Z3525,Z3525⟩⟩,⟨⟨Z801,(R (R Z4886 u56 56) u120 120),Z801,Z801⟩,⟨Z1763,(R Z5515 u93 93),Z1763,Z1763⟩,⟨(R u54 Z2567 54),Z6490,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z4940 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,(R Z5552 u93 93),Z1828,Z1828⟩,⟨Z2637,Z6594,Z2637,Z2637⟩⟩,⟨⟨Z269,(R Z4311 u127 127),Z269,Z269⟩,⟨Z1103,(R Z5040 u78 78),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z5670,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6941,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4662 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5333 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2238 u108 108),(R (R Z5793 u56 56) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3384,(R Z7300 u99 99),Z3384,Z3384⟩⟩,⟨⟨Z653,(R Z4818 u93 93),Z653,Z653⟩,⟨Z1652,Z5434,Z1652,Z1652⟩,⟨Z2434,(R (R Z6194 u28 28) u92 92),Z2434,Z2434⟩,⟨Z3596,(R (R Z7739 u28 28) u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z905 84),(R Z4964 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5586 u93 93) u127 127),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6715,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4419 u93 93) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),Z5215,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2061,Z5696,Z2061,Z2061⟩,⟨(R u121 Z3060 121),(R Z7055 u74 74),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z514,(R (R Z4722 u56 56) u120 120),Z514,Z514⟩,⟨Z1378,Z5356,Z1378,Z1378⟩,⟨(R u44 Z2255 44),(R (R Z5820 u56 56) u120 120),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3443,(R (R Z7434 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4846 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R (R Z5461 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2484,Z6338,Z2484,Z2484⟩,⟨Z3645,(R (R Z7766 u28 28) u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,(R Z4058 u78 78),Z88,Z88⟩,⟨(R u84 Z999 84),(R Z4986 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1919,Z5609,Z1919,Z1919⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z6839 u28 28) u92 92),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4518,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),(R (R Z5265 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2100 57),Z5736,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R (R Z7108 u28 28) u74 74) u92 92),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z545,(R (R (R Z4748 u56 56) u78 78) u120 120),Z545,Z545⟩,⟨(R (R Z1472 u30 30) u61 61),Z5383,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5860 u56 56) u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3495,(R (R Z7529 u28 28) u92 92),Z3495,Z3495⟩⟩,⟨⟨Z771,Z4869,Z771,Z771⟩,⟨Z1751,(R (R Z5496 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u121 Z2535 121),Z6418,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3713,(R Z7825 u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4242 u56 56) u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1044,(R Z5015 u78 78),Z1044,Z1044⟩,⟨Z1963,(R Z5637 u127 127),Z1963,Z1963⟩,⟨(R u57 Z2947 57),(R Z6867 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4591,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1225 84),(R (R Z5310 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2183 u108 108),(R (R Z5765 u56 56) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3326,(R (R Z7192 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z596 u74 74) u92 92) u108 108),Z4791,(R (R (R Z596 u74 74) u92 92) u108 108),(R (R (R Z596 u74 74) u92 92) u108 108)⟩,⟨Z1585,(R (R Z5409 u56 56) u120 120),Z1585,Z1585⟩,⟨(R u126 Z2388 126),(R Z6002 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3548,(R (R (R Z7645 u28 28) u92 92) u99 99),Z3548,Z3548⟩⟩,⟨⟨(R Z805 u78 78),Z4892,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1773,(R (R Z5520 u93 93) u127 127),Z1773,Z1773⟩,⟨(R u54 Z2579 54),(R Z6506 u99 99),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,(R Z4945 u78 78),Z873,Z873⟩,⟨(R u44 Z1832 44),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2660 u99 99),(R Z6634 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z292,(R (R Z4359 u56 56) u120 120),Z292,Z292⟩,⟨Z1108,(R Z5045 u78 78),Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R (R Z5677 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),(R (R (R Z6994 u28 28) u92 92) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z450,(R Z4671 u127 127),Z450,Z450⟩,⟨Z1319,(R (R Z5339 u93 93) u127 127),Z1319,Z1319⟩,⟨(R u44 Z2243 44),Z5800,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3390,(R Z7325 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4825 u93 93) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1656,Z5438,Z1656,Z1656⟩,⟨Z2449,(R Z6266 u99 99),Z2449,Z2449⟩,⟨Z3614,(R (R Z7745 u28 28) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3982,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z915,(R (R Z4968 u78 78) u93 93),Z915,Z915⟩,⟨(R Z1870 u108 108),Z5591,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u84 Z2701 84),(R Z6732 u74 74),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z320 71),Z4435,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R Z5224 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2074,(R (R (R Z5706 u56 56) u120 120) u127 127),Z2074,Z2074⟩,⟨Z3102,(R (R Z7061 u74 74) u99 99),Z3102,Z3102⟩⟩,⟨⟨Z520,(R Z4730 u127 127),Z520,Z520⟩,⟨Z1385,Z5366,Z1385,Z1385⟩,⟨(R u44 Z2259 44),(R (R Z5829 u56 56) u120 120),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3449,(R (R Z7450 u28 28) u92 92),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z736 71),Z4852,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1729,(R (R Z5470 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2495,Z6358,Z2495,Z2495⟩,⟨Z3661,Z7771,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4071 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1006 84),(R Z4991 u78 78),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1928,(R Z5616 u127 127),Z1928,Z1928⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z6845 u28 28) u92 92),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4553,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1184,Z5269,Z1184,Z1184⟩,⟨(R u121 Z2117 121),(R (R Z5750 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7129 u28 28) u74 74) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u44 Z550 44),Z4771,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R (R Z1547 u78 78) u93 93),Z5390,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2330,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2330,Z2330⟩,⟨Z3503,Z7587,Z3503,Z3503⟩⟩,⟨⟨Z779,Z4874,Z779,Z779⟩,⟨Z1755,(R (R Z5506 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6442,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3732⟩⟩,⟨⟨⟨Z189,Z4248,Z189,Z189⟩,⟨(R u117 Z1053 117),(R (R Z5020 u78 78) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1975 u118 118),(R (R Z5644 u56 56) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2952 121),(R (R (R Z6891 u28 28) u74 74) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4600,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),Z5314,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z5771 u56 56) u120 120),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3352,(R (R (R Z7250 u28 28) u92 92) u99 99),Z3352,Z3352⟩⟩,⟨⟨Z602,(R (R Z4796 u56 56) u120 120),Z602,Z602⟩,⟨(R Z1604 u127 127),(R Z5417 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2402,Z6022,Z2402,Z2402⟩,⟨Z3564,Z7652,Z3564,Z3564⟩⟩,⟨⟨Z809,(R (R Z4901 u56 56) u120 120),Z809,Z809⟩,⟨Z1790,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1790,Z1790⟩,⟨(R Z2607 u118 118),(R (R Z6534 u28 28) u92 92),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R Z4925 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1821,Z1821⟩,⟨Z2613,(R (R Z6558 u28 28) u92 92),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4283,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R Z5029 u78 78),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z5654,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z6924,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4619 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z5325,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 Z2196 44),(R Z5778 u127 127),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3372,(R Z7258 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z621,(R (R Z4810 u56 56) u120 120),Z621,Z621⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5424 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2415,Z6082,Z2415,Z2415⟩,⟨Z3572,(R (R Z7695 u28 28) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z892 84),(R (R Z4951 u78 78) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1837,(R (R Z5571 u93 93) u127 127),Z1837,Z1837⟩,⟨(R Z2665 u99 99),Z6662,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4387 u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1124 u118 118),Z5197,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2052,(R (R Z5684 u56 56) u120 120),Z2052,Z2052⟩,⟨(R u57 Z3032 57),Z7001,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z458,Z4686,Z458,Z458⟩,⟨Z1341,Z5345,Z1341,Z1341⟩,⟨(R u44 Z2248 44),(R (R Z5808 u56 56) u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3422,(R (R Z7360 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4835 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z5447,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,Z6294,Z2454,Z2454⟩,⟨Z3620,(R (R (R Z7752 u28 28) u92 92) u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4012,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z947 84),(R (R (R Z4978 u78 78) u93 93) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1899,Z5599,Z1899,Z1899⟩,⟨(R u84 Z2712 84),(R Z6742 u74 74),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4467 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),Z5240,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2081 u120 120),Z5715,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z7073 u74 74),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨Z529,(R Z4739 u78 78),Z529,Z529⟩,⟨(R Z1391 u92 92),Z5375,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u44 Z2265 44),Z5841,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3458,Z7481,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z746 71),Z4861,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1740,(R (R Z5485 u56 56) u120 120),Z1740,Z1740⟩,⟨Z2504,Z6378,Z2504,Z2504⟩,⟨Z3690,Z7785,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4111 u56 56) u78 78) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5000 u78 78),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u54 Z1940 54),Z5626,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u117 Z2863 117),Z6851,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z342 7),Z4567,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1206 u56 56),(R (R Z5282 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2126 121),Z5755,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R (R Z7135 u28 28) u74 74) u92 92),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u44 Z559 44),(R (R Z4781 u56 56) u120 120),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1557,(R Z5396 u127 127),Z1557,Z1557⟩,⟨(R Z2344 u125 125),Z5970,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3521,(R (R Z7592 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨Z790,(R Z4882 u127 127),Z790,Z790⟩,⟨Z1760,(R Z5511 u93 93),Z1760,Z1760⟩,⟨Z2560,Z6470,Z2560,Z2560⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z4937 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1825,Z1825⟩,⟨Z2623,(R Z6574 u99 99),Z2623,Z2623⟩⟩,⟨⟨Z247,Z4305,Z247,Z247⟩,⟨Z1088,(R Z5036 u78 78),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z5665,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6936 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4646 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u93 93),(R Z5329 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2234,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2234,Z2234⟩,⟨Z3378,(R (R Z7297 u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4815 u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1640,(R Z5429 u93 93),Z1640,Z1640⟩,⟨Z2429,(R Z6150 u74 74),Z2429,Z2429⟩,⟨Z3591,(R (R (R Z7734 u28 28) u92 92) u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),(R Z4958 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1860,(R (R Z5580 u93 93) u127 127),Z1860,Z1860⟩,⟨Z2674,Z6702,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4411 u56 56) u93 93) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1128 u118 118),(R Z5208 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2056 u56 56),(R Z5692 u127 127),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z3048 121),(R (R (R Z7043 u28 28) u74 74) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z464,(R (R Z4699 u56 56) u120 120),Z464,Z464⟩,⟨(R Z1364 u28 28),Z5353,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2252 44),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3428,(R Z7377 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),Z4839,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z5454,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u44 Z2472 44),(R Z6322 u99 99),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3641,(R (R Z7760 u28 28) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4038 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z961,(R Z4982 u78 78),Z961,Z961⟩,⟨(R u117 Z1909 117),(R (R Z5605 u56 56) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6764,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4506,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),Z5251,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z5723,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),(R (R (R Z7085 u28 28) u74 74) u92 92),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z541,(R Z4744 u78 78),Z541,Z541⟩,⟨(R (R Z1469 u30 30) u61 61),Z5380,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2308,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2308,Z2308⟩,⟨Z3472,(R (R (R Z7524 u28 28) u92 92) u99 99),Z3472,Z3472⟩⟩,⟨⟨Z758,Z4866,Z758,Z758⟩,⟨Z1746,(R (R Z5491 u56 56) u120 120),Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z6402,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3696,(R Z7798 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4200 u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5012 u78 78),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1955,Z5633,Z1955,Z1955⟩,⟨(R u57 Z2940 57),Z6858,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4586 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1213 84),(R (R Z5300 u56 56) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u44 Z2151 44),(R Z5760 u127 127),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3321,(R Z7144 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z4787,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨Z1566,Z5403,Z1566,Z1566⟩,⟨(R u126 Z2380 126),(R (R Z5990 u28 28) u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3545,Z7597,Z3545,Z3545⟩⟩,⟨⟨Z802,Z4887,Z802,Z802⟩,⟨Z1764,(R Z5516 u93 93),Z1764,Z1764⟩,⟨(R u54 Z2572 54),(R (R Z6494 u28 28) u92 92),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z4941 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u44 Z1829 44),(R (R (R Z5556 u56 56) u93 93) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2646,(R Z6602 u99 99),Z2646,Z2646⟩⟩,⟨⟨Z270,(R Z4315 u93 93),Z270,Z270⟩,⟨Z1104,(R (R Z5041 u78 78) u127 127),Z1104,Z1104⟩,⟨(R u71 Z2007 71),(R Z5671 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,(R (R Z6961 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4663 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5334 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5794,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3385,Z7302,Z3385,Z3385⟩⟩,⟨⟨Z654,(R Z4820 u93 93),Z654,Z654⟩,⟨(R Z1653 u92 92),Z5435,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2438,Z6222,Z2438,Z2438⟩,⟨Z3609,(R (R Z7740 u28 28) u92 92),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3898 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z906 84),(R (R Z4965 u78 78) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1867 u99 99),Z5588,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2695,Z6716,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z317 7),Z4427,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R (R Z5219 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2067,(R Z5697 u127 127),Z2067,Z2067⟩,⟨(R Z3069 u127 127),(R (R (R Z7058 u28 28) u74 74) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z515,(R (R Z4723 u56 56) u120 120),Z515,Z515⟩,⟨Z1379,Z5357,Z1379,Z1379⟩,⟨(R u44 Z2256 44),Z5821,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3445,(R (R Z7444 u28 28) u92 92),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),Z4847,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z5465,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2488,Z6342,Z2488,Z2488⟩,⟨Z3647,(R (R Z7767 u28 28) u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4060 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1000 84),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1924,Z5610,Z1924,Z1924⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6840 u28 28) u92 92),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z334,Z4523,Z334,Z334⟩,⟨(R u71 Z1174 71),Z5266,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2102 57),(R (R Z5740 u56 56) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3231,(R (R (R Z7118 u28 28) u74 74) u92 92),Z3231,Z3231⟩⟩,⟨⟨Z546,(R Z4749 u78 78),Z546,Z546⟩,⟨(R u126 Z1539 126),(R (R Z5387 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R (R Z5861 u56 56) u120 120) u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3498,Z7531,Z3498,Z3498⟩⟩,⟨⟨Z772,Z4870,Z772,Z772⟩,⟨Z1752,(R Z5498 u127 127),Z1752,Z1752⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6422 u99 99),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3715⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4243 u56 56) u120 120),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1046 u53 53),(R Z5016 u78 78),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1968,(R (R Z5640 u56 56) u120 120),Z1968,Z1968⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6876,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4594,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5311 u56 56) u120 120) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2185 u74 74) u108 108),Z5766,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3333,(R (R Z7217 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4792,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5411 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2391 126),Z6006,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3550,(R (R Z7647 u28 28) u92 92),Z3550,Z3550⟩⟩,⟨⟨(R Z806 u78 78),(R Z4893 u127 127),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1787,(R Z5522 u93 93),Z1787,Z1787⟩,⟨(R Z2584 u58 58),Z6514,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,(R Z4946 u78 78),Z882,Z882⟩,⟨(R u44 Z1833 44),(R Z5564 u93 93),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2661,(R Z6642 u99 99),Z2661,Z2661⟩⟩,⟨⟨(R Z294 u78 78),Z4362,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1110,(R (R (R Z5048 u56 56) u78 78) u120 120),Z1110,Z1110⟩,⟨(R u71 Z2019 71),Z5678,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),(R (R Z6996 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z452,(R (R Z4681 u56 56) u120 120),Z452,Z452⟩,⟨(R Z1336 u92 92),Z5340,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u44 Z2244 44),(R Z5801 u127 127),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3412,(R Z7336 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4828,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1657 u92 92),(R (R Z5440 u56 56) u120 120),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R Z2450 u127 127),Z6270,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3615,(R (R Z7746 u28 28) u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3986,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,(R (R Z4969 u78 78) u93 93),Z917,Z917⟩,⟨Z1871,(R (R Z5595 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u84 Z2702 84),(R Z6733 u74 74),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u71 Z321 71),Z4439,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R Z5225 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2077 u120 120),(R Z5707 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3118 u108 108),(R Z7063 u74 74),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z522,(R Z4734 u78 78),Z522,Z522⟩,⟨Z1386,(R (R Z5370 u56 56) u120 120),Z1386,Z1386⟩,⟨(R u44 Z2260 44),(R (R Z5835 u56 56) u120 120),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3451,(R (R Z7451 u28 28) u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4856 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1734,Z5471,Z1734,Z1734⟩,⟨Z2500,(R (R Z6362 u28 28) u92 92),Z2500,Z2500⟩,⟨Z3663,Z7774,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4076 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),(R Z4992 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u54 Z1930 54),Z5618,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2825,(R (R Z6846 u28 28) u92 92),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),Z4554,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1196,Z5270,Z1196,Z1196⟩,⟨(R u121 Z2119 121),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R (R Z7130 u28 28) u74 74) u92 92) u99 99),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z551,Z4772,Z551,Z551⟩,⟨Z1553,Z5391,Z1553,Z1553⟩,⟨Z2334,(R Z5868 u127 127),Z2334,Z2334⟩,⟨Z3505,(R (R Z7588 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨Z780,(R Z4875 u127 127),Z780,Z780⟩,⟨Z1756,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1756,Z1756⟩,⟨(R u121 Z2547 121),Z6446,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4263,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1056 117),(R Z5022 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1976 u118 118),(R Z5646 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2953 121),(R (R Z6894 u74 74) u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4602,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1244 57),Z5317,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,Z5772,Z2189,Z2189⟩,⟨Z3353,(R (R Z7252 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z606,Z4797,Z606,Z606⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5418 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2403,Z6042,Z2403,Z2403⟩,⟨Z3566,Z7658,Z3566,Z3566⟩⟩,⟨⟨(R Z810 u78 78),(R (R (R Z4902 u56 56) u120 120) u127 127),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1791,(R (R Z5531 u93 93) u127 127),Z1791,Z1791⟩,⟨(R Z2608 u118 118),(R (R Z6538 u28 28) u92 92),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R Z4927 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1822,(R Z5540 u93 93),Z1822,Z1822⟩,⟨Z2614,(R (R Z6562 u28 28) u92 92),Z2614,Z2614⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4301 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R Z5030 u78 78),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R (R Z5660 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R Z6925 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4627,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1271 121),(R Z5326 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 Z2197 44),(R (R Z5780 u56 56) u120 120),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3373,Z7262,Z3373,Z3373⟩⟩,⟨⟨Z638,(R Z4812 u127 127),Z638,Z638⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5425 u93 93),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2417,Z6094,Z2417,Z2417⟩,⟨Z3574,(R (R Z7696 u28 28) u92 92),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z894 84),(R (R Z4952 u78 78) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u44 Z1838 44),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2666,Z6666,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z302 7),(R Z4391 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1125 u118 118),Z5198,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2053 u56 56),(R Z5686 u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3034 57),Z7007,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z459,Z4688,Z459,Z459⟩,⟨Z1358,(R (R Z5349 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u44 Z2249 44),Z5809,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3424,Z7362,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z710 7),Z4836,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R (R Z5451 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u44 Z2459 44),Z6306,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3632,(R (R (R Z7753 u28 28) u92 92) u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4014,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z948 84),(R Z4979 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u117 Z1900 117),Z5600,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2713 u120 120),(R Z6745 u74 74),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4478,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R (R Z5244 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2082 u120 120),(R Z5716 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3200 126),(R Z7074 u74 74),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z535,(R Z4741 u78 78),Z535,Z535⟩,⟨(R Z1392 u92 92),Z5376,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u44 Z2266 44),(R Z5842 u127 127),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3469,(R (R Z7491 u28 28) u92 92),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z748 71),Z4862,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,Z5486,Z1741,Z1741⟩,⟨(R Z2505 u108 108),Z6390,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3691,Z7788,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4112 u56 56) u78 78) u120 120),Z163,Z163⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5004 u78 78),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u54 Z1943 54),(R (R Z5629 u56 56) u120 120),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u117 Z2864 117),Z6853,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4578 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5289 u56 56) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2128 121),Z5756,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,(R (R (R Z7136 u28 28) u74 74) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u44 Z561 44),Z4782,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1559,(R (R Z5400 u56 56) u120 120),Z1559,Z1559⟩,⟨(R Z2345 u125 125),Z5974,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3522,(R (R Z7594 u28 28) u92 92),Z3522,Z3522⟩⟩,⟨⟨Z791,Z4883,Z791,Z791⟩,⟨Z1761,(R Z5512 u93 93),Z1761,Z1761⟩,⟨(R u54 Z2561 54),Z6482,(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R Z4938 u78 78) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u44 Z1826 44),(R Z5549 u93 93),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2632,Z6578,Z2632,Z2632⟩⟩,⟨⟨Z267,Z4306,Z267,Z267⟩,⟨(R u54 Z1089 54),(R Z5037 u78 78),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1995 7),Z5666,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6938,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4647 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R Z5330 u93 93),Z1288,Z1288⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5788 u127 127),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3380,Z7298,Z3380,Z3380⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4816 u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1641,Z5431,Z1641,Z1641⟩,⟨Z2431,(R Z6162 u74 74),Z2431,Z2431⟩,⟨Z3593,(R (R Z7736 u28 28) u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z903 84),(R Z4959 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1863,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1863,Z1863⟩,⟨Z2680,Z6706,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4412 u56 56) u93 93) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,Z5209,Z1129,Z1129⟩,⟨Z2057,Z5693,Z2057,Z2057⟩,⟨(R u121 Z3058 121),(R Z7050 u74 74),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z493,(R (R Z4700 u56 56) u120 120),Z493,Z493⟩,⟨(R Z1365 u28 28),Z5354,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2253 44),(R Z5816 u127 127),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3430,(R (R Z7413 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),Z4840,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z5457,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6326,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3642,(R (R Z7761 u28 28) u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,(R Z4984 u78 78),Z969,Z969⟩,⟨(R u117 Z1911 117),Z5606,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z6783 u28 28) u92 92),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4510 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R (R Z5255 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R (R Z5729 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3206 126),(R (R (R Z7097 u28 28) u74 74) u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z543,(R Z4745 u78 78),Z543,Z543⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5381 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2310,(R Z5852 u127 127),Z2310,Z2310⟩,⟨Z3489,(R (R Z7526 u28 28) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z761,(R Z4867 u127 127),Z761,Z761⟩,⟨Z1749,Z5492,Z1749,Z1749⟩,⟨(R u57 Z2515 57),Z6406,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3708,(R Z7800 u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4214,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5013 u78 78),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1957,(R (R Z5635 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u57 Z2941 57),Z6861,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4587 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1219 84),Z5301,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5761,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3323,(R (R Z7178 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4789,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1574,(R (R Z5405 u56 56) u120 120),Z1574,Z1574⟩,⟨(R u126 Z2382 126),Z5994,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3546,Z7603,Z3546,Z3546⟩⟩,⟨⟨Z803,(R Z4888 u127 127),Z803,Z803⟩,⟨Z1768,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1768,Z1768⟩,⟨(R u54 Z2573 54),Z6498,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R Z4942 u78 78),Z859,Z859⟩,⟨Z1830,(R (R Z5558 u93 93) u127 127),Z1830,Z1830⟩,⟨Z2652,Z6622,Z2652,Z2652⟩⟩,⟨⟨Z285,Z4319,Z285,Z285⟩,⟨Z1105,(R Z5042 u78 78),Z1105,Z1105⟩,⟨(R u71 Z2012 71),Z5672,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3019 57),(R (R Z6982 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4664 u56 56) u120 120),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5337 u56 56) u93 93) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5796,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3386,(R Z7313 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z657,(R (R (R Z4823 u56 56) u93 93) u120 120),Z657,Z657⟩,⟨(R Z1654 u92 92),Z5436,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2440,Z6226,Z2440,Z2440⟩,⟨Z3611,(R (R (R Z7741 u28 28) u92 92) u99 99),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3974 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z908,(R (R Z4966 u78 78) u93 93),Z908,Z908⟩,⟨(R (R Z1868 u99 99) u108 108),Z5589,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u84 Z2696 84),(R (R Z6721 u28 28) u92 92),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z318 71),Z4431,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z5221 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2069,(R (R Z5699 u56 56) u120 120),Z2069,Z2069⟩,⟨Z3071,(R Z7059 u74 74),Z3071,Z3071⟩⟩,⟨⟨Z517,(R (R Z4724 u56 56) u120 120),Z517,Z517⟩,⟨Z1381,(R (R Z5360 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u44 Z2257 44),(R (R Z5825 u56 56) u120 120),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3446,(R (R (R Z7446 u28 28) u92 92) u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),(R Z4848 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z5466,Z1712,Z1712⟩,⟨Z2489,Z6350,Z2489,Z2489⟩,⟨Z3649,(R (R Z7768 u28 28) u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4061 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1002 84),(R Z4989 u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1925,(R (R Z5614 u56 56) u120 120),Z1925,Z1925⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R (R Z6841 u28 28) u92 92) u99 99),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4542 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R Z5267 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),Z5741,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7119 u74 74),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z547,(R (R Z4750 u78 78) u127 127),Z547,Z547⟩,⟨(R u126 Z1541 126),Z5388,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5862 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3500,(R (R Z7568 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z774,Z4871,Z774,Z774⟩,⟨Z1753,(R (R Z5500 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u121 Z2541 121),Z6426,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3725⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4244 u56 56) u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1047 u53 53),(R (R (R Z5018 u56 56) u78 78) u120 120),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1971 u118 118),Z5641,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2949 121),(R Z6884 u74 74),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4598,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R Z5312 u127 127),Z1235,Z1235⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z5767 u127 127),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3341,(R (R Z7248 u28 28) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z598 u74 74) u92 92) u108 108),Z4793,(R (R (R Z598 u74 74) u92 92) u108 108),(R (R (R Z598 u74 74) u92 92) u108 108)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5415 u56 56) u120 120),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2396 u78 78),Z6010,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3551,(R (R Z7649 u28 28) u92 92),Z3551,Z3551⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z4895 u56 56) u120 120),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1788,(R Z5523 u93 93),Z1788,Z1788⟩,⟨Z2596,Z6522,Z2596,Z2596⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,(R Z4947 u78 78),Z884,Z884⟩,⟨Z1834,(R (R Z5565 u93 93) u127 127),Z1834,Z1834⟩,⟨(R Z2662 u99 99),(R Z6646 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4371 u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1114,(R (R (R Z5054 u56 56) u78 78) u120 120),Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R Z5679 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),(R (R Z6998 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z453,(R (R Z4682 u56 56) u120 120),Z453,Z453⟩,⟨(R (R Z1337 u74 74) u92 92),Z5341,(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨(R u44 Z2245 44),(R (R Z5804 u56 56) u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3413,(R (R Z7353 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4829,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1658 u92 92),Z5441,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R Z2451 u127 127),Z6274,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3616,(R (R (R Z7748 u28 28) u92 92) u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3988,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z938 u20 20),(R (R Z4973 u78 78) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1893,Z5596,Z1893,Z1893⟩,⟨Z2706,(R (R (R Z6738 u28 28) u74 74) u92 92),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z322 71),Z4443,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2078,Z5708,Z2078,Z2078⟩,⟨(R Z3119 u92 92),(R Z7065 u74 74),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z523,(R Z4735 u78 78),Z523,Z523⟩,⟨(R Z1388 u92 92),Z5371,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u44 Z2261 44),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3452,Z7456,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z740 71),Z4857,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1735,(R Z5472 u127 127),Z1735,Z1735⟩,⟨(R Z2501 u108 108),Z6366,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3665,(R Z7777 u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4082 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1009 84),(R Z4995 u78 78),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1931,(R (R Z5622 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2842,(R (R Z6847 u28 28) u92 92),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z339 7),Z4559,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u20 20),(R (R Z5274 u56 56) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2121 121),(R Z5752 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3302 126),(R (R (R Z7131 u28 28) u74 74) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u44 Z553 44),Z4774,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1554,Z5392,Z1554,Z1554⟩,⟨Z2336,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2336,Z2336⟩,⟨Z3506,(R (R Z7589 u28 28) u92 92),Z3506,Z3506⟩⟩,⟨⟨Z782,Z4876,Z782,Z782⟩,⟨Z1757,(R Z5508 u127 127),Z1757,Z1757⟩,⟨(R u121 Z2548 121),(R (R Z6454 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4274,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1062 117),(R Z5023 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,(R (R Z5650 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R (R Z6907 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z386,(R (R Z4611 u56 56) u120 120),Z386,Z386⟩,⟨(R u57 Z1245 57),Z5319,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u44 Z2190 44),(R Z5773 u127 127),(R u44 Z2190 44),(R u44 Z2190 44)⟩,⟨Z3355,(R (R Z7254 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z609,(R Z4798 u127 127),Z609,Z609⟩,⟨Z1606,(R Z5419 u93 93),Z1606,Z1606⟩,⟨Z2404,(R (R Z6062 u28 28) u92 92),Z2404,Z2404⟩,⟨Z3568,(R (R (R Z7690 u28 28) u92 92) u99 99),Z3568,Z3568⟩⟩,⟨⟨Z811,(R Z4921 u78 78),Z811,Z811⟩,⟨Z1818,(R Z5533 u93 93),Z1818,Z1818⟩,⟨Z2610,(R (R (R Z6542 u28 28) u92 92) u99 99),Z2610,Z2610⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R Z4930 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u44 Z1823 44),(R Z5542 u93 93),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2619,(R (R Z6566 u28 28) u92 92),Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4302 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R (R (R Z5033 u56 56) u78 78) u120 120),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z5663,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z6926,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4639 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z5327 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2198 44),Z5781,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3375,Z7263,Z3375,Z3375⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4813 u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5426 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2423,(R Z6126 u74 74),Z2423,Z2423⟩,⟨Z3575,Z7703,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,(R Z4953 u78 78),Z897,Z897⟩,⟨Z1856,(R (R Z5576 u93 93) u127 127),Z1856,Z1856⟩,⟨Z2668,Z6670,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z303 7),(R Z4399 u93 93),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1126 u118 118),(R (R Z5205 u56 56) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2054 u56 56),(R (R Z5690 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3046 121),(R Z7037 u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z460,(R Z4691 u127 127),Z460,Z460⟩,⟨(R Z1362 u28 28),Z5350,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u44 Z2250 44),(R Z5810 u127 127),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3425,Z7364,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),(R Z4837 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1674 1),Z5452,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u44 Z2461 44),(R (R Z6310 u28 28) u92 92),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3633,(R (R Z7754 u28 28) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4019,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z950 84),(R Z4980 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u117 Z1903 117),Z5601,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2757 117),Z6748,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4502 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R Z5246 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,Z5718,Z2083,Z2083⟩,⟨(R u126 Z3202 126),(R (R Z7075 u74 74) u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z538,(R Z4742 u78 78),Z538,Z538⟩,⟨Z1461,Z5377,Z1461,Z1461⟩,⟨(R u44 Z2267 44),(R (R Z5844 u56 56) u120 120),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3470,(R (R Z7522 u28 28) u92 92),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z749 71),Z4863,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,(R Z5487 u127 127),Z1743,Z1743⟩,⟨(R Z2506 u108 108),Z6394,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3692,Z7789,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4114 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1019 84),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1951,Z5630,Z1951,Z1951⟩,⟨(R (R Z2876 u120 120) u127 127),Z6854,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4579 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5295 u56 56) u120 120),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2136,(R (R Z5758 u56 56) u120 120),Z2136,Z2136⟩,⟨Z3318,(R (R Z7138 u74 74) u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u44 Z564 44),(R Z4785 u93 93),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1560,Z5401,Z1560,Z1560⟩,⟨(R Z2346 u125 125),Z5978,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3524,(R (R Z7595 u28 28) u92 92),Z3524,Z3524⟩⟩,⟨⟨Z794,Z4884,Z794,Z794⟩,⟨Z1762,(R Z5514 u93 93),Z1762,Z1762⟩,⟨Z2564,Z6486,Z2564,Z2564⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3841,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z4939 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u44 Z1827 44),(R (R Z5550 u93 93) u127 127),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2635,Z6590,Z2635,Z2635⟩⟩,⟨⟨Z268,Z4308,Z268,Z268⟩,⟨(R u54 Z1095 54),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u7 Z1996 7),(R (R Z5669 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6939 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4652,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1296,(R Z5332 u93 93),Z1296,Z1296⟩,⟨(R (R Z2237 u99 99) u108 108),Z5790,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3382,Z7299,Z3382,Z3382⟩⟩,⟨⟨(R Z651 u93 93),(R Z4817 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1646,Z5433,Z1646,Z1646⟩,⟨Z2432,Z6190,Z2432,Z2432⟩,⟨Z3595,(R (R Z7738 u28 28) u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z904 84),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6713 u74 74),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4414 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),Z5212,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,(R (R Z5695 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u121 Z3059 121),(R Z7051 u74 74),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z503,Z4702,Z503,Z503⟩,⟨(R Z1366 u28 28),Z5355,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u44 Z2254 44),Z5817,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3441,(R (R Z7424 u28 28) u92 92),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),Z4842,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z5458,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2482,Z6330,Z2482,Z2482⟩,⟨Z3644,(R (R Z7762 u28 28) u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4046 u127 127),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u84 Z997 84),(R Z4985 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u117 Z1914 117),Z5608,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z6808 u28 28) u92 92),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4515,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),Z5256,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2097 57),(R (R Z5735 u56 56) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3209 126),(R Z7098 u74 74),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z544,(R Z4746 u78 78),Z544,Z544⟩,⟨(R (R Z1471 u30 30) u61 61),Z5382,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5854 u56 56) u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3491,(R (R Z7528 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨Z770,Z4868,Z770,Z770⟩,⟨Z1750,(R Z5493 u127 127),Z1750,Z1750⟩,⟨(R u57 Z2522 57),(R (R Z6410 u28 28) u92 92),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3710,(R Z7801 u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4241 u56 56) u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1023,(R Z5014 u78 78),Z1023,Z1023⟩,⟨Z1959,Z5636,Z1959,Z1959⟩,⟨(R u57 Z2946 57),(R Z6864 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4590,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1220 84),(R (R Z5304 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2167,Z5762,Z2167,Z2167⟩,⟨Z3325,(R Z7181 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z595 u74 74) u92 92) u108 108),Z4790,(R (R (R Z595 u74 74) u92 92) u108 108),(R (R (R Z595 u74 74) u92 92) u108 108)⟩,⟨Z1584,(R Z5407 u127 127),Z1584,Z1584⟩,⟨(R u126 Z2386 126),Z5998,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3547,(R (R Z7633 u28 28) u92 92),Z3547,Z3547⟩⟩,⟨⟨Z804,(R (R Z4891 u56 56) u120 120),Z804,Z804⟩,⟨Z1771,(R Z5519 u93 93),Z1771,Z1771⟩,⟨Z2576,Z6502,Z2576,Z2576⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R Z4944 u78 78),Z864,Z864⟩,⟨Z1831,(R Z5560 u93 93),Z1831,Z1831⟩,⟨Z2657,(R Z6630 u99 99),Z2657,Z2657⟩⟩,⟨⟨Z289,Z4334,Z289,Z289⟩,⟨Z1107,(R (R (R Z5044 u56 56) u78 78) u120 120),Z1107,Z1107⟩,⟨(R u71 Z2013 71),Z5673,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),(R (R Z6992 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z446,(R Z4670 u127 127),Z446,Z446⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5338 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2241 u99 99),(R (R Z5799 u56 56) u120 120),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3388,(R (R Z7322 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z663,(R Z4824 u93 93),Z663,Z663⟩,⟨(R Z1655 u92 92),Z5437,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2448 u127 127),(R (R Z6254 u28 28) u92 92),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3613,(R (R Z7743 u28 28) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3976 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,(R (R Z4967 u78 78) u93 93),Z909,Z909⟩,⟨(R (R Z1869 u99 99) u108 108),Z5590,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2700,(R Z6731 u74 74),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z319 71),Z4434,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R Z5222 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,(R (R Z5705 u56 56) u120 120),Z2071,Z2071⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7060 u74 74),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z518,(R (R (R Z4727 u56 56) u120 120) u127 127),Z518,Z518⟩,⟨Z1384,Z5361,Z1384,Z1384⟩,⟨(R u44 Z2258 44),(R Z5827 u127 127),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3447,(R (R Z7448 u28 28) u92 92),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z733 71),Z4849,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1726,Z5467,Z1726,Z1726⟩,⟨Z2490,Z6354,Z2490,Z2490⟩,⟨Z3651,(R Z7769 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4063 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1003 84),(R (R Z4990 u78 78) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u54 Z1927 54),Z5615,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6843 u28 28) u92 92),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4543 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,Z5268,Z1182,Z1182⟩,⟨(R u121 Z2115 121),(R (R Z5744 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7128 u28 28) u74 74) u92 92),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z548,Z4768,Z548,Z548⟩,⟨(R u126 Z1544 126),(R Z5389 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2321 u61 61),(R (R Z5866 u56 56) u120 120),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3501,(R (R Z7578 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z777,(R (R Z4873 u56 56) u120 120),Z777,Z777⟩,⟨Z1754,(R Z5502 u127 127),Z1754,Z1754⟩,⟨(R u121 Z2542 121),Z6438,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4246,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1050,(R Z5019 u78 78),Z1050,Z1050⟩,⟨(R Z1974 u118 118),(R Z5642 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2951 121),(R Z6888 u74 74),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4599,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),(R Z5313 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2187 u74 74),Z5768,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3351,(R (R Z7249 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z599,Z4794,Z599,Z599⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5416 u56 56) u120 120) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2401,Z6018,Z2401,Z2401⟩,⟨Z3563,(R (R Z7650 u28 28) u92 92),Z3563,Z3563⟩⟩,⟨⟨(R Z808 u78 78),Z4896,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1789,(R Z5525 u93 93),Z1789,Z1789⟩,⟨Z2602,Z6526,Z2602,Z2602⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z887 u20 20),(R (R (R Z4949 u56 56) u78 78) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u44 Z1835 44),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2663 u99 99),(R Z6650 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨Z296,(R Z4377 u93 93),Z296,Z296⟩,⟨Z1116,(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),Z1116,Z1116⟩,⟨Z2030,Z5680,Z2030,Z2030⟩,⟨(R u57 Z3030 57),(R (R Z6999 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z456,(R (R Z4683 u56 56) u120 120),Z456,Z456⟩,⟨(R (R Z1338 u74 74) u92 92),Z5342,(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,⟨(R u44 Z2246 44),Z5805,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3415,(R (R Z7357 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4830,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1659,(R Z5442 u127 127),Z1659,Z1659⟩,⟨(R Z2452 u127 127),Z6282,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3618,(R (R (R Z7749 u28 28) u92 92) u99 99),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4002,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R (R (R (R Z4976 u56 56) u78 78) u93 93) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1894 u53 53),(R Z5597 u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u84 Z2707 84),(R Z6739 u74 74),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z324 71),Z4447,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R (R Z5234 u93 93) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2079 u120 120),Z5710,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z7069 u74 74),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z525,(R (R Z4737 u78 78) u93 93),Z525,Z525⟩,⟨(R Z1389 u92 92),Z5373,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u44 Z2262 44),(R Z5837 u127 127),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3454,Z7458,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z742 71),Z4859,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1736,(R (R Z5478 u56 56) u120 120),Z1736,Z1736⟩,⟨(R Z2502 u108 108),Z6370,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3670,(R Z7779 u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4084 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1012 84),(R Z4996 u78 78),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u54 Z1934 54),Z5623,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2843,Z6848,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z340 7),Z4562,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5275,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u121 Z2123 121),Z5753,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3303 126),(R (R (R Z7132 u28 28) u74 74) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u44 Z555 44),Z4775,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1555,(R (R Z5394 u56 56) u120 120),Z1555,Z1555⟩,⟨Z2339,Z5954,Z2339,Z2339⟩,⟨Z3517,(R (R (R Z7590 u28 28) u92 92) u99 99),Z3517,Z3517⟩⟩,⟨⟨Z783,(R (R Z4880 u56 56) u120 120),Z783,Z783⟩,⟨Z1758,(R Z5509 u93 93),Z1758,Z1758⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6462,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4276,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1070 u93 93),(R (R (R Z5026 u56 56) u78 78) u120 120),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1981 7),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R (R Z6922 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,Z4614,Z387,Z387⟩,⟨(R u57 Z1248 57),Z5320,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2191 44),(R (R Z5776 u56 56) u120 120),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3357,(R (R Z7255 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z615,(R Z4799 u93 93),Z615,Z615⟩,⟨Z1614,(R Z5421 u93 93),Z1614,Z1614⟩,⟨Z2407,Z6066,Z2407,Z2407⟩,⟨Z3569,(R (R Z7692 u28 28) u92 92),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z814 1),(R Z4922 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,(R Z5534 u93 93),Z1819,Z1819⟩,⟨(R Z2611 u118 118),(R (R Z6546 u28 28) u92 92),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31873 ok31873)
