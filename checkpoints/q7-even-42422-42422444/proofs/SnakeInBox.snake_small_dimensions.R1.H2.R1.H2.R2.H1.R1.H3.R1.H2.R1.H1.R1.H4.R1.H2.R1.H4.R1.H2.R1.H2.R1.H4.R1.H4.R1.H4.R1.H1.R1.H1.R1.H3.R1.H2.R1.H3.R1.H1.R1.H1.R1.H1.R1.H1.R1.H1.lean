import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s28720 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046683659) (lf 57349) (lf 57349)) (node (lf 125906229436549) (lf 125358553464916) (lf 125906229436549) (lf 125906229436549)) (node (lf 56629748359235) (lf 8412724213885960978504) (lf 56629748359235) (lf 56629748359235)) (node (lf 8523817079) (lf 999873891047030792) (lf 8523817079) (lf 8523817079))) (node (node (lf 221195) (lf 1026937269984591879) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 8486403088396713525292) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 9372063005305799114848) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 10066722838) (lf 3326217) (lf 3326217))) (node (node (lf 117110136283269) (lf 9371765728147973521432) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 9371927873127721943092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 1130496975293464602) (lf 15101305045) (lf 15101305045)) (node (lf 3162431) (lf 999900283486847014) (lf 3162431) (lf 3162431))) (node (node (lf 4228128799) (lf 119858847760436) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866551) (lf 8412670162993851039802) (lf 140200551866551) (lf 140200551866551)) (node (lf 134155788124324) (lf 138003608961118) (lf 134155788124324) (lf 134155788124324)) (lf 3187075))) (node (node (node (lf 1335443) (lf 981883683873701940) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 139652607492186) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466154191170060422) (lf 9371954907919625748556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114783927) (lf 104463000387596) (lf 17114783927) (lf 17114783927))) (node (node (lf 647215) (lf 1117012563415990362) (lf 647215) (lf 647215)) (node (lf 3557187603) (lf 8265105209906579554348) (lf 3557187603) (lf 3557187603)) (node (lf 1744981) (lf 1130494775062216712) (lf 1744981) (lf 1744981)) (node (lf 3227927) (lf 999881587628425238) (lf 3227927) (lf 3227927))) (node (node (lf 84023517546408279781031942) (lf 9371846792941266337816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711688377) (lf 864791191127326774) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 16845635616) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342663) (lf 122057199960106) (lf 3342663) (lf 3342663))) (node (node (lf 10625756967207516225560) (lf 12214681654) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115624304800) (lf 7527172407557188288576) (lf 106115624304800) (lf 106115624304800)) (node (lf 66527500755045) (lf 138001863475268) (lf 66527500755045) (lf 66527500755045)) (lf 810731504870522904))) (node (node (node (lf 11074084997) (lf 1144014369970962486) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 7379508371979579588652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829174317131) (lf 9371954912317672259668) (lf 58829174317131) (lf 58829174317131)) (node (lf 2056379) (lf 720657311219318804) (lf 2056379) (lf 2056379))) (node (node (lf 10805715081) (lf 102264782405656) (lf 10805715081) (lf 10805715081)) (node (lf 169328347742228) (lf 9372062976718496792620) (lf 169328347742228) (lf 169328347742228)) (node (lf 12618104422856248672326) (lf 1130491476795719692) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178789) (lf 91270202834976) (lf 3178789) (lf 3178789))) (node (node (lf 1261021641035644936) (lf 8486511163792654336024) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9224227824150620029098) (lf 8486466144289054965814) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 193520556818464) (lf 1103489671985922086) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244383) (lf 999907981276201030) (lf 3244383) (lf 3244383))) (node (node (lf 2886000675) (lf 112163071557696) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 9371900858127027437632) (lf 15235342531) (lf 15235342531)) (node (lf 2089191) (lf 828743704423596040) (lf 2089191) (lf 2089191)) (lf 11543830572))) (node (node (node (lf 1368199) (lf 954873081225707592) (lf 1368199) (lf 1368199)) (node (lf 3288703013) (lf 819749697295401004) (lf 3288703013) (lf 3288703013)) (node (lf 13758931085) (lf 9371972927815693402198) (lf 13758931085) (lf 13758931085)) (node (lf 3187075) (lf 108861583835156) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 7527046284777389129752) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 9150485879449511854132) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275530) (lf 1103486372243030036) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260721) (lf 909815092638990368) (lf 3260721) (lf 3260721))) (node (node (lf 828746454143238280) (lf 116559775957036) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738356211759) (lf 7527136375461634375738) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007331) (lf 16845832240) (lf 15504007331) (lf 15504007331)) (node (lf 3457387) (lf 999906876395864132) (lf 3457387) (lf 3457387))) (node (node (lf 10773348923200854310916) (lf 126457259802696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840344261) (lf 9372062987713613070400) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056439) (lf 91268592222216) (lf 2056439) (lf 2056439)) (lf 14362001419)))) (node (node (node (node (lf 286731) (lf 954857688062918700) (lf 286731) (lf 286731)) (node (lf 56628540137507) (lf 139652204838996) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687883331) (lf 1026930673317609544) (lf 56630687883331) (lf 56630687883331)) (node (lf 8523800679) (lf 7305604284502109274124) (lf 8523800679) (lf 8523800679))) (node (node (lf 9887652990688889487364) (lf 116557293109332) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819226791) (lf 7896125292435443646508) (lf 12819226791) (lf 12819226791)) (node (lf 5839151171) (lf 1144039658134257764) (lf 5839151171) (lf 5839151171)) (node (lf 3260685) (lf 7305766419586253045782) (lf 3260685) (lf 3260685))) (node (node (lf 7822230218758660702340) (lf 837753100688637976) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107974297) (lf 8486529193584326639668) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 1130525562596212762) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 108862791794726) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 12080463924) (lf 6375596059) (lf 6375596059)) (node (lf 1144019871287689390) (lf 8412697184591615311930) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 65427854647335) (lf 1130514569895690302) (lf 65427854647335) (lf 65427854647335)) (lf 3383707))) (node (node (node (lf 1089541) (lf 1116991672695062580) (lf 1089541) (lf 1089541)) (node (lf 12416508041) (lf 136354475212896) (lf 12416508041) (lf 12416508041)) (node (lf 57729259987013) (lf 9371972922318135263308) (lf 57729259987013) (lf 57729259987013)) (node (lf 9372063017957162926262) (lf 108861046964236) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1433735) (lf 123154362876000) (lf 1433735) (lf 1433735)) (node (lf 12148170915) (lf 9371927868729675431980) (lf 12148170915) (lf 12148170915)) (node (lf 186922681532436) (lf 1103486371437723656) (lf 186922681532436) (lf 186922681532436)) (node (lf 3408153) (lf 93468823470106) (lf 3408153) (lf 3408153))) (node (node (lf 118209782145171) (lf 9371864807339775852568) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576050203) (lf 7896125297933001785398) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862875) (lf 1130494776941264932) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391829) (lf 12348882992) (lf 3391829) (lf 3391829))) (node (node (lf 123705863905425) (lf 109963645616186) (lf 123705863905425) (lf 123705863905425)) (node (lf 4765294659) (lf 8265042170506912530496) (lf 4765294659) (lf 4765294659)) (node (lf 1621353597059760200) (lf 138001997692998) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 900803497418096664))) (node (node (node (lf 13221601413) (lf 1026922976333217803) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431523) (lf 8264952087519248678956) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979607107) (lf 9371972926716181774420) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007229) (lf 90169885884436) (lf 2007229) (lf 2007229))) (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 7379535397975390371892) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211661586583) (lf 1130496974353940492) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211559) (lf 87967909937184) (lf 3211559) (lf 3211559))) (node (node (lf 84122774184073) (lf 9150611964845915668504) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227823600260169882) (lf 8412724203990356328502) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321377) (lf 1130514568285077542) (lf 15101321377) (lf 15101321377)) (node (lf 3375457) (lf 14899675230) (lf 3375457) (lf 3375457))) (node (node (lf 11476967587) (lf 123158187999296) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 981890278997311552) (lf 1613893) (lf 1613893)) (node (lf 974947) (lf 7305586267904576503816) (lf 974947) (lf 974947)) (lf 12214919222))) (node (node (node (lf 9739988966106397196292) (lf 1035937874518523976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915460059277) (lf 7896044227642150830124) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989323) (lf 9372062999808240975958) (lf 6375989323) (lf 6375989323)) (node (lf 3252619) (lf 7010456384819777716246) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 8412490000317058220056) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 8412634130898297126964) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287405265141786) (lf 1103503964429336596) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3424565) (lf 93469494558756) (lf 3424565) (lf 3424565))) (node (node (lf 50031738740763) (lf 125355869110316) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956063) (lf 864793390150582330) (lf 69823350956063) (lf 69823350956063)) (node (lf 6778806341) (lf 138001997414448) (lf 6778806341) (lf 6778806341)) (node (lf 3391859) (lf 999907975907491910) (lf 3391859) (lf 3391859))) (node (node (lf 15369281699) (lf 116561923440716) (lf 15369281699) (lf 15369281699)) (node (lf 125908377247941) (lf 8265096218100487585864) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056419) (lf 999900281473581064) (lf 2056419) (lf 2056419)) (lf 15033491552)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819754097288069172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 14362165334) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768226848774) (lf 9371981927318366765128) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7986798647) (lf 7305658327697637818380) (lf 7986798647) (lf 7986798647))) (node (node (lf 112711552835717) (lf 1008923973335646294) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681342992) (lf 9150503889449974857772) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698586323) (lf 1130480481410842632) (lf 14698586323) (lf 14698586323)) (node (lf 3260687) (lf 7305793441184017317910) (lf 3260687) (lf 3260687))) (node (node (lf 30238247673875) (lf 8265006119719660945432) (lf 30238247673875) (lf 30238247673875)) (node (lf 12416639129) (lf 8043618185729653817398) (lf 12416639129) (lf 12416639129)) (node (lf 53332690001999) (lf 137999447097376) (lf 53332690001999) (lf 53332690001999)) (node (lf 3506497) (lf 11408900138) (lf 3506497) (lf 3506497))) (node (node (lf 1318945) (lf 105565330604086) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 1008908578226700346) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007367) (lf 1130525565012131902) (lf 15504007367) (lf 15504007367)) (lf 3539327))) (node (node (node (lf 4630585349) (lf 900819990092513334) (lf 4630585349) (lf 4630585349)) (node (lf 11141415048) (lf 136354743648356) (lf 11141415048) (lf 11141415048)) (node (lf 1477237857281687620) (lf 8265105231896812109908) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 25233924214) (lf 122055186694156) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214731789) (lf 1117018060974129252) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 1026915280154820652) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364884) (lf 1130512367248523272) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195163) (lf 104463939911706) (lf 3195163) (lf 3195163))) (node (node (lf 963870386017198214) (lf 8043744270026546003992) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1414162721943142426) (lf 9371864823832450269238) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1144037465621479638) (lf 1103492970386636836) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3539285) (lf 13556596784) (lf 3539285) (lf 3539285))) (node (node (lf 123156108083344) (lf 119859250413626) (lf 123156108083344) (lf 123156108083344)) (node (lf 6644359235) (lf 9371846814931498893376) (lf 6644359235) (lf 6644359235)) (node (lf 7181262891) (lf 138002266128458) (lf 7181262891) (lf 7181262891)) (lf 981868290710913048))) (node (node (node (lf 7231862348606289805445) (lf 963875882433953856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102266125508770) (lf 9371756731943835041836) (lf 102266125508770) (lf 102266125508770)) (node (lf 13691871426) (lf 8412697199984778100822) (lf 13691871426) (lf 13691871426)) (node (lf 210015244697694) (lf 93468420816916) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 5570224147) (lf 125354526933016) (lf 5570224147) (lf 5570224147)) (node (lf 9002839869819446395028) (lf 8265006135112823734324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951430) (lf 1103490769752735756) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162411) (lf 104464342564896) (lf 3162411) (lf 3162411))) (node (node (lf 101715094462601) (lf 1143997876692402200) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559221) (lf 1026920777712959542) (lf 12953559221) (lf 12953559221)) (node (lf 6913040483) (lf 138000118186026) (lf 6913040483) (lf 6913040483)) (node (lf 3514795) (lf 882809987549134910) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 136352327729216) (lf 12013854883) (lf 12013854883)) (node (lf 55531042054213) (lf 1008911876761583680) (lf 55531042054213) (lf 55531042054213)) (node (lf 811059) (lf 693629116385280008) (lf 811059) (lf 811059)) (lf 12482723851))) (node (node (node (lf 9731907717) (lf 954875280248963148) (lf 9731907717) (lf 9731907717)) (node (lf 103365704237196) (lf 9371783753541599313964) (lf 103365704237196) (lf 103365704237196)) (node (lf 1679561) (lf 9371972930014716657754) (lf 1679561) (lf 1679561)) (node (lf 3514795) (lf 828750302432985110) (lf 3514795) (lf 3514795))) (node (node (lf 10182981044251920580612) (lf 7379508360984463310872) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802102669463) (lf 954862084163272756) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410684874907) (lf 1130496975025029142) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408183) (lf 104464611000356) (lf 3408183) (lf 3408183))) (node (node (lf 85232590957989897410068490) (lf 139649520484396) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251522628260181950494) (lf 900822187169611834) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7047258149) (lf 134705073340464) (lf 7047258149) (lf 7047258149)) (lf 3252619)) (node (node (lf 11611185285) (lf 125358016593996) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172896167502018) (lf 9371900862525073948744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1859763) (lf 104462731952136) (lf 1859763) (lf 1859763)) (lf 15301640203)))) (node (node (node (node (lf 1597573) (lf 900818890580885556) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 125358956118106) (lf 15503515811) (lf 15503515811)) (node (lf 127008023060679) (lf 8486457149184428113996) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712130775) (lf 765688909446594572) (lf 16712130775) (lf 16712130775))) (node (node (lf 112161729937549) (lf 1117010364392734806) (lf 112161729937549) (lf 112161729937549)) (node (lf 1466419) (lf 8412670155297269645356) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 1130488177992351752) (lf 14430134467) (lf 14430134467)) (node (lf 3227925) (lf 891795196571336726) (lf 3227925) (lf 3227925))) (node (node (lf 47832447049751) (lf 9371810764144247308312) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288703129) (lf 9150422830154240180278) (lf 106115288703129) (lf 106115288703129)) (node (lf 52232909938767) (lf 1130511269347491872) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211591) (lf 107763548586026) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293657) (lf 119858981978166) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691421881) (lf 1035930175990972474) (lf 106115691421881) (lf 106115691421881)) (node (lf 16577781927) (lf 1130514570298343492) (lf 16577781927) (lf 16577781927)) (lf 139647037456395))) (node (node (node (lf 2483200005) (lf 1026920779659116598) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 139653412798566) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 8265123246295321624660) (lf 13490495625) (lf 13490495625)) (node (lf 136905708437688) (lf 675621314945531924) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3288604689) (lf 1144050653854679160) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 9150620983040286703660) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1130525561388253192) (lf 1761367) (lf 1761367)) (node (lf 3178785) (lf 111061009776666) (lf 3178785) (lf 3178785))) (node (node (lf 13745439023113) (lf 9371909843336049639448) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276715) (lf 954863183674900534) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 134701314867238) (lf 1843297) (lf 1843297)) (node (lf 3490135) (lf 12752191550) (lf 3490135) (lf 3490135))) (node (node (lf 1335331) (lf 12483117114) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 8043735284817523802176) (lf 14161584323) (lf 14161584323)) (node (lf 876589) (lf 2056296) (lf 876589) (lf 876589)) (lf 1035911486239457304))) (node (node (node (lf 319495) (lf 1035933476472012864) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 7822239236948668891180) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 1008923971389489238) (lf 1679437) (lf 1679437)) (node (lf 17114783935) (lf 12349243412) (lf 17114783935) (lf 17114783935))) (node (node (lf 12013707411) (lf 139648178307096) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 7822320306140008218676) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568553853078) (lf 1130525561656688652) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3309867) (lf 108862389141536) (lf 3309867) (lf 3309867))) (node (node (lf 101715631349897) (lf 102266124582956) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564735) (lf 1116992771199942710) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 16443064362) (lf 15504023779) (lf 15504023779)) (node (lf 3309929) (lf 12751536190) (lf 3309929) (lf 3309929))) (node (node (lf 8338730055520019054755) (lf 117661166649416) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 9371972915721065496640) (lf 117111747289283) (lf 117111747289283)) (node (lf 2056437) (lf 87970057289736) (lf 2056437) (lf 2056437)) (lf 14227767303))) (node (node (node (lf 13490069641) (lf 1035940073541779532) (lf 13490069641) (lf 13490069641)) (node (lf 3288719399) (lf 864785693569187884) (lf 3288719399) (lf 3288719399)) (node (lf 1843401) (lf 9150612004428334268512) (lf 1843401) (lf 1843401)) (node (lf 3211529) (lf 90170020102166) (lf 3211529) (lf 3211529))) (node (node (lf 117110136283283) (lf 7084369463003828371480) (lf 117110136283283) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 8412679166894570913844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224362949183415074970) (lf 1130514567211335702) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391803) (lf 11006705700) (lf 3391803) (lf 3391803))) (node (node (lf 14631256219) (lf 109963242962996) (lf 14631256219) (lf 14631256219)) (node (lf 106115691372719) (lf 8265060181606887161914) (lf 106115691372719) (lf 106115691372719)) (node (lf 125909316706469) (lf 138001461477438) (lf 125909316706469) (lf 125909316706469)) (lf 3449251)) (node (node (lf 15369281669) (lf 139651667968076) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172895966150788) (lf 963880278534307912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2007269) (lf 111059801817096) (lf 2007269) (lf 2007269)) (lf 868363))))) (node (node (node (node (node (lf 155653) (lf 810742499986800684) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 126458065109076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 1008916274808094792) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121147495) (lf 81373255860236) (lf 8121147495) (lf 8121147495))) (node (node (lf 352267) (lf 1026937272333533268) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 900814490588217388) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 9150621013826612281444) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 12349259798) (lf 3178765) (lf 3178765))) (node (node (lf 810731505810817156) (lf 7084387477402337886232) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653868811560468630) (lf 8412724202890844700724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 138001058578458) (lf 15101305037) (lf 15101305037)) (node (lf 3211583) (lf 104464745218086) (lf 3211583) (lf 3211583))) (node (node (lf 6375612447) (lf 123157382692916) (lf 6375612447) (lf 6375612447)) (node (lf 140200551833775) (lf 954865382698156090) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892455) (lf 16845832296) (lf 1892455) (lf 1892455)) (lf 3219847))) (node (node (node (lf 1597587) (lf 981883680853491723) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 125359358771296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575462789254) (lf 8486529206778466173004) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577781975) (lf 7305793435686459179020) (lf 16577781975) (lf 16577781975))) (node (node (lf 81605370723245044590002182) (lf 1144034161180262490) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 8486466138791496826924) (lf 3959873587) (lf 3959873587)) (node (lf 186922681647172) (lf 1130496974085505032) (lf 186922681647172) (lf 186922681647172)) (node (lf 3277079) (lf 87971265249306) (lf 3277079) (lf 3277079))) (node (node (lf 100615582834835) (lf 7822338305145354944536) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622809) (lf 9150449851752004452406) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424395685918) (lf 1103503965234642976) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3457353) (lf 11409358890) (lf 3457353) (lf 3457353))) (node (node (lf 10625756967207516225552) (lf 136351656640566) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115624272032) (lf 7822320312737077985344) (lf 106115624272032) (lf 106115624272032)) (node (lf 57731273498697) (lf 1130514570432561222) (lf 57731273498697) (lf 57731273498697)) (lf 819738704125280280))) (node (node (node (lf 13221568645) (lf 864793387331960839) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 7527082324569524437036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979623499) (lf 8486529211176512684116) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056413) (lf 6272631656766815633428) (lf 2056413) (lf 2056413))) (node (node (lf 1187977) (lf 105563317338136) (lf 1187977) (lf 1187977)) (node (lf 101716973740197) (lf 7822239241346715402292) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248672278) (lf 1130493675819008012) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195173) (lf 8191102054232423186464) (lf 3195173) (lf 3195173))) (node (node (lf 1261025489527685128) (lf 9371954879332323426328) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9224227824150620029082) (lf 963870382929657910) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 23623114784) (lf 1103490771497566246) (lf 23623114784) (lf 23623114784)) (node (lf 3277151) (lf 108864000032838) (lf 3277151) (lf 3277151))) (node (node (lf 3422871587) (lf 116561118134336) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 8412679173491640680512) (lf 14161633475) (lf 14161633475)) (node (lf 1892527) (lf 81372987424776) (lf 1892527) (lf 1892527)) (lf 11543085067))) (node (node (node (lf 1630343) (lf 963880280480464968) (lf 1630343) (lf 1630343)) (node (lf 3288702989) (lf 9371765739143089799212) (lf 3288702989) (lf 3288702989)) (node (lf 14832738445) (lf 1035945569153761366) (lf 14832738445) (lf 14832738445)) (node (lf 3195139) (lf 111060607123476) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 7822194189957278826520) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 9371846808334429126708) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275482) (lf 1103489670777962516) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309873) (lf 122056528871456) (lf 3309873) (lf 3309873))) (node (node (lf 828750302635278472) (lf 117659287601196) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738356211743) (lf 8043645209526441345082) (lf 35738356211743) (lf 35738356211743)) (node (lf 1035953273856082082) (lf 138001460478000) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3285391) (lf 111063962566726) (lf 3285391) (lf 3285391))) (node (node (lf 10773348927599370608644) (lf 13422641224) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 125908377215173) (lf 8486421118188385828936) (lf 125908377215173) (lf 125908377215173)) (node (lf 2023651) (lf 93467615510536) (lf 2023651) (lf 2023651)) (lf 14630469639)))) (node (node (node (node (lf 286739) (lf 963864887317676076) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 119861129461846) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687948871) (lf 9150611991234194735176) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523800663) (lf 84671790792716) (lf 8523800663) (lf 8523800663))) (node (node (lf 9887797105876965343236) (lf 1117009264881107028) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1433767) (lf 8265060173910305767468) (lf 1433767) (lf 1433767)) (node (lf 6107586627) (lf 1117019159479009382) (lf 6107586627) (lf 6107586627)) (node (lf 3162383) (lf 104463671476246) (lf 3162383) (lf 3162383))) (node (node (lf 954862087049461892) (lf 9371783742546483036184) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953526455) (lf 1026919678201331764) (lf 12953526455) (lf 12953526455)) (node (lf 53332690034775) (lf 1130493677161185312) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375425) (lf 111061815083046) (lf 3375425) (lf 3375425))) (node (node (lf 4228112407) (lf 136351522422836) (lf 4228112407) (lf 4228112407)) (node (lf 1144019871287656622) (lf 981886980462428218) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 13208400238713586335814) (lf 16443228222) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3408255))) (node (node (node (lf 872488965) (lf 1144013270459334708) (lf 872488965) (lf 872488965)) (node (lf 12416491657) (lf 139653010145376) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 1117004865827848268) (lf 40136939708425) (lf 40136939708425)) (node (lf 2039929) (lf 891789699013197836) (lf 2039929) (lf 2039929))) (node (node (lf 11678122118) (lf 1117015861950873696) (lf 11678122118) (lf 11678122118)) (node (lf 12148170899) (lf 8486511174787770613804) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 1130507969201946632) (lf 117112149942421) (lf 117112149942421)) (node (lf 3490073) (lf 765696606027989018) (lf 3490073) (lf 3490073))) (node (node (lf 819738705199775878) (lf 8412670144302153367576) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1414164371814629418) (lf 8265060179407863906358) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140202833862871) (lf 1130496975964553252) (lf 140202833862871) (lf 140202833862871)) (node (lf 3424597) (lf 12751192112) (lf 3424597) (lf 3424597))) (node (node (lf 123708011454617) (lf 112162668904506) (lf 123708011454617) (lf 123708011454617)) (node (lf 5033730115) (lf 8412616123096857378880) (lf 5033730115) (lf 5033730115)) (node (lf 1621361843598311496) (lf 16443326538) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 918817895927611416))) (node (node (node (lf 11074183301) (lf 1116994971229945914) (lf 11074183301) (lf 11074183301)) (node (lf 837765199746654370) (lf 8412526040109193527340) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 99739700883462732043010058) (lf 1035944469642133588) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1810621) (lf 91269397528596) (lf 1810621) (lf 1810621))) (node (node (lf 1812111379) (lf 117657945423896) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 8412553066105004310580) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 137998104920076) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227943) (lf 12349341728) (lf 3227943) (lf 3227943))) (node (node (lf 101715094462613) (lf 9371972893730832941080) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559227) (lf 8486511180285328752694) (lf 12953559227) (lf 12953559227)) (node (lf 15101304993) (lf 16443031590) (lf 15101304993) (lf 15101304993)) (node (lf 3408225) (lf 1507432) (lf 3408225) (lf 3408225))) (node (node (lf 12013838499) (lf 125357211287616) (lf 12013838499) (lf 12013838499)) (node (lf 46734143692867) (lf 9371927879724791709760) (lf 46734143692867) (lf 46734143692867)) (node (lf 974931) (lf 82472499068936) (lf 974931) (lf 974931)) (lf 12214255627))) (node (node (node (lf 79791760533807327459983364) (lf 109960223342664) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460010125) (lf 8043618180232095678508) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 8412724223781565628506) (lf 6375989319) (lf 6375989319)) (node (lf 3260675) (lf 7305604289999667413014) (lf 3260675) (lf 3260675))) (node (node (lf 46732801122323) (lf 8486276976612030644248) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091735) (lf 918833287144243252) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350171) (lf 134700107366420) (lf 122610379350171) (lf 122610379350171)) (node (lf 3506485) (lf 11006246948) (lf 3506485) (lf 3506485))) (node (node (lf 50031738707987) (lf 126455380754476) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705591) (lf 9150449853951027707962) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778806309) (lf 138002265882672) (lf 6778806309) (lf 6778806309)) (node (lf 3424627) (lf 13556842570) (lf 3424627) (lf 3424627))) (node (node (lf 125905692565667) (lf 117661435084876) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 8412670170690432434248) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056403) (lf 101164197412872) (lf 2056403) (lf 2056403)) (lf 15033171979)))) (node (node (node (node (lf 1106053) (lf 837768495797583924) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109417990) (lf 136353804124246) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768159698950) (lf 1117002666804592712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986667575) (lf 91268860657676) (lf 7986667575) (lf 7986667575))) (node (node (lf 94567664820356) (lf 1026938371845161046) (lf 94567664820356) (lf 94567664820356)) (node (lf 1369121227842879504) (lf 9371864818334892130348) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916739) (lf 1103463281693196296) (lf 14295916739) (lf 14295916739)) (node (lf 3293455) (lf 107762206408726) (lf 3293455) (lf 3293455))) (node (node (lf 47830433718291) (lf 8412580072309605793816) (lf 47830433718291) (lf 47830433718291)) (node (lf 16711622839) (lf 8264979114614571089974) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701911) (lf 138001058627616) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522881) (lf 12349423658) (lf 3522881) (lf 3522881))) (node (node (lf 35736342749209) (lf 109963377180726) (lf 35736342749209) (lf 35736342749209)) (node (lf 175926223028272) (lf 9371954898024021098554) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007335) (lf 138001460822078) (lf 15504007335) (lf 15504007335)) (lf 117656804573195))) (node (node (node (lf 1409392645) (lf 918834388602028086) (lf 1409392645) (lf 1409392645)) (node (lf 101166211170440) (lf 139653278580836) (lf 101166211170440) (lf 101166211170440)) (node (lf 1477237857281671176) (lf 8412679184486756958292) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 25233924200) (lf 9396092940) (lf 25233924200) (lf 25233924200))) (node (node (lf 3288473613) (lf 1144039658134208523) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 9150611975841031946284) (lf 12550824099) (lf 12550824099)) (node (lf 1098995421161226388) (lf 1130514566271811592) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244315) (lf 8191210137324945391642) (lf 3244315) (lf 3244315))) (node (node (lf 963870385950048390) (lf 8265105198911463276568) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105016045559979) (lf 7896161326730020814902) (lf 105016045559979) (lf 105016045559979)) (node (lf 139653010940122) (lf 16443015204) (lf 139653010940122) (lf 139653010940122)) (node (lf 3359063) (lf 14898937904) (lf 3359063) (lf 3359063))) (node (node (lf 123158188531864) (lf 123157785346106) (lf 123158188531864) (lf 123158188531864)) (node (lf 6644392003) (lf 8412634137495366893632) (lf 6644392003) (lf 6644392003)) (node (lf 1630361895557480490) (lf 16443490398) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1008889888475185176))) (node (node (node (lf 1105927) (lf 981890280943468608) (lf 1105927) (lf 1105927)) (node (lf 102266259726498) (lf 7084369473998944649260) (lf 102266259726498) (lf 102266259726498)) (node (lf 14631403723) (lf 981902373625217110) (lf 14631403723) (lf 14631403723)) (node (lf 210015244697662) (lf 101165002260500) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 5570256915) (lf 126454038577176) (lf 5570256915) (lf 5570256915)) (node (lf 9002857884217955877012) (lf 8412580087702768582708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917328870719638) (lf 1130512367516958732) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195179) (lf 7305793446681575456800) (lf 3195179) (lf 3195179))) (node (node (lf 88520954912905) (lf 9372062965723380514840) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559213) (lf 9150611981338590085174) (lf 12953559213) (lf 12953559213)) (node (lf 7181475939) (lf 1130507971483648042) (lf 7181475939) (lf 7181475939)) (node (lf 3539297) (lf 108864402407486) (lf 3539297) (lf 3539297))) (node (node (lf 15235080355) (lf 139650862661696) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 8486529200181396406336) (lf 55531042086981) (lf 55531042086981)) (node (lf 679987) (lf 828750301493461000) (lf 679987) (lf 679987)) (lf 12886007872))) (node (node (node (lf 10268778629) (lf 963882479503720524) (lf 10268778629) (lf 10268778629)) (node (lf 103365704188044) (lf 7527136367765052981292) (lf 103365704188044) (lf 103365704188044)) (node (lf 1843405) (lf 1144034160576118874) (lf 1843405) (lf 1843405)) (node (lf 3547567) (lf 87970996813846) (lf 3547567) (lf 3547567))) (node (node (lf 10182981059645284720658) (lf 8264952076524132401176) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 105015642841239) (lf 9371900851529957670964) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029675210) (lf 137998776008726) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424567) (lf 108862657576996) (lf 3424567) (lf 3424567))) (node (node (lf 120409073868947) (lf 100067638165556) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405495) (lf 9150485882748046737466) (lf 106115691405495) (lf 106115691405495)) (node (lf 57731139018789) (lf 138003608223792) (lf 57731139018789) (lf 57731139018789)) (lf 3375481)) (node (node (lf 15369347237) (lf 126457528238156) (lf 15369347237) (lf 15369347237)) (node (lf 7822338331541218279556) (lf 8043744296414825070664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1728691) (lf 8191210127429340741640) (lf 1728691) (lf 1728691)) (lf 15435874315)))) (node (node (node (node (lf 1204359) (lf 918833289090400308) (lf 1204359) (lf 1204359)) (node (lf 12282355879) (lf 126458467762266) (lf 12282355879) (lf 12282355879)) (node (lf 127008023044291) (lf 954875278302806092) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712130743) (lf 9395634188) (lf 16712130743) (lf 16712130743))) (node (node (lf 112161729912964) (lf 1144031962157006934) (lf 112161729912964) (lf 112161729912964)) (node (lf 3691421747) (lf 8486457131592242069548) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1130491476527284232) (lf 14430134419) (lf 14430134419)) (node (lf 3277077) (lf 111060741341206) (lf 3277077) (lf 3277077))) (node (node (lf 84022336846697872777953286) (lf 7527172385566955733016) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416622745) (lf 8043645207327418089526) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451415) (lf 1130512368859136032) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227975) (lf 108863060230186) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293649) (lf 123157516910646) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691389089) (lf 1116994970223198266) (lf 106115691389089) (lf 106115691389089)) (node (lf 15503777959) (lf 16443277380) (lf 15503777959) (lf 15503777959)) (lf 10200743943))) (node (node (node (lf 4630814725) (lf 1026920777309929483) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 16643981418) (lf 58827831877675) (lf 58827831877675)) (node (lf 110514207752328) (lf 9371927890719907987540) (lf 110514207752328) (lf 110514207752328)) (node (lf 16712106168) (lf 84672327663636) (lf 16712106168) (lf 16712106168))) (node (node (lf 9731940489) (lf 94568200896536) (lf 9731940489) (lf 9731940489)) (node (lf 169328347856932) (lf 9371981911925203976236) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641470535) (lf 134699302060040) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211553) (lf 122056126218266) (lf 3211553) (lf 3211553))) (node (node (lf 18143619768329) (lf 8265123213309972791320) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276699) (lf 9371900852629469298742) (lf 105015911276699) (lf 105015911276699)) (node (lf 23623114846) (lf 137999849750566) (lf 23623114846) (lf 23623114846)) (node (lf 3391835) (lf 13154844740) (lf 3391835) (lf 3391835))) (node (node (lf 2617548835) (lf 136351925076026) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 8412670166292385923136) (lf 15235326147) (lf 15235326147)) (node (lf 827469) (lf 134705073422430) (lf 827469) (lf 827469)) (lf 1116976279532273688))) (node (node (node (lf 581639) (lf 1116998269764829248) (lf 581639) (lf 581639)) (node (lf 3288703019) (lf 7896026213243641315372) (lf 3288703019) (lf 3288703019)) (node (lf 13758980293) (lf 9150593984532266614870) (lf 13758980293) (lf 13758980293)) (node (lf 17114587327) (lf 101165002719252) (lf 17114587327) (lf 17114587327))) (node (node (lf 14161191059) (lf 6641602569237720039448) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 7896107282434980642868) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 137998105378828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178801) (lf 8191246169420499304480) (lf 3178801) (lf 3178801))) (node (node (lf 6789122479188201341064) (lf 105564659515436) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738356244535) (lf 1144014369366818870) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 16845717546) (lf 15369789635) (lf 15369789635)) (node (lf 3342697) (lf 108864805060676) (lf 3342697) (lf 3342697))) (node (node (lf 1351717) (lf 119860189937736) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 9371981922920320254016) (lf 125907840311491) (lf 125907840311491)) (node (lf 2007267) (lf 8191075019440519381000) (lf 2007267) (lf 2007267)) (lf 14228185172))) (node (node (node (lf 13490135177) (lf 1117004866834595916) (lf 13490135177) (lf 13490135177)) (node (lf 4228259887) (lf 7822320301741961707564) (lf 4228259887) (lf 4228259887)) (node (lf 1646737) (lf 9371972933313251541088) (lf 1646737) (lf 1646737)) (node (lf 3227913) (lf 7010510428015306260502) (lf 3227913) (lf 3227913))) (node (node (lf 99516071190661) (lf 8412535036313332006936) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 9371909858729212428340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 16442900502) (lf 15101305051) (lf 15101305051)) (node (lf 3440955) (lf 93469628776486) (lf 3440955) (lf 3440955))) (node (node (lf 119859250946194) (lf 112162266251316) (lf 119859250946194) (lf 119859250946194)) (node (lf 140200686117047) (lf 918836585679126586) (lf 140200686117047) (lf 140200686117047)) (node (lf 134155788370116) (lf 138002266783818) (lf 134155788370116) (lf 134155788370116)) (lf 3473785)) (node (node (lf 99517413499013) (lf 117661971955796) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167501956) (lf 9371909869724328706120) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2007253) (lf 909801898499457032) (lf 2007253) (lf 2007253)) (lf 16644104312))))) (node (node (node (node (node (lf 286725) (lf 837764092583575559) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 14227947604) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 9150593976835685220424) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121147479) (lf 7305586270103599759372) (lf 8121147479) (lf 8121147479))) (node (node (lf 614411) (lf 1026937269984591883) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 9150485875051465343020) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 9371981942711529554020) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 999900282413105174) (lf 3195149) (lf 3195149))) (node (node (lf 954846693886673028) (lf 7896044216647034552344) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288719541) (lf 1008905279691817012) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832804045) (lf 1130514567479771162) (lf 14832804045) (lf 14832804045)) (node (lf 3277119) (lf 8191210143922015158310) (lf 3277119) (lf 3277119))) (node (node (lf 2080595991) (lf 125356405981236) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299327662) (lf 8412679170193105797178) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 57731273252903) (lf 1130511271360757822) (lf 57731273252903) (lf 57731273252903)) (lf 3416479))) (node (node (node (lf 1597603) (lf 1026919680147488820) (lf 1597603) (lf 1597603)) (node (lf 12416508069) (lf 126458870415456) (lf 12416508069) (lf 12416508069)) (node (lf 1035945575395639430) (lf 1026932872340865100) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781943) (lf 107761535320076) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187975) (lf 1026943869403299936) (lf 1187975) (lf 1187975)) (node (lf 12282405043) (lf 9371909854331165917228) (lf 12282405043) (lf 12282405043)) (node (lf 186922681647124) (lf 137997836484616) (lf 186922681647124) (lf 186922681647124)) (node (lf 3293463) (lf 720660609754202138) (lf 3293463) (lf 3293463))) (node (node (lf 118207768879251) (lf 7896125281440327368728) (lf 118207768879251) (lf 118207768879251)) (node (lf 9150449853405433594008) (lf 8412616117599299239990) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 105785658223678075989245982) (lf 1130525562998865952) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195211) (lf 1507376) (lf 3195211) (lf 3195211))) (node (node (lf 87046201075363972919787536) (lf 139650191573046) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115490054304) (lf 7896107289032050409536) (lf 106115490054304) (lf 106115490054304)) (node (lf 66527500755017) (lf 16443293766) (lf 66527500755017) (lf 66527500755017)) (lf 837753102634795032))) (node (node (node (lf 10000375941) (lf 864793392096739386) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 7822230229749414133804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033081278531) (lf 1026937270387376212) (lf 50033081278531) (lf 50033081278531)) (node (lf 2056381) (lf 738671705970737172) (lf 2056381) (lf 2056381))) (node (node (lf 1319057) (lf 109961363914776) (lf 1319057) (lf 1319057)) (node (lf 99517816152213) (lf 7896026217641687826484) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419007622332438) (lf 1103473177566429196) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227941) (lf 93469226123296) (lf 3227941) (lf 3227941))) (node (node (lf 1261025489527668744) (lf 8486529178191163850776) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9224227824150619963546) (lf 9371909859828724056118) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101321437) (lf 1130512369261789222) (lf 15101321437) (lf 15101321437)) (node (lf 3318163) (lf 13557497930) (lf 3318163) (lf 3318163))) (node (node (lf 6644097059) (lf 117660629778496) (lf 6644097059) (lf 6644097059)) (node (lf 15235375299) (lf 963875880487796800) (lf 15235375299) (lf 15235375299)) (node (lf 2089135) (lf 666607518621007880) (lf 2089135) (lf 2089135)) (lf 12080701492))) (node (node (node (lf 1122313) (lf 1008916276754251848) (lf 1122313) (lf 1122313)) (node (lf 103915460059301) (lf 7084387488397454164012) (lf 103915460059301) (lf 103915460059301)) (node (lf 990904631520952460) (lf 9371981935014948159574) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3219847) (lf 122055723565076) (lf 3219847) (lf 3219847))) (node (node (lf 14161240211) (lf 7895981166252251250712) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091763) (lf 7822338320538517733428) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558297154224209946) (lf 1103490770289606676) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375413) (lf 10738270240) (lf 3375413) (lf 3375413))) (node (node (lf 828750302635262088) (lf 119858310889516) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 69823350956087) (lf 8265006138411358617658) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876069) (lf 138001863180336) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 122059079008326) (lf 3482023) (lf 3482023))) (node (node (lf 11611185315) (lf 136352864600136) (lf 11611185315) (lf 11611185315)) (node (lf 117111478853765) (lf 9150503904843137646664) (lf 117111478853765) (lf 117111478853765)) (node (lf 2023635) (lf 9127198728) (lf 2023635) (lf 2023635)) (lf 14630838362)))) (node (node (node (node (lf 548883) (lf 1026915282100977708) (lf 548883) (lf 548883)) (node (lf 10846928735012479320070) (lf 123159664394326) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98530627489893313900199942) (lf 9371972920119112007752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523800631) (lf 87970325725196) (lf 8523800631) (lf 8523800631))) (node (node (lf 81000834017446539126980612) (lf 1144030862645379156) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1564847) (lf 8412634126500250615852) (lf 1564847) (lf 1564847)) (node (lf 6107586579) (lf 9372063008604333998182) (lf 6107586579) (lf 6107586579)) (node (lf 3211535) (lf 8191210135125922136086) (lf 3211535) (lf 3211535))) (node (node (lf 954862087250813060) (lf 7379562404179991855128) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106115288719513) (lf 9371972909123995729972) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332690034767) (lf 1130494776672829472) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408193) (lf 122056931524646) (lf 3408193) (lf 3408193))) (node (node (lf 6375596055) (lf 139650057355316) (lf 6375596055) (lf 6375596055)) (node (lf 1144019321196298414) (lf 9371927876426256826426) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 13208400238713586335782) (lf 16845881406) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3441023))) (node (node (node (lf 1409359877) (lf 837769595309211702) (lf 1409359877) (lf 1409359877)) (node (lf 101166211170440) (lf 126459138850916) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259986953) (lf 1144026463994724428) (lf 57729259986953) (lf 57729259986953)) (node (lf 206716307161192) (lf 111060070252556) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1187857) (lf 1144037459715145824) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 1008900881645305900) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 1130511267736879112) (lf 121510330671253) (lf 121510330671253)) (node (lf 3522841) (lf 10335158298) (lf 3522841) (lf 3522841))) (node (node (lf 963853893275631750) (lf 8486457120597125791768) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1414164371814629402) (lf 8412634131997808754742) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140202699612375) (lf 137999715532836) (lf 140202699612375) (lf 140202699612375)) (node (lf 3473749) (lf 13153894448) (lf 3473749) (lf 3473749))) (node (node (lf 123708011454609) (lf 116560715481146) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033746499) (lf 900825485704495168) (lf 5033746499) (lf 5033746499)) (node (lf 1621361843598295112) (lf 16845979722) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 954846692946640920))) (node (node (node (lf 13221666949) (lf 900825487650652224) (lf 13221666949) (lf 13221666949)) (node (lf 95669055742114) (lf 8486313016404165951532) (lf 95669055742114) (lf 95669055742114)) (node (lf 120410282221763) (lf 1117009263874359380) (lf 120410282221763) (lf 120410282221763)) (node (lf 137455329837244) (lf 765693303735009300) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1812127763) (lf 119856968712216) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 7379562419573154644020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 1103486371706159116) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260711) (lf 999900283084193824) (lf 3260711) (lf 3260711))) (node (node (lf 88520954929289) (lf 1035911484293300248) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685107381) (lf 1008906379203444790) (lf 12685107381) (lf 12685107381)) (node (lf 123709958095008) (lf 16845684774) (lf 123709958095008) (lf 123709958095008)) (node (lf 3440993) (lf 7305793463174249873470) (lf 3440993) (lf 3440993))) (node (node (lf 15235063971) (lf 126456722931776) (lf 15235063971) (lf 15235063971)) (node (lf 46734412161093) (lf 8412724209487914467392) (lf 46734412161093) (lf 46734412161093)) (node (lf 974899) (lf 675614717875765256) (lf 974899) (lf 974899)) (lf 12482723847))) (node (node (node (lf 9740205138888510980100) (lf 1117002667811340360) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103365704237220) (lf 8486340038001930223660) (lf 103365704237220) (lf 103365704237220)) (node (lf 1504253957890457670) (lf 1008926170412744794) (lf 1504253957890457670) (lf 1504253957890457670)) (node (lf 3318163) (lf 84672461881366) (lf 3318163) (lf 3318163))) (node (node (lf 46732801155093) (lf 774702705905336344) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505339063) (lf 8265096207105371308084) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066955) (lf 137998642249748) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522869) (lf 12349374500) (lf 3522869) (lf 3522869))) (node (node (lf 10404224882845061103626) (lf 11543593004) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 96111964126363120197550110) (lf 9371810782835944980538) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 55531981545509) (lf 2007088) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506547) (lf 14899019870) (lf 3506547) (lf 3506547))) (node (node (lf 125906229436579) (lf 119860458373196) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311429) (lf 954873079279550536) (lf 125907840311429) (lf 125907840311429)) (node (lf 2056371) (lf 7231979435594699227144) (lf 2056371) (lf 2056371)) (lf 15301640199)))) (node (node (node (node (lf 1204357) (lf 837768490630152203) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 139652339056726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118210990497987) (lf 9372062992111659581512) (lf 118210990497987) (lf 118210990497987)) (node (lf 17114800375) (lf 7305676342096147333132) (lf 17114800375) (lf 17114800375))) (node (node (lf 112159850864772) (lf 1026938369496236043) (lf 112159850864772) (lf 112159850864772)) (node (lf 11215908654132681342992) (lf 7896161321232462676012) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 1103464381204840456) (lf 14295916691) (lf 14295916691)) (node (lf 3178773) (lf 108861718052886) (lf 3178773) (lf 3178773))) (node (node (lf 30238650343447) (lf 8486367048604578218008) (lf 30238650343447) (lf 30238650343447)) (node (lf 136901614297241) (lf 8412553067204515938358) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332690001951) (lf 1103486373048336416) (lf 53332690001951) (lf 53332690001951)) (node (lf 3547567) (lf 101166479114282) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293663) (lf 112162400469046) (lf 53330676293663) (lf 53330676293663)) (node (lf 175926223028256) (lf 9150611983537613340730) (lf 175926223028256) (lf 175926223028256)) (node (lf 127008828350631) (lf 1103490773510832196) (lf 127008828350631) (lf 127008828350631)) (lf 123154362793995))) (node (node (node (lf 2483134469) (lf 963870384875814966) (lf 2483134469) (lf 2483134469)) (node (lf 12349390984) (lf 15435907174) (lf 12349390984) (lf 12349390984)) (node (lf 13490512069) (lf 963886875604074580) (lf 13490512069) (lf 13490512069)) (node (lf 16712122612) (lf 828744804740546580) (lf 16712122612) (lf 16712122612))) (node (node (lf 2214731785) (lf 1117019160485757030) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 9371972904725949218860) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 16442785800) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277083) (lf 7305793443383040573466) (lf 3277083) (lf 3277083))) (node (node (lf 1253401) (lf 8412679151501408124952) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 8412670160794827784246) (lf 105016045559963) (lf 105016045559963)) (node (lf 139653010940118) (lf 1130525563267301412) (lf 139653010940118) (lf 139653010940118)) (node (lf 3408215) (lf 852016) (lf 3408215) (lf 3408215))) (node (node (lf 123158188531856) (lf 125356808634426) (lf 123158188531856) (lf 123158188531856)) (node (lf 13356277955) (lf 918839884214009920) (lf 13356277955) (lf 13356277955)) (node (lf 876645) (lf 16846143582) (lf 876645) (lf 876645)) (lf 1026904284635267079))) (node (node (node (lf 73735) (lf 1008911878707740736) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 7379517379178834346028) (lf 1417261) (lf 1417261)) (node (lf 119860459299010) (lf 9150566962934502342742) (lf 119860459299010) (lf 119860459299010)) (node (lf 1720444884563509310) (lf 9932505108) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10134659219) (lf 10201415704) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 9371810779537410097204) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951382) (lf 1130514566540247052) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244331) (lf 107762877497376) (lf 3244331) (lf 3244331))) (node (node (lf 101715631349909) (lf 98967589650476) (lf 101715631349909) (lf 101715631349909)) (node (lf 12685058221) (lf 9371972910223507357750) (lf 12685058221) (lf 12685058221)) (node (lf 7181492323) (lf 1130512369530224682) (lf 7181492323) (lf 7181492323)) (node (lf 3391845) (lf 111063425695806) (lf 3391845) (lf 3391845))) (node (node (lf 12013887651) (lf 112163608428616) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853827) (lf 1026926275271098432) (lf 117111478853827) (lf 117111478853827)) (node (lf 1666396739890462770) (lf 7231844327605877866504) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 12885426187))) (node (node (node (lf 13490004101) (lf 1026932874287022156) (lf 13490004101) (lf 13490004101)) (node (lf 1433647) (lf 7822284272944942678060) (lf 1433647) (lf 1433647)) (node (lf 15101173905) (lf 9372063002007264231514) (lf 15101173905) (lf 15101173905)) (node (lf 3383707) (lf 8191075027137100775446) (lf 3383707) (lf 3383707))) (node (node (lf 99516071190675) (lf 8412526029114077249560) (lf 99516071190675) (lf 99516071190675)) (node (lf 100617327796375) (lf 8043744285419708792884) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 1130507970141470742) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522871) (lf 111061680865316) (lf 3522871) (lf 3522871))) (node (node (lf 12483518610) (lf 102266661453876) (lf 12483518610) (lf 12483518610)) (node (lf 106115691405487) (lf 9371846811632964010042) (lf 106115691405487) (lf 106115691405487)) (node (lf 6778560549) (lf 16442523696) (lf 6778560549) (lf 6778560549)) (lf 3408249)) (node (node (lf 12148056197) (lf 13691076684) (lf 12148056197) (lf 12148056197)) (node (lf 8412634141899923931268) (lf 8265105225299742343240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224480056518695862450) (lf 107761266884616) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 868359)))) (node (node (node (node (lf 1335431) (lf 954862086109429812) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 14630600794) (lf 15503581351) (lf 15503581351)) (node (lf 963880284776317062) (lf 9371909871923351961676) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 17114783975) (lf 12349177868) (lf 17114783975) (lf 17114783975))) (node (node (lf 647185) (lf 1026940568519524363) (lf 647185) (lf 647185)) (node (lf 3959857203) (lf 954857686116761644) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 1130493675550572552) (lf 14698569923) (lf 14698569923)) (node (lf 3162391) (lf 122055857782806) (lf 3162391) (lf 3162391))) (node (node (lf 84023517438318590189256710) (lf 900803495471939608) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711622837) (lf 8412580088802280210486) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451407) (lf 1130514567882424352) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260743) (lf 111062083518506) (lf 3260743) (lf 3260743))) (node (node (lf 10625612834976808763408) (lf 125356540198966) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115557171361) (lf 1144016568390074426) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805189808295) (lf 1103503967650562116) (lf 135805189808295) (lf 135805189808295)) (lf 10201653272))) (node (node (node (lf 9463472261) (lf 1035927978913873974) (lf 9463472261) (lf 9463472261)) (node (lf 32438747488291) (lf 17046683754) (lf 32438747488291) (lf 32438747488291)) (node (lf 1663051) (lf 8412724220483030745172) (lf 1663051) (lf 1663051)) (node (lf 2089211) (lf 828750302298767380) (lf 2089211) (lf 2089211))) (node (node (lf 10805715085) (lf 98966247473176) (lf 10805715085) (lf 10805715085)) (node (lf 169328347856916) (lf 1116987273641803820) (lf 169328347856916) (lf 169328347856916)) (node (lf 47834326425623) (lf 137997836943368) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244321) (lf 10335617050) (lf 3244321) (lf 3244321))) (node (node (lf 18143619751945) (lf 9371927857734559154200) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911211163) (lf 8043744286519220420662) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556818464) (lf 138001058676774) (lf 193520556818464) (lf 193520556818464)) (node (lf 3440987) (lf 107764488405060) (lf 3440987) (lf 3440987))) (node (node (lf 2885984291) (lf 139650460008506) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 954868681233039424) (lf 13624729795) (lf 13624729795)) (node (lf 827437) (lf 138003608305758) (lf 827437) (lf 827437)) (lf 1143997877296545816))) (node (node (node (lf 1122439) (lf 1144019867529101376) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 8264961094718503436332) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980237) (lf 8486529212276024311894) (lf 13758980237) (lf 13758980237)) (node (lf 1148555360443547838) (lf 104463537258516) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10403111059) (lf 6862963498122637312024) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 8265042163909842763828) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 1103464382010146836) (lf 1794139) (lf 1794139)) (node (lf 3211569) (lf 891800694129475616) (lf 3211569) (lf 3211569))) (node (node (lf 720660063086346376) (lf 109962706092076) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356244527) (lf 9372062982216054931510) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369789603) (lf 1130525563669954602) (lf 15369789603) (lf 15369789603)) (node (lf 3391851) (lf 122058944790596) (lf 3391851) (lf 3391851))) (node (node (lf 55528894275619) (lf 123158724870216) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182403) (lf 1116998268758081600) (lf 125908377182403) (lf 125908377182403)) (node (lf 2007251) (lf 720650714149552136) (lf 2007251) (lf 2007251)) (lf 14227767307))) (node (node (node (lf 7379382255801213173892) (lf 963886877550231636) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154468903) (lf 7896107278036934131756) (lf 3154468903) (lf 3154468903)) (node (lf 1843345) (lf 1117015860944126048) (lf 1843345) (lf 1843345)) (node (lf 3260681) (lf 91269531746326) (lf 3260681) (lf 3260681))) (node (node (lf 117108257235077) (lf 8486322012608304431128) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 8265123228703135580212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853205) (lf 16845553686) (lf 14832853205) (lf 14832853205)) (node (lf 3473723) (lf 891813892429758502) (lf 3473723) (lf 3473723))) (node (node (lf 2214846491) (lf 116560312827956) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117039) (lf 9371864826031473524794) (lf 140200686117039) (lf 140200686117039)) (node (lf 134155788370084) (lf 2007224) (lf 134155788370084) (lf 134155788370084)) (lf 3506553)) (node (node (lf 125906229502117) (lf 119860995244116) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 8265123239698251857992) (lf 1630279) (lf 1630279)) (node (lf 2007221) (lf 122054918258696) (lf 2007221) (lf 2007221)) (lf 16643981323))))) (node (node (node (node (node (lf 548869) (lf 900814492534374444) (lf 548869) (lf 548869)) (node (lf 30239724199971) (lf 136353669906516) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687899719) (lf 9371954905720602493000) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121147447) (lf 82472767504396) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 1035944471588290644) (lf 1155085) (lf 1155085)) (node (lf 1433771) (lf 7822338316140471222316) (lf 1433771) (lf 1433771)) (node (lf 6107619411) (lf 1117018059967381604) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 101165136936982) (lf 3244301) (lf 3244301))) (node (node (lf 954862087250813074) (lf 8412553050711841521688) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416639157) (lf 9371954894725486215220) (lf 12416639157) (lf 12416639157)) (node (lf 1008927827197329612) (lf 16845586458) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3309887) (lf 107763280150566) (lf 3309887) (lf 3309887))) (node (node (lf 4228112411) (lf 126455917625396) (lf 4228112411) (lf 4228112411)) (node (lf 1144019871287689398) (lf 963872581952913466) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 56631493189671) (lf 1130512370872401982) (lf 56631493189671) (lf 56631493189671)) (lf 3359103))) (node (node (node (lf 873787397950718084) (lf 1035926879402246196) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11208532105) (lf 15033253984) (lf 11208532105) (lf 11208532105)) (node (lf 1646665) (lf 9150611993433217990732) (lf 1646665) (lf 1646665)) (node (lf 16577650871) (lf 7453376395475658784780) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433745) (lf 1035951068658057312) (lf 1433745) (lf 1433745)) (node (lf 12550840499) (lf 8265123224305089069100) (lf 12550840499) (lf 12550840499)) (node (lf 1531270608053633044) (lf 138001058430984) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326231) (lf 91269800181786) (lf 3326231) (lf 3326231))) (node (node (lf 118209782161559) (lf 8265060162915189489688) (lf 118209782161559) (lf 118209782161559)) (node (lf 1531963) (lf 900819988146356278) (lf 1531963) (lf 1531963)) (node (lf 123710025195735) (lf 137999447556128) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359055) (lf 122058139484208) (lf 3359055) (lf 3359055))) (node (node (lf 106113677861009) (lf 105565599039546) (lf 106113677861009) (lf 106113677861009)) (node (lf 1597507) (lf 8043681241621995257920) (lf 1597507) (lf 1597507)) (node (lf 66527500738633) (lf 1130525565549002822) (lf 66527500738633) (lf 66527500738633)) (lf 864774700399067160))) (node (node (node (lf 11074117765) (lf 963872583899070522) (lf 11074117765) (lf 11074117765)) (node (lf 102816082665643) (lf 7896017206044386557996) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979639883) (lf 9150611997831264501844) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007261) (lf 828752501322055700) (lf 2007261) (lf 2007261))) (node (node (lf 1204243) (lf 112160387203096) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 8412535051706494795828) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631495) (lf 1130494775330652172) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162407) (lf 10737811488) (lf 3162407) (lf 3162407))) (node (node (lf 88520954929301) (lf 1026904285038542872) (lf 88520954929301) (lf 88520954929301)) (node (lf 9224218816401005428890) (lf 9371927874227233570870) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025212065) (lf 1103492970520854566) (lf 123710025212065) (lf 123710025212065)) (node (lf 3342687) (lf 111063023288394) (lf 3342687) (lf 3342687))) (node (node (lf 11208532131) (lf 119859653066816) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 8412697187890150195264) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17047535790) (lf 828744803935240200) (lf 17047535790) (lf 17047535790)) (lf 12080021515))) (node (node (node (lf 40133852209157) (lf 1026930675263766600) (lf 40133852209157) (lf 40133852209157)) (node (lf 95119232770189) (lf 7379535393577343860780) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 1144031961552863318) (lf 5302214727) (lf 5302214727)) (node (lf 3227907) (lf 9932963860) (lf 3227907) (lf 3227907))) (node (node (lf 7748434236364146507923) (lf 8043555118842196099096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 7896125296833490157620) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558295504352788506) (lf 16442884116) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391797) (lf 999887085186564128) (lf 3391797) (lf 3391797))) (node (node (lf 1269787) (lf 123156845821996) (lf 1269787) (lf 1269787)) (node (lf 69823350956079) (lf 8412580091001303466042) (lf 69823350956079) (lf 69823350956079)) (node (lf 7047258211) (lf 134703462531120) (lf 7047258211) (lf 7047258211)) (node (lf 3359091) (lf 13288407110) (lf 3359091) (lf 3359091))) (node (node (lf 12148056227) (lf 139651399532616) (lf 12148056227) (lf 12148056227)) (node (lf 125907571875973) (lf 8043735289215570313288) (lf 125907571875973) (lf 125907571875973)) (node (lf 2023603) (lf 12349145096) (lf 2023603) (lf 2023603)) (lf 14630469643)))) (node (node (node (node (lf 548899) (lf 1035922481355735084) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 125358687682646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 1035937872572366920) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798679) (lf 90169349013516) (lf 7986798679) (lf 7986798679))) (node (node (lf 112711552868493) (lf 981902375571374166) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605713) (lf 918828889097732140) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430150867) (lf 1144050653250650218) (lf 14430150867) (lf 14430150867)) (node (lf 3244303) (lf 855766399552307222) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 7822284261949826400280) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 1144013269855191092) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825498701915) (lf 1130496975696117792) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440961) (lf 11140923430) (lf 3440961) (lf 3440961))) (node (node (lf 6375858207) (lf 102266795671606) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 8412724206189379584058) (lf 1581121) (lf 1581121)) (node (lf 108203214755541699262988326) (lf 1103503967247908926) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3506559))) (node (node (node (lf 2483101701) (lf 864791193073483830) (lf 2483101701) (lf 2483101701)) (node (lf 12349391012) (lf 15301689444) (lf 12349391012) (lf 12349391012)) (node (lf 57729259970569) (lf 8043744303011894837332) (lf 57729259970569) (lf 57729259970569)) (node (lf 206716307161192) (lf 909804097522712588) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1140957193) (lf 1035953267681312868) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 9371954890327439704108) (lf 12282388643) (lf 12282388643)) (node (lf 1098999269653364932) (lf 1103490769484300296) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162395) (lf 12349292570) (lf 3162395) (lf 3162395))) (node (node (lf 7896026202252887867526) (lf 954846691000483864) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1414164371814563866) (lf 918834386655871030) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123160269373654) (lf 138001058660388) (lf 123160269373654) (lf 123160269373654)) (node (lf 3490133) (lf 13288128560) (lf 3490133) (lf 3490133))) (node (node (lf 105563922038928) (lf 117660227125306) (lf 105563922038928) (lf 105563922038928)) (node (lf 5570617411) (lf 9150485886046581620800) (lf 5570617411) (lf 5570617411)) (node (lf 7181459499) (lf 1130525565817438282) (lf 7181459499) (lf 7181459499)) (lf 963853892201398296))) (node (node (node (lf 13221798021) (lf 954868683179196480) (lf 13221798021) (lf 13221798021)) (node (lf 102266259734699) (lf 810742498040643628) (lf 102266259734699) (lf 102266259734699)) (node (lf 119860459299010) (lf 1144030862041235540) (lf 119860459299010) (lf 119860459299010)) (node (lf 2089087) (lf 828755799856988180) (lf 2089087) (lf 2089087))) (node (node (lf 3422740499) (lf 123155503644696) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424759956) (lf 7896071253637961613364) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 1130507969470382092) (lf 135804116066455) (lf 135804116066455)) (node (lf 3309863) (lf 101165808025632) (lf 3309863) (lf 3309863))) (node (node (lf 101715631349911) (lf 1116976278525526040) (lf 101715631349911) (lf 101715631349911)) (node (lf 12685107373) (lf 8486529194683838267446) (lf 12685107373) (lf 12685107373)) (node (lf 1859683) (lf 1130525563401519142) (lf 1859683) (lf 1859683)) (node (lf 3490145) (lf 107764890763326) (lf 3490145) (lf 3490145))) (node (node (lf 11476983971) (lf 12885770304) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 8486511185782886891584) (lf 55530505183301) (lf 55530505183301)) (node (lf 811091) (lf 84671522357256) (lf 811091) (lf 811091)) (lf 12483354682))) (node (node (node (lf 9740205143287027277830) (lf 1144024265575612488) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 95119165653132) (lf 837764095804915756) (lf 95119165653132) (lf 95119165653132)) (node (lf 15101173961) (lf 9150593986731289870426) (lf 15101173961) (lf 15101173961)) (node (lf 3449251) (lf 8191048005539336503318) (lf 3449251) (lf 3449251))) (node (node (lf 46732801122309) (lf 9150359763266782461976) (lf 46732801122309) (lf 46732801122309)) (node (lf 101717107859607) (lf 8412670159695316156468) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 1130488178931875862) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359031) (lf 101166076461092) (lf 3359031) (lf 3359031))) (node (node (lf 10404368998033136959498) (lf 136350985551916) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 96114251527134608856825886) (lf 8265042167208377647162) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7047258181) (lf 2056240) (lf 7047258181) (lf 7047258181)) (lf 3539315)) (node (node (lf 12148121765) (lf 123158993305676) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182341) (lf 9150539933640156676168) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859795) (lf 7305766411889671651336) (lf 1859795) (lf 1859795)) (lf 15301927012)))) (node (node (node (node (lf 1335429) (lf 864790093561856052) (lf 1335429) (lf 1335429)) (node (lf 12282290339) (lf 123159932829786) (lf 12282290339) (lf 12282290339)) (node (lf 127007083520195) (lf 8412670172889455689804) (lf 127007083520195) (lf 127007083520195)) (node (lf 16712130791) (lf 93467883945996) (lf 16712130791) (lf 16712130791))) (node (node (lf 918828891648401540) (lf 1035945571099918422) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1369129474381430800) (lf 8265096202707324796972) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698602707) (lf 1130485978969063432) (lf 14698602707) (lf 14698602707)) (node (lf 3195157) (lf 8191246163922941165590) (lf 3195157) (lf 3195157))) (node (node (lf 47832447000599) (lf 864774698452910104) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526453) (lf 837769593363054646) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701903) (lf 1130507970812559392) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162439) (lf 104465013653546) (lf 3162439) (lf 3162439))) (node (node (lf 35736342700049) (lf 116560447045686) (lf 35736342700049) (lf 35736342700049)) (node (lf 175926222913568) (lf 9371972912422530613306) (lf 175926222913568) (lf 175926222913568)) (node (lf 16577781959) (lf 1130512371275055172) (lf 16577781959) (lf 16577781959)) (lf 136348502523915))) (node (node (node (lf 4630618117) (lf 981884783385329718) (lf 4630618117) (lf 4630618117)) (node (lf 12349374600) (lf 136354877866086) (lf 12349374600) (lf 12349374600)) (node (lf 13490512009) (lf 9371909876321398472788) (lf 13490512009) (lf 13490512009)) (node (lf 136905708437688) (lf 82473304375316) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3288473609) (lf 1144040758250029158) (lf 3288473609) (lf 3288473609)) (node (lf 6863008549520194945170) (lf 1035922479409578028) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098999269653250196) (lf 16845438984) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3293467) (lf 108861986488346) (lf 3293467) (lf 3293467))) (node (node (lf 18143619768341) (lf 963853890255241240) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916399583387) (lf 8486457137089800208438) (lf 103916399583387) (lf 103916399583387)) (node (lf 139652943790294) (lf 1130496976098770982) (lf 139652943790294) (lf 139652943790294)) (node (lf 3424599) (lf 891817192172601406) (lf 3424599) (lf 3424599))) (node (node (lf 1008911880453030032) (lf 126456320278586) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13624713411) (lf 7896161332227578953792) (lf 13624713411) (lf 13624713411)) (node (lf 876621) (lf 2007144) (lf 876621) (lf 876621)) (lf 1026904286984699928))) (node (node (node (lf 188423) (lf 1026926277217255488) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 7527091331768779194412) (lf 26941055131685) (lf 26941055131685)) (node (lf 14631395522) (lf 8412724221582542372950) (lf 14631395522) (lf 14631395522)) (node (lf 17114783967) (lf 882806691967041556) (lf 17114783967) (lf 17114783967))) (node (node (lf 10403094675) (lf 136349643374616) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 7527172400960118521908) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 16442818572) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260715) (lf 882793494874718240) (lf 3260715) (lf 3260715))) (node (node (lf 101715094446217) (lf 100067101294636) (lf 101715094446217) (lf 101715094446217)) (node (lf 864795044787683500) (lf 9371981917422762115126) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 6913024067) (lf 1130514568553513002) (lf 6913024067) (lf 6913024067)) (node (lf 3457383) (lf 122058542137406) (lf 3457383) (lf 3457383))) (node (node (lf 15235113123) (lf 116561655005256) (lf 15235113123) (lf 15235113123)) (node (lf 125907571876035) (lf 9150611986836148224064) (lf 125907571876035) (lf 125907571876035)) (node (lf 2023669) (lf 7305631303900850290696) (lf 2023669) (lf 2023669)) (lf 13422878792))) (node (node (node (lf 10268844169) (lf 1026932871938015243) (lf 10268844169) (lf 10268844169)) (node (lf 3288719403) (lf 8412580083304722071596) (lf 3288719403) (lf 3288719403)) (node (lf 1679505) (lf 8486529217773582450784) (lf 1679505) (lf 1679505)) (node (lf 3178761) (lf 720658410730946582) (lf 3178761) (lf 3178761))) (node (node (lf 117108257235091) (lf 6863008534118911098904) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642742935) (lf 8265105214304626065460) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029609626) (lf 1103490770423824406) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359035) (lf 122056797306916) (lf 3359035) (lf 3359035))) (node (node (lf 14631002258) (lf 105565196386356) (lf 14631002258) (lf 14631002258)) (node (lf 140200686117051) (lf 8043699252721969889338) (lf 140200686117051) (lf 140200686117051)) (node (lf 13134550210374361710628) (lf 16845176880) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3424633)) (node (node (lf 15369412773) (lf 136353133035596) (lf 15369412773) (lf 15369412773)) (node (lf 8412670170696942895236) (lf 8412679177889687191624) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2040053) (lf 108860778528776) (lf 2040053) (lf 2040053)) (lf 1106026)))) (node (node (node (node (lf 1597575) (lf 963869285364187188) (lf 1597575) (lf 1597575)) (node (lf 15503646887) (lf 136354072559706) (lf 15503646887) (lf 15503646887)) (node (lf 1035937878814244998) (lf 1008918473831350348) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17114783959) (lf 101164465848332) (lf 17114783959) (lf 17114783959))) (node (node (lf 647199) (lf 1035947770123173978) (lf 647199) (lf 647199)) (node (lf 3557187619) (lf 8043744281021662281772) (lf 3557187619) (lf 3557187619)) (node (lf 14698569875) (lf 1103473177297993736) (lf 14698569875) (lf 14698569875)) (node (lf 3211543) (lf 10067181590) (lf 3211543) (lf 3211543))) (node (node (lf 84023517546408279848181766) (lf 9150485864056349065240) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953526425) (lf 8486367065097252634678) (lf 12953526425) (lf 12953526425)) (node (lf 69825364418639) (lf 16442982432) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293511) (lf 909820590197129258) (lf 3293511) (lf 3293511))) (node (node (lf 10625756950164884619280) (lf 126456051843126) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 106115624304824) (lf 9372062984415078187066) (lf 106115624304824) (lf 106115624304824)) (node (lf 1108012517094375590) (lf 1130525565414785092) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 10200743947))) (node (node (node (lf 10000343173) (lf 1116992772206690358) (lf 10000343173) (lf 10000343173)) (node (lf 58827831861283) (lf 139654620758136) (lf 58827831861283) (lf 58827831861283)) (node (lf 50033081294923) (lf 1008922871877861460) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056411) (lf 87970862596116) (lf 2056411) (lf 2056411))) (node (node (lf 1187981) (lf 100065759117336) (lf 1187981) (lf 1187981)) (node (lf 1387137825643986964) (lf 1144008871808679980) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 1103464381473275916) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277089) (lf 90170691190816) (lf 3277089) (lf 3277089))) (node (node (lf 1261025489527685140) (lf 8412724187497681911832) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 102816351084699) (lf 8412679167994082541622) (lf 102816351084699) (lf 102816351084699)) (node (lf 193520556818464) (lf 1130507971215212582) (lf 193520556818464) (lf 193520556818464)) (node (lf 3473755) (lf 13289062470) (lf 3473755) (lf 3473755))) (node (node (lf 6644080675) (lf 109964048269376) (lf 6644080675) (lf 6644080675)) (node (lf 14161600707) (lf 9150539929242110165056) (lf 14161600707) (lf 14161600707)) (node (lf 630829) (lf 76974940848136) (lf 630829) (lf 630829)) (lf 11543085063))) (node (node (node (lf 1237127) (lf 918844284206678088) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 8412535047308448284716) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832738501) (lf 9150611998930776129622) (lf 14832738501) (lf 14832738501)) (node (lf 3162371) (lf 107762072190996) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 7379472332187444281368) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 8412616116499787612212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 1103473178103300116) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244337) (lf 111061412429856) (lf 3244337) (lf 3244337))) (node (node (lf 828750302635278484) (lf 112161729380396) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 69823350956091) (lf 7379562422871689527354) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007363) (lf 138000118644778) (lf 15504007363) (lf 15504007363)) (node (lf 3441003) (lf 13154189380) (lf 3441003) (lf 3441003))) (node (node (lf 10773348927599370608674) (lf 125357748158536) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 117111747322053) (lf 1144019866924957760) (lf 117111747322053) (lf 117111747322053)) (node (lf 2007219) (lf 90169080578056) (lf 2007219) (lf 2007219)) (lf 14362402902))) (node (node (node (lf 106507) (lf 1008922873824018516) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 8412616112101741101100) (lf 4228243499) (lf 4228243499)) (node (lf 123158994157712) (lf 1144037459111002208) (lf 123158994157712) (lf 123158994157712)) (node (lf 3293449) (lf 93468555034646) (lf 3293449) (lf 3293449))) (node (node (lf 117110136316053) (lf 819738702179123224) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076626847213796245654) (lf 8412697181293080428596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853197) (lf 1130525562327777302) (lf 14832853197) (lf 14832853197)) (node (lf 3522875) (lf 12349390886) (lf 3522875) (lf 3522875))) (node (node (lf 2214846487) (lf 117659824472116) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309487) (lf 8265096210403906191418) (lf 105015911309487) (lf 105015911309487)) (node (lf 1099004218327990436) (lf 2056376) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3539321)) (node (node (lf 125905692565637) (lf 123159530176596) (lf 125905692565637) (lf 125905692565637)) (node (lf 43435608825923) (lf 9371927884122838220872) (lf 43435608825923) (lf 43435608825923)) (node (lf 2023543) (lf 9127657480) (lf 2023543) (lf 2023543)) (lf 17046757502))))))
set_option maxRecDepth 524288 in
private def p28720 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x434612286d50da61dc43c186cb0dba433e8178365052d433630585130ca9432e14e82baa193072412850c7851a0e32363d02f0cc3198436350bd885e00c403650aba1560e9284bc2a306d60cb2814c29d065a1bdc3c487730c5d409e06090269f2b3e5464c501d8c7e18f47c64d3d8c7a1904146838d206242f480e828d205219142f685e10c7a190416b82ff07120e3c1d28d3d046a08bc060814d0082425a69ed0811a7a02b405550c58bd2178431e90c38b3e171a840c27704f234da69ed08105221b7c3b886cb20e640bc69e5073a10234dc6aa82130b0a357a80ec28d0c7a1904810838d043e407282dc0571aba3554839818d20b5351623584691a89430631e864105d60e3285fc0bb20c142ee02f90baa17b0a34855c63d0c8242aa85dc2eb025542be14e90ae9a57028c82486d2998734ac6618cc8a17318fc6ab8fbb1aa942de3b886ca9a57097c12c8d2aa16b1af433dc7710cf5427e02c909e9a8b35247dd8d44a167015c0519067024142c6051868b0cc3198436d8296a15f0aec7f3832ca15b1e2437b50ab87120c2c1c650a9817202dc64d50a786220e1a852d00b0c5d42868508684a1471b4c850d06b0525330e12b8cc282a700fc0a9509f805a01a284ed00d0c5d4266320863d0bda178482282ff0719410e3c18684a0570b5c8174669817e410a332c0852132016483c8d5d0c8218f40c48665014640ac347838f0cd20e1c36582d70425426602f80ad017202dc0598d0f194642646644665a0f2357426f8189010a016412a8665014602b405b80b3194641846644665810a0164346868f0cca19a435886cb041e002c0b7509b8f061b4a84cc14d007a425e21b807ca0cb4194365509580b241fa849c0bf012542460be80a30116423e34587810d054236059825f0525418601e80928cdb1b1c36786610cda19dc38f9060a1171a3c051508981461a2c34786610cd219dc38d9061a0c201b2843c7710e35421636787450e3d420e6848292a103016402d8d44a0ff0704107507d8c7e40da83dc3ad097e104a83cc63f0c7a133429b50779ad63eec6b4507581461a2c33086db052541ce06380cd20463402838c0690006046a837c089052241b6342906b8f061b72834d06701451a863b886a0a0cf1a84832c7710d1d342633686e299df418c684818d19dd418e0c2818919fd4186003840ea0bf02040418d00a0bb1e0434e505b897e048282cc7630d6940e681c86c6a0af061408d505585120bfa829c7810d8d41463c186b0a09f1914320827104e60a14826c1c904a51c5e3c08716a0971ac4824c7830d19411e35c819ea04f1914320863d204d40a62f685e100be018417f9028a08b190431e839b0711410e0238092a0830354095503f8d461d8c366503d823601a481dc69d20731e0433b46978f061a5a818c641206140de22e8452a06b19b4367475d8f0a1d72819c6cf014619b43495031850a093a817c1c1041940b6320863f02f140ae14880a30db61e0434550298c8218f4054838ca04f029c1d28388a04b3df431650238c8218fc0bd4f818c023e02810c6410c7a407e1468388a03b18f41bc85c68deb17ec1ef8505095d19ce33986f49fcf3f9c37b41d383a2074c2fa501b894a406639786310ce319c43be47878c02403c33ac6750f0d405e03b8162a02b049c17f50138c06169431650118e5e0a7433886eb0579403e30086549fbf3f7c37b500d857a402e3ba86e78f0a1b9a804c7750c6140062fe90008ceb19d43b98630a00f03140da500589061292801c60f080e1302800c2a5059d3ffe30d8fdc9ffb19c43a7853c8c73186c2fb830f0c7118de2fb86369ff7189c7ee4ff98ba60af27fbc6010c613fd629e84830e9a3fce39584a48e231d3c338871107293fc630686549fdf06641ca470b8cea1c2c1ca4fed872a0b847f5c70b0ddf1e243774fe98f0e3f9e3c486e49fcb0a6c15e4fe389fe19327f0c11705c11dae3b585d48e571de439546ab8ce21aaa7efc7890ee53f762fb86348cdf19bc37982e08e671e2439943458c820d0c1a282b304991ba63bc86e89fb7008401185629fb3075c7ebc28704993f56309811709853f4e142824a9fa30a0c1264fcf8a763f363bb87790e993f2e2fc857a9f9318341b282de9f8f120c2514fc5802a008c1f94fc386860d1c0e48fc1850a09327dfc1c904ca092a263c4cd098e039a7dec2c501b2040a7ddc3bd08ad3ee62fe831706a20b327dbc005000209e410782931f6b1b1c3c086da868f19041a347018f021c027d9c63d083f0d4c326441d80c6107c311841c82a70174060815300f93ec638e8faf8ec61a8a7d6c34d054e0b320e5c1cb039a17d2269c62309a63eae031841e9f53018c20e4fa78596040a7d2c0c1029a06ba7d1c5e30bde135229fc50f0a7d3e8626e863d1f1a3e527cfc0a5036918ee2fb863a9f3b17dc30a86389f3718f43208b9c89b313642f284d29f33152c3264f978a8a19327caccb309be32e27c9c5fd03ee16027c8c4d509a6188c7c74f89876e3e227c7c063086a0ed420f4f8d8a9214ca7c5c05d018610e403e4f8988b6113a7c3c20103da009a7c2c1cf04951d563c287549f07140c3264f818c5e3dfe3298f7d8ee63dee3c487869ef318143184f778c0e18c27bac493092a009a7b9c2a306b60caa7b8c1cf0506088a7b7c50b090e1382218c4070861) (ReplayFast.packedGroup 6 0x18f429b84b91b3e35345be86e31b4641e467c4d9f8c7a0a2c2e3901d20e12df631f81690c7a14cc67f827f0102061c02a80a30d1e1dc4365868d0f061b4c19483590c8a19046a681c1048a110c7c6847307422df45b08365205d366602a91268dc7061c04086e2800f001c036400d801a366414586609b330a2c6cc400d99fe09fc040818700aa028c34787710d9600346a4907f0b0a36c2006ccff04fe02040c3805501461a3c3b8871b0d1a1e0c36986b102d218fc31e800d0a6e12e4206842d1b71366667f827f0102061c02a80a30d1e1dc438d868d0f061b4c3588169001a015431f863d0a6e12e420985830b8d365e8768d5a99ff2dd46ad46cf85ba1b3a667c27b050234ea5bac28702d51b8e06682dd2165096e015808c82d3020402a863f02d2096c3718fbb2256115c6d38d5d076e367c018842b20fa3364057823d04ea0a2c6b98d4f04b20704120806d0cf61b52371c25b02d2020402a8daf0dc609d4145828d050e35cc6a78d911aba02dc0e0818716ea369c667844721a23e6a667c05501462f2c34585830f023e3c33b8d9f217a36f25bac467179616146de46e384b636bc0b4808100ca18f43208d7302d636f46ae86e3030e418c6c890c1071a2dbe17b82348dc709dc05b863d0b8e160c02a86851b4e11246a781c120fe2f2c36584470ee21b541224685816e119c844425b8d0a137c0c48169010218fc12d8fbb08a6116c239847116de1b446cb842f1b511b46216842b1b41096e143828b04ea01546ab8d6b1a9202dc0e085c31b621a4c6d18f8f1b3200c4217806d0cee1e04368825b04811a4e05b846b0b0a4222342c4df0312020402a863d0c821a142e3858302d608f46c48d571ad60e2405b8277071e0a5c36f86e30ee21d14365869320fe028c6a4846b0892368a11ec63f04792dbe31e864116ea143c5b7468589be18fc330823d88ae007c11e466182d61984055806100c643120b5c64104a600740b546619ad6355c1ac86450c82031405f8d1d07420e9e66a8271049f0964889423d8c7e42e4229416b8c8a1904127416982d608f40b4866101520a341d38d908cc333fc31e86410cc236441c6838905ae0e3c8758d25208a3602330c64106520e9c6ae801d04a505a60b4808100aa19843428275051a0a1c6678d532066358c057802b04b2423c04446858c7e1a14229845708ee007c05546858c7a171c2c1866109be08f40b581690102190488f8d891ad636c41c68389016e0b5c1c790eb1a3a426487684491aae368c13b846b2111198626f863f0c820ca4848801d003e02a41299108847b017c11e83a71b220a348608d80874f19143208329225a357211ec05f00aa18fc31e864109be424411e911d051a0e341c482d705ee0e3c89985c71f76160c6a48d6b016e09e4330423d80be424426f816b02d2020402a863f07fa11ac8979133199e3624057802b08a6115c22c83a701161a1c34287710f06199c3468011047a028a899c5e90bc218f4320828d071a171c898c2f70b3d44be02f863f224a355c6a98453051a42e623b80aaa12319143208329212242e4896c287049f093c12981c9015602fc139512b8c820a1c1298025225318fc22b51278b062f2a848c32909be05a404080550c7e0ff42359091018a44946ab912108a602bc01580ab08b2022c13a908ea12311ac1fe84df0102015431f91251aae343c8908453016a00ac22c909104f63542892c5e90bc218f487690c3850e430a891c28704a544562248d68999f364466784df222944866ae8cc909be41f46ab511f99fe137c67c511d8c7e361c6c88fbb09be362285cd0b909be357288dc0a30d161e0433b806ca233015409d811ca213115c6ab44498c7a4422006c27f06520034007817108920912844c42d00aa4222875c13b21d5445e34580a2a22b41f46c45113872229961948a64a20f442c13d8d52a06718fc234846b1b123eec6c34bcba066083a3c2d1070145198633082128ed31e143b485d4968f18fc31e8641168e0d6c1b28b8c963718fc31e864116362f2c1b58b62a21f0154887436d86520db2888c67b0dbd01be02a806ea21f00bc034510d827602d413c86cea21709fc13b8d62a213166c2e34d458c7e3512838d0ed0b3635546b48d1b1b0e09fc05b903d87220a5a367c05520e21d14367820d0016001481e507180aa19fc3529070a0cb41941094b478c7e18f43208b4706be2c42883c6910e0b1d8c3825105819a0614041832905ba05b487c86b38d421aca824c0110146412433146d98d2609043a286d8a177035485d47218e121c82847d08f0145440e34680a2a097028c825816ca20343a41cb50ffa16a067287ec055015e022403590fb8cf61a1a87cc0cd023543de1948240a1eb121c28584e2a1e7142c63d50f181060902690cd21014543be1af8392a1db190487346f98f0a1be2875c055016a05fc0ce811b0d421af2874c7770e1d439e0e7828304a543964c490e391aa03b45024d218ec61a4267eccfd1a4204ec65b501b890a406a338c6710e5d43867e6853ca1bf1804317473b8f0a1cea385c6a10da91bde38586f68eef1de43bb50dd8d26028a86dc7390ea21e3a394c7850e51436609b82bca1ab0a7415e4b17871e190486a8b171f35435e05e81aea1ab18f486a835b06d62f7a86ac63d16b60d7c5904b1786ca2c5a869d00b0575)) (q (ReplayFast.packedGroup 6 0x111c26f80a31a9e1a2c29987810a721ae40d1428f8c8a0e8466780810c7e18f43208059088214cc29b85390d0a02fc6ad8329038211bc351868f0d9a1ac43488b11051e344c12086d50ee21b2c106836514e208ac13646b18bda17843208467088e1ac468d46cd8c820e4437146a3801a32da237c0590882333c32283a10c7e18f429b85330a721a146ad8329017e00346528d1100ba00f434786cd0d462c440cb8d61220a33cc0a8807d045611bc136809696231904371cb69088611cc5b046cd8bda17843208467088e35a4358cb6920f20c0c58b46a3801a3294348c1c1065201640c380810dc51a3e01e805d0bda17a42f085eb0e2e1c841818129024e41e47c583c704561a8a342c059030e0204322864104e21a1419481c10d1e2df43488cc104b202cc5378241088e34aa348c3290c820e444d3424f801a190464d824f19211a3e194800d0c823294665895904ba2c446964685830e020431f8d511992343c05983910346273c4e386bf088e3482330c6910145110602c86450742333c0c380810c821104366868506522ddc34784df1a4a0e4405c8b69088e028c34687830d621b4c33082571a6a08ac6c0468f807a19141d085d90c7e17b42f485e10c821c5c3908b6306060e440a88f8b045615fc68c8d0b0d1e349a5bbc03d0bb218fc2f685e90bc219046b984df0e2e1c8418181511f1608ac6b2857f1a5a35dc347c57317111a1601e80870186017432283a1199e061c04085ed0bc235446878d5d224202e434284690e2e028c16b83030d1e05443b8807d0d9610dc83946cd8c8a19041388b7706521b345be84df1a4a093c66c4b7d8c7e19045b18a6b0722096466046cd8c7e19043668d7296ef18fc6a88d0f1aba0e4426f89c68883003431f86411946329464d8f95065211025a3c0c120c12c461158d608dc71b8c051471b8c8a09c431f86411996336426f8a6b198608ac38bc6450bda178417d839f0e411b8e34687830da6090412a90608d9b137c4d846c7817a024a351c1d9004d1a76847808c847b18fc2f0863d0bd608f234dc98f06ca269a2d8c5ed0bc20c0c006863f0c82328464b8cab1f2a2c42122c6d3001a328465581c1065216c412246618482002c0e081711a92137c6a744498ec61a6a11ec4d70a6d0036816800d1a0d05ae38b8676801b003405b8d6e801b00340b5863d0c820a341c4838d0b8e0e3c16b8661047a087c0508d9f0d3a11246a28d4e8d3b35ac2348d728cc30a345ba823d1aae11a46cf8d5c88830e445b1400d99fe05ac34e8061087e0a2c11e800d1b0e119c6c4400d847a003431f8641065219845c58441015611dc5bb469d99fe05ac04f80a100aa019431f863d0d8e1b8c8198d3f1b22361c29b871b1f1a133425c8cf519fa033488c869d0d461e043b186770d9a01a483f80310b0634a2371ccff06521904006863f13611b460d7854c8d8f1b1c67f816b001a18fc31e846708d61b8c6c88d890a663e24229846f0da2276a371c16b08d6119c0068329168e2df43714b478472191431f86411b5e41f41388cd91637096453546c782d61b1c1459115047a119c6b546c79ac605ac00686450c7e17b42f0863d0d8e35a467884691ae63e3483c83a106061c865a38b1a8d8f05ac233846b1ad62df46b9468587222c6a332c31105f505ae342863d0c820a341c685c7043e18f4342828d0c8235bc0b582770cca0e241c7808100aa367c6a78189216119966b7816b04ee18f43428641051a0e3416b8389071e112602a86c682d718f43428641051a0e3416b835900aa08f40b58d5f0cca112417b8d4d1aaa10b439046659ade1a14146816b0c7a171c2c1823d1aae19041c682d70102059c02a85e90bc234dc6cf859f210236843328cee8d0b368c04080551ade331c876910701461a343c186d30d6218f41458d850d0a171c21f85831b0e42246c946858516018400680810c7a0ca40b8800b0482096411e85c7015619842c180bf19b610fc3428cd29b0b0a2c876863d0b8e10fc2c18d552112357a694cf8f1b09331e6d1808100aa34a467f910b01461a2c3c08677198e361c69f81c11b323e3c6c290bd1b25331e040805501461a343c186d30d6235bc006863f0c7a19041948b8d02e2002c120825504b2095c663805501461a3c3b886cb0d161e0436d90ce9b47061c0be871b1b4534a66d3910b1ade0034040805501461a343c186b10da636a469f832902e2002c120825504b2095c663ccc70cd234a26d4c68f0ee21b2c34587810db60154817907f05ae161414b8b471b25369e1fe91251ab505ae142816a96230ca416e8b1099e318fc83b472187fa35746ab8cf1075a416c25f86a70e421032636cc7318da144c6294da3830e06246c84da1a0ca028a392c27d205d05a638c87830e4900360b4800d1b3f18f41468641071218fc3228f8d215500360068d8c9a2f028c833811c8e3718fc31e8d16800f028c345868f0f021dc433b871b000e103268bcf8d1a2d354e17b838c9a9b43b431f863d0a6e178432085eb1aa60e3417b84d6801b05a400680b5016e18fc31e8f8d1a2133e62dc8240801b05a40068b7d8c7e18f4299847308a500360068dac887f0a2c224400d82d233fc006863f0c7a14cc1948641087e111c2398b7a8dc7119c6d6400d801a33fc13f8081030e0154051868b0f021b6c1ac81690c7e) (ReplayFast.packedGroup 6 0x410c35d4cd380561a42208d08508211a6634c8686999f1a5c0784ccb853a0caa664c5050961331e81f821499873ebc0084cc1876a0fca65ec02507e9175637f85d4997300841014cb7823a1acc0b7444981e211240084cb385ae42ca658c5050c9932b60e5820299570ed47d54ca7851a0e12652c5490369328e6518f99036d328e02380bd194309ac0494c9d8cb6326e146838a9933008406f82cf04051ce639c8726992f03340be86870d061a2435084430d7e046c0b6819d05ae0c9c1c78384992319ec0344bcb82fa00b43484b8b817e118404b4b89876a0fda5bed0830cfd2dde06281b096eb1c4c1ca4b6d8a0606d25b2c3bb077217d25b1c06920762c425b0c27704ae06f4851824296bf1b1436a4b478e9e14ea58dc0c508fd2c5e05990a101110c0609d8b1085f30be42f383008f13084c3c1d085081d0dc60c783708f0301fc837469d80fe1a723bcc05917951dc630390288d2709e4349466d80b619b2269c4d309a91dbe04190f68edb09ec81e476b88d241ea3b3c07f21f91d963208fc2849f05fc127476382fe44623b0c17f2219096e03f825a8eb700347ca406d80aa01b2034c05500d101ae02a806a82db02040b6420d80b20832046c07f0119090e041824282df02040b74171810205c2207c05b081d022603f8088881b016c206441380b6104a208c05b0821084602c8210842b016410a421380b2084a090c0570241047602b811c823f015c08f411b80ae046a225c0850895022e03f808a8c6b17dc31a446f829e11ba3a8c7790ed51cde3bc87368de71de437946678ee2199a362c7710d891a663b886988e2b1e0488b465f8f02197a389c7150e251bfe38a86fe8ddb1c5437646ad8e2a1ab23a7c7510e9d1ce63a887388e5f1d4439747598eca1d823abc7650ead1c8e3b287228cd71e24335446d8f1211b2384c7090eb51d1e38487468e8b1d143ac47438ec61d0a35fc7630d7d198e3c186628d871e0c36145d58ede1752393c76d0ba919ae3b385d488db1c9c23640118cd60042333c6670021198e33180108cbf197c0084691816a0154348472580b21c92588c0cd00ae415a346c17d0d192a7e0258fbc8afb17e42be42d18bfa0b42169c5fd05a5088e0308222868719041a1465d8c7a1972258c5fb096113d631f84f489ef18fc27b44f98c7e13e2279c63f09e504c602f81308267017c099407d80ba01f2097c05f025d04b602f812c8b0317e42c0457f8bf215fa25bc5fb096d12ce2fd84b2895f17ec25744b58bf612d2167c5fd059d0b562fe82d4859b17f416643498c820d221a0c6410681108603184208847018c2114a71829642ea535c6171fb9210e2fe8fac900b0ef47d4478580c23dc2390c00d19711c6e0068cb28e2f00346584707801a32b2381c00d19491b8e0068ca28db3003465046d7801a326a369c00d192d1b360068c908d97003464c46b5801a32aa358c00d19791abe14680aa8257017c0a7812a8d2343fc034468f80be051c820468d8102032c0b6468b80be04aa342c0b7213d18d630c8634852b09ec05c82948bb341ac369451d830e016416e90f8852b0e4414a43718d0a42cc090851d0d4a17641b846858a3614643c28370884b018c21245d98e8a1c1a2d8c64b073d15ee2898a9e88871e04357444180fe02cc12f80350111093e06481370235091601183f8814740b405141a3801a329a051c00d0146068c64c82291a05068e051800d048a068c05190ed0c8a18fc31e8441049e08a4113826d1af63e34194863f0c8235846c084df14d6095c697424f88820ca40d180a321da0034221824f044a329a127c00d194a191431f8641193a09b4127446f80c20bbc0954443801a3e82220cd97014510fe01283f88347068c051800d048b32ac1148d78834719141d080a321da00340d18cb31a3a09148768645217e089c13641a3814619141d081a30516030c03080aa834743b4006863f0c82328c6528c9b03460ca41c8843f16d22d8c658844316c232f4238846116be10a465643a78832135a051c0a31a0d0db60218f8a8147028c6c6428f850e171a127c25714d5083e02c820e8483256c2dc89ce81472dd405141a38c8a09c40068ca3049e3292051cccf030e02040068645034632cc6a48d5700b20704194828f01462d1c136822b1af5028e6ab8d6b0c8a18fc31e864104e2335412c80b314d6090453886d30f061a34051851d1f1a36ba147cd57065235240e0800d196601746b58ccf030e0204322863f0c7a19041d08d1d072202e45b48245017600f414785330a7211e403e8135034a1afc3b186d719f10a3e31f864116c618f45b686431b5e143c2a68b64848b355c6b586450c820e9a0d1c6450c7e18f40d18f8d018a356c6b78441048a017401e836d0e2e0564147436d89be18fc31e8f8d1b690916062863f0c7a3e346678081001a32842d88f9500b2070438b8245029e1e0c364870306da40ac390436d80be0ca40c38081001a17642f4838f06da0b5c0958021002a031c0b886b50ec61b5c120825504ae025c64e8461062e15ec10144418652333c0c380810c8a18fc320827108821c6c12c80b314d6201453784df088e353c05181c10db11106006863f0c823e5458d8c90851f01f4115826d08e2025a0d1cccf030e0204322863f0c7a19041d0828f1a6e34ec6868329072202e44218b6916c6))) (q (q (ReplayFast.packedGroup 6 0x4d40db8114881f022c34c80f0800b003c002840e822b017c02e8e3c822304540889048a33f03b4254519d82763b62868c3230c7539c68688e711fb94646031805f0a6a4644299519b80c2017c02e8de11cfa04ec760519980c6017c8cbc48f09ad39c630c8e70a1a3434419080611e1a017c74e919521a202a40529197036e3b8c09d83130f460b747ab91930715465e19190d0a32b01746fe51938c2a3f72868d0d11e91464624b84d6a1a318dc8688e718c2a14d271ece351c7a370402f805d1b8f04dc6e34e3d80be38d402e8dd29c6b38f409d813d1c6938f671e81391ce1463e05281b09e83018c7a04b47968e1e3a8c6c3651fe2462e1c991898e261e428c3c6e7057921960ed8230909b21943d48199109946161a6864ca3070ddc8c0c34b074145fe3ed879ca2fb018402f8381055a0c0a8bdc03108561d9a8bcc3231f3945de031806122eb15642cf47398c1e1ce4801517380c2017c1bd82f8a2e303b4802516f8c4e3472004c279001145b613c87788cdb19b41074fed830a061c7f64feb9fd60e528b5c5ef0be607628b4c34f06850cee19d8174a2cf00f405d807ca2cb006400f80251eea12ca6a9c2891aa5458e1db844ea2c3032c0b74121830a0334090515f878a17d28aec1470259085613e8214a2b706140668137196d45666bc8632a25f0f1422842f38a56342c31e8e6921fa44bc34782f3091e17ec26884af1f1e16442fa50678696419a8abc98511a203b4500515580be01740d5815c8fb71f1407687daa2a719041a5864ca2a3180c316514f891e453631385f4a297109421d510b8c4e13522e5c5cb0b9a442a8a4c62106f619728a3c49709e60fec26d51458ab23f2a817c57d1f96013c81751438c4e13428a0c2ab01f20b4a1ebc3d707ce009a122c015048944fe1b28394a27b012404d513b83de0b5289cc3e3087544de78a8e1f04b23ca289ac7330985334e0be8cd2a2670eb4824512f891e14ac30f84d4a25b01ec0b147278e4e1cbc251512780f6106421d512583ee15f2890c7750dce435288fc2bd223b1bb43bf8630874f188c1d35119857a1bb43bf8f76a22f17ec823511586d63e02889c7750dce432a886c48509493f863098fe0a2171294884c2bd220f1bb439851058eb21bf2337c66f0f1943fe30382e10ce718c4339877e9b6b17f46da50fd8a56153287cc50f09c543de24b84f8a1e31d443c650ed86a60e92875c64b0749434630c863683af40ec08d41d583aa075c2fa50cf80b206ec32f50c5819a345a860c4ff021942f604284690e2942ee140818f211542c607d82d4a1570cf40ba50a39c3e00cc72d50a1808201f284fc3d11ebd424620a8026a113017c844508f9af23dda844c06309b142160258108a107029c0d7416d830a03340b6508199221a1a83fd0fb011141f605b8068a0f70eac33186789a2f015c68b5079830a05b4359811ca0ef013c01350738abe41c631285f4a0d30d4c04782708bb309dc14885d921e1047e0bf9069023d41be29d874b0e9a1ca43bb84a9094a10a42e5862ca0d71ba4387506786e60ab41a050659ef61942830c48320c1418e3a7878ea0c34334252872b0f19416e190863aa0af07bc16650478a021932822c501095d043624b84f4820f043400a8106a0830f24251503f8bde3f2a81ec285071540e62fb864c87f70ef47d543f187e200641fd5033817e025a817c3b707e540ae7ee90298bc615f280ec5f10afd3fce27e8491096113a628d84e89f87120c7dec72909453ec624884b4865f0d7c1974fad83fa0b4a7d0c31905a93e6e1f484b49f2b189c26d4f8d8c4e0bf27c5c3e31ee3123c2594eb38a2614f2737c29b06ca0b821dcc5ef0afa3f2c02783b907e539a62808dbd891e12c26dac3510c9936c615282d09b5f0fa42bf4dad8df61ba486a4da98c4e049c17e4da78a1213d26d1c359068536863a5853a9b3f189c09384d49b330f8c7e54d978aba009a272c50f09c91cf67f9873c9b271d2c3a687290eee12942e586309b2306642a14d899b120af26c6c55d0ab6009a6c4c5cd0c61361e24884f29b0b17e43264d81869e19326bdc5c5015535e687483949aef07dc1664d73853a0cc26b7c2871ad707241264d698df635963bb86309ac711f4055471f890a139a004c0590e3e421c81a908b0012083a6b0c4ff09f1357e02480949abb357c0c28d5c9abf357c734818d1d65357e0c58187031e39ba652c0c5194935760c481871d19103e2078d5b82d601b26abc0c50155355602b84bf0ed63ec40904d51806202dc217806c9a9f3cbc2158f2c9a9b00f404a4d49892e13ca6a2c0dd02e933560448cd5033d34fe0a5868a8d230e440c08690826704b418881329a77062c16e811a9a6f125c27d852709e534d60b2868a9a5f035c0ba4d2d876a13347d440e582ea05e407284f29a57420c3524d298cee01b2693cf99036534962c885970be934862b185f49a3b0f041df85f49a37175419547838f06083a68ccb6507e5344e24784ae9a2306ec8879039041910462f18636842310441084d0f854a0b32686c549036d342e30f852b0cb9341e02580d50596340e0a5810299ff41748234cfd80be02aa67cc6d50d42147267ac0af005601a2679c329030e05b25afc1bd04862d7c0f04cf1820a043406c82cc99df123c37a4cdb809e0fca66cc05f0d5d1c9616b872499ab) (ReplayFast.packedGroup 6 0x19dc33c84432086022c19b8e2308b60eca19bc06309120c9c19b868d1c111226054806100ba3efc11843b3827a02d4016806300be014c03486770cf241748299043011638147138e1501921d8c127827d1016425416d90bd09120ecc39c4ca1814a004c6508110993b46b4004813d016a00b464e8c910d79327629c91ad001204f4407c0b5033d202e04181c10cc5022e058808a8ef3189c181476ba11222623adc01b0d9f0cd40ba423d803e004c280823c8bc33f2c2a2c5ef0969104e282848f0969100e284806300be017400f801b0bd6178431f86d32252408c26d84bf0eb6223a1ccc2dd0ec1033e2348778811b097c04640678a421d1c353400b84f202dc21680530d9e422c09a8067210e033c209800b041242ca0b4c23b1ee5047e33886328013047c004842700c6017472c8de71e7e202c2158f3a823f0024213801f0036004c08f85030a020fcc0b4810b0636041208fc009084e029423f845f023e05a6031805d1b8639842158e5e823f002421380a508fe118c282845f08b2047c284908900be01748d280d1026a05a43ef84bf1b9610ac749416980c601746fb8ed91c5202d48db400980be00241cc842d1d3e109c08f8009001a100c2a28399085610b440791b30a1242247338f3502d21dac7cc813b1dc9203e0308f0e8733002408f84030a8a142400680631cc236941cc476b88d6014c0c684bf0f261b3e05b82790e2a345c33b800300d1151621380a508fe018402f805d00a6006c0098545085a47547338f351e1e3a7c22d8461016e09e40c68f6b1c6642f401582310cee0b2c03481350205151621380a508fe018c030805f00a6006c0098e611e5e3a547848f5b016e063413c845b08c23d8c714808508d242f401590750cee097c0348ef3026a3e9a201d1bd001301746f3811f0806109c052847f00c6018402f805d00a637946fb8dcb1bc211ac0c68dff085216146fa845b08c237e46df876b01660022201c11f00ba32d43518509239a0e663268169901e153208fc427238205a408f839908561b3c20185451eb91b3e8e08169023e0e6464e91c90a9a10b4031806100be46ec7728f0f1d3e3cd405a813b02fe1d8413c86cf05ae3d6432d91a6a39315244078f48a24344848094c9d884e10ac64e91b3a0ca366a64ec00d0c990e660b4811f23660034031806100be15142a48f3f1d2a3c2476c8da5016a04ec0bf864d1e5e09e43b086cf05ae3d4c1cc8c9c96c700ac5b151b380c63d928bec18b0d9d203e0aa801b00260b240814403803e004c256823d8a060fca08fc05d1bce05a48e09195023e45f411e411180c2044211ec06300ba37dc8e7805d084e475c6df801f00260fd46ff823d0a8a4764164854900ba3764058805f1b9605fc00d801308060954081813519aa00d40f98dde880701742a48dd92392018402e8de100c637dc2c280b100fe017c6e5817f0152007413c840304b209346f1440380a6203c83a91b30805476602e8cb50c99475e05280130129472602e8de4847b018c02f823ca35f0174381517d88e605a288ed0a51fc9419600f80130bf617e41fb480b803e004c22f84ad07e5100e201880a915718848be487fa23a43520b4d1af023e05a443f842d1156471c45348ab80c21624787487f82d2047c73888ab00ba21fc45385a51bfd21fe8e491950b8214d22c4ce711156101c2c488910c5a46a43b99065115905a68d7805d10fe05a48e7cdf5085237fa0b4c11f00ba21fc6fe91af084e007c00983f308b2017422d8df900c201746f08dff02d21614453487f823e39c445591af085610b443f91cf0c654756216842b1ebd3d6e7ad842f1ecd46be08f8e711156018c7b391af0b4a229a8e9c77523a31b9c7f251cf8eea1ca425451c588c202528e0d1c1238a473602e8dc2838b07140e1866aa35719ac3b9506f80ba017c0c8815c915319c431648a5914a16d4454411f8a72047c031805d20de37da8b6c01b002636d4081506f823e109c73880a500c201746fe8de1235611fc214858508b237d422d8df902d222d4837916d07d2221a8d5c11f2355472e2ac857ca2db16942d388aea1bb17bc2f184d68223017411840d18036004c08240cf84f2014c88190dd22da198c81a85890b0e033c068820d0cd604443b9862d0f7546e614086ce823f047c8dc91c7235d47263119198a38f109c052842b1ebe3db423f845908b605a47b551b9885a46be0318f650b8214d43119190823f471c8de8063023e46bc8dc91a51db146e605a842f084e0294031805f1d2a3d6c09d847f08b211848db8e28823f10ac2168f5f085a471c8de811f1dca46960aa918e823f39c421391bd085a029423f84611c6602bc22d8f6b08ce021422f8db700c23c3c7b6805f1d3e4694029813b2372101c08f8f590cb6193429a91910c4e469a8dcd1b91169471e8e091c5885a399a8e1c6e7058105a61d684670b06170429a8533097213740b48412a383018c73051bf8a0a36f28dec06323773cfc2168f4aa3733f3c31951b78056420404551b5827638da7cdc48f0a0a3e6a8d9c62322ed46c63008650823f0b74140811ea35f018c7b351ad80ba018c6fb51ab80ba37fa225d0e10c6505a60b4844aa18b061486251a78152469a8d4c61f2331469e1cc838aa34b017431e863f0a661c828d1c6e70575468689086329c7b04dc29e4699814a)) (q (ReplayFast.packedGroup 6 0x9541a78173067e0cf4124864d006e1f6e013876783e209ca01bc5d708b2004c02f806102160c0c22d806300c201740298c95006e1f6c0048766806f33a46708ce319be3394649818f006e0a0423580af0d393256030805f199a32fc66282dd0f911d9e030805f00ba1d9c3e48ca9193e0b7464a4f97a20a16ca7c2cf85144d30f661e85b5187d3e162da8a22960b2c0c2da8b049ed70a14855801b01553d7657785b515e13d6e1b587709e0f3fe42524eb587420e7c18f81b09d33002443585b510cd3a462898f569cd7100c8b64cd58162335264cc0d519311e060598780860302d41804d55892e367a02cc059217506360c68d549c0b17c47024cf78c0a33da046c035011934168ea8f5a9a0317ec8a74cb3819a41e2274c48709d12f2e09e8bca8edf09fc3b7476d81721db23b3c02b0ecd1a1e7348686811700cc04542f38c3e0bca36cc3651fe11b2e05f8094849f015c127425b815e096a29bc081010a3414041912b1a01100e320801d0152094c00d902320be017c02e86d30d9603340318717003e18fc22b871b08ce46bc03086d904f218f420187210a6e12e40c280a3213242a4659838c9c130a9c7044e2b85063e12713c081010635ca711c287015538562f383408ce319c47bc4e118bca3f72704c34d068138161a18349069e3f626f0c0d5002a008c1fb8d95a37e0fd26a7c0b7000935362f982fe8d2304f401686908cdb0a9c1a68342813302fc04c4005800a19b269fc65b0a6508560e082149a2f14b40864cff8096042a67bc4830989334628084b0991b183c302860b1919333e313862508411fbe01587ee994306ec140820c993b02ec6a64c97807e03540a481049923124427a4b6d8bea2d94453c561004d224630090250ca121561da8fa8839f073c7e847ef815e41fc03447b383aa094a180c185027633fc180479589de14ca367c02d20f91a0e06a82e91a7d19d60e382228b13107c0d745238aa216840b8d1ab0c5d002602f81710012148c2168e9e8a47017c02e8dca8a33141425a4489890a128a207c80b0ef90dc633a8650866f1b24106423d89de05da103c17f0172345a005c81f080e209a004c009047a002c09c805d01d2017c341400b801605c411e80090272152484482070f5e12fc2074207801203a400591550a9242240c8853902e208f409c842d01921224029840f031a11ac25f8337040e1e4c42886a70e8e18cc29085230efe1c4c1ca839706ca0d9c1af80b706e1103e0b8842d1ed9081e25f85188017002411e813902e2122400582070a1212fc84485190f5d081e0b8800b047a002409c848901d2017c02e8e710f7605741038e71084e10ac8d9800d014a11fc3268061081e117c1cd830d1e0e3d3c16e883e840f02941ce81b4801705c410386cf00ba0024074805f047a04e43d9815d0322109c052847f23aa117c3f787950c5610b4006848900c2007c0098f0f1ed6119c1d691c7114e101c2c4860307ee18b46c28f350efe0e74005871310aa062c1ca46cf8a1212fc8448890840f109c052847f08b205c411e8009027210b4074806100a618cc3be874f23aa3c3c3f786cf1ed638cc23383ad040e150a343c05f00c61a1c26c480b8e9e150a3b1cccf0d3d1a1e7f991a90a6514661918898847b08f402e800901d2017c28c868382ba1e7228cc05d00c2378424481710a321a0c1cd8df1231e0b7418687c88d0702940b881b50a3301742a490891bfa12fc3ef423d80ba122400480a5026a04dc6ec823d035e03a48c7854b096e146211ec05d001204dc6ec8135014a06c421380090912017409b8dd9196a1a8c11e8683073a1932341c05d001204d409b8dd9014a06ba333c2dd1069081e019807f019205fc04580b10d0e1a0c35086670e2a081c08d448980ba46f46f34337831a12fc08e417180c63cfc0318f2f02e20cdc00491ad0eb603a421387ef027202dc031806100a63c242448f6304f21a141cd8677194a1d8c7b247ef803e004c22d8f891fe60fca3b1c18d21791d6e031805f1d291b3e0528013238905c619b91ad02e2002228cc1ab062e45fa0b8c0631b4a05c41cd839d00c6017438b80a51f3206c409a8d4f091302dc031806100be3a547848f53070b09e48be417180c6017438b80a900c2017c0298d4f016e369474a8f090272032434282790cee41742218d3b1ea63e7c7cc85490eb63d9475b818901022c4438a811d05ae14641c2832702e1103e0528b6c866f0cdc0318ed88767062c8dc433780c6017c00d833702fe05f40c08e6b1d121b3c19b817f00be018c0c18e9719ee46b4004805d0e2e3e5c02f8063027a02d40168427014a11fc22c8e99085e3a4403484610cf23814821808a866f46b4004813d016a00b421380a500c6006c64e847f08b20cdc1d98763081e122427f845f02ee1fbc217880b0d0e022c715480b827a02d40168c908fdf02a4031805f1c463a4475a808b0192325c3438f4d0d4234ea207c42700c6017c2fc906519ee365466880c9081e0f443f74763814a109c23f806308c63694244c06300ba1c5c32643b380c6018478443379942109c0528c9d08fe11648d68009027a02d40168063066e10bc1d98e2a866f328421380a5193a11fc22c91ad001204f405a802d00c6018419b8e110767420404543379942109c0528c9d08fe11648d68009027a02d4016806300d2) (ReplayFast.packedGroup 6 0x47be3a791f0a3db25742dc89e284c347b401b91ef04c228ec2dc896e84c31804318877f0e261df43a787750dce172c07691f30b72289c46a91f1142235544d08365238e09841c951f38c0218c43be874f0ee63dec2e580ed12ce22ec8f889631aaa3f9c4ab51f18a2614ea8f7c9710b7228f28f6c03723d725548f4c5b91311479e31282fe961f076c2be4a5194a216e458751e5892e450a8f1d1d923bf16d48ef51d9a3b228ba8eec03723ba47868ef8a2ea20344047bb51df8b7a25b28eec03723b716d48ecc5b912d12bc68849170949f2bc452785bd1615475e39886ad027d2bc62da85b91495291652285b915e1475650291d38b7225828e7c047013547362dc91c98b6e257a8e3c29b05752a368db8037151a2a3a8afc3c322bd2a368db8a8c952316dc2dc8a90951b00dc5464a438b7216dc52151c58b6a16e454c4c25951a2a3a558c34b055a0dcc1a14a8f956216f42dd8a8e95632ac42df8c24a38316fc4fa4c2b957a16fc6154a8d8b6e16d42dc8a8c95d7293c2df8aeaa2fb011c04a49e9940a16dc4f44d738b4245422e5c5cb1ae500de1a78037220a45f28c7d1a5190d40be8c78a2e984f16dc2da8c2692f716dc4bd41ff878a158a01bc03722fa0924228801f00460f1481783d71f9616041e281ff004d46f611b91bb993a09ca8dbcf9708a146ce24f817309e946be14d911ea35b0e04310865c9ff33fe425351ab8b6e28ba60bcc170b6e31124f8d1a713e13fd62898ff4a2fb00dc8be91a78b6a463a8d2c5bb1855463e2dd89f4a2fb00dc4f8c9f1145d45b61de8450a2ab16d44f8c5b713e1453e2db85b515d12dd65ba8790a20b07cc1364e159c2a1972861c5b518f100de01b90c2a2030a6c86950c3869e117413850bd81221d9a85dc50508b612bc249849108ad42ce31e861f0be942ae86a82bd05362c52854c22f04620c7c03e509f86a609ca670cce10c61402e8058632a0fb141483e50998bf636063208d80a12b146c62c4fcd8a7a3f343164c518a263142843c6011ac9420618582f8a0ff0d6c847507d87d212ba83cc00910d941961b2908e90d700244354da18e76368215fc29b057d417e24c8026a0bb4404318501b81da406a829c5b518913f9e30683650ca53e5631184d082e3155430181709897435480590de806f312c01b8f949f7f115c7cbc3c5076e3f2a7cac28704a6009422b4f6b8bde178c2684f5d87c24512783c0dd02ed35ce31887750dce1ca47834d69a1a618ca68dc5b5161930be2878513185d33a607688d899c3470c3ba4ccd893617d2662c49b02523e52654c0ed1185312e01b8457003e091c85c48a58b6a272a2eac5b5179910f66b98fe7219500de01b88a509fe13d42f785e5021a312c21e85d4989b15542d945d5a1ce11342388fa9218510f645284ff09ea17bc2f285dd0902043431f843d189a08e42e0864d0cba09941ac857d0b6a32a44da85d5145932a65c28c5d199615547cb45d5853a332c2aa860f0ba9313631f84ff09ea17742f7864d04ca15f47df4c4b806e229427f84f5021a31344c485ef0bca177424084ff0c7e19341a98265139e1134625845b0afd312e8738c4b08e2324e7d4859e989708e45088c4b13720d7c51e4c4d931217bc2f285dd090213fc31f82390c9a197413283590b8215f45088c4b937228bc51a829d0c1e154468d4c4387c215fa452c4ff09ea177431f8d808fb7474c7bb44f187da07fc2bf403788e600dc27f863f0fb613c42fc864d04ca116c2c044f189e2229411c8167160a289c2da8b8f18f631e46b98c018c0235a2452c167198a3dac58284f10cba188430e8ccd08e2289c2da88a518f230042d28c76914b16d45c78c791692324c5e644f1998a3dac65f863f09e233a430b828e8fb713fc31f834f0c9a09240b9834f006e117422688a50fb52fb607688ce914b17e445248918b0a22425f5c009103121860f985808faf07cc2be441d80121f5a19fc00910c100de22e84f102ce13fc226863f006e33147b5845b067e11c467085d70bc61074326835304ca15fc8298f5d1eb631345f58c4b0c4a2fb42da8c49186632a45c04beb8c46189c5f685b51892310c5c08b35188e417c5f54c4d8b8218845f685b518862e0459a8c4717d616946494bed970631146268bed1672169c6495053997e186430b8c4b9eb6312c7d3c5b51401312e5c18c4f17da312c61a835f080e3d4a7adcbbb0ee316d45de433f806e331422d8f6b08ba059c27f844d0c7e11c47d385d70bc61074326835304ca15fc7e8905d067e3ad43b89053136a283c6548a328ee317fc2e08771136a28c45078a2f145a0a7431884830aaa46aa3b8c5b51476278c2d3909e867f188c313861f1eb60cfc4ef89b5146228cc4ce8a2d06be16943b8433f8b6a28ec4f18a3d137226842d3833e9eb73d6c5d58bd716ce2f645e98b1d20bf169488a4f5b8b6a2f7c5ee8bad16422da42d38f5aa0bb32fc30c86171d6a414c4da8a0f146628b41af8f53080e277a829c5b513c628f44dc83d106be3d3a812c5b517f1408e2da89889fa326247dfc5b513093e9e2788ce18c7e3e9c3248ce09f4f09cc7ccc1c922453ad64e585b5139d3a460cc88bc99d317dc670c1d5224533361a98eb4998b029c129802102e932fe30a865c99530d7c7484c9581ae042a649c35b0ee10cfe1af8770806f117427f844d0c7e)))) (q (q (q (ReplayFast.packedGroup 6 0x386c12e8eea9dd33ba412b825f1c2d3ba670782591dd14b061af832ca57f2e2c8a644f7a1ee14d427b523d8bca48f28a6c497229940c6554847e9a7b013c7e546e3a06234f412c86e2a57b0a9c16752bb81ba1a2a8dad2b71c7e46d46e152b98192047295bd2b71b9604f473952b7826e04e46ec52b5850a094a894d12901454ace09682fea5630a342e352af9d5a0e447514a698a2629a2647cee51bfe3cd474f87611e1d2b066478ac09cdf183473752ad973e0d6c5ae52ab86be0e52954cf031e5637c476887611d154a9e7718f5707223cca952c4291bed4a8e22884f8a2ef179c8bb9226964718945c585f496332c64591524d85fe03842fa4f27814e0e22776cf251dda095c7894c8f991e08ec5cf4ecd8c4e3332742c2a90556009a5c5c2af1d092abe0248b8a94cb3abc61c8f1314ca3ce2554c0a70b8d2a965578aa90a162a92742c2b1004d37a681080a298ab180492643718c020dc25b5cf011bd23c9c74287611d992c8e5b5836b164530be2898c54927730bc49d48ada2820b4c1548026914722b4451850b11354a861eb929f8c4e126c15885f4a007121c28d9002a02b189c80a529d824e0be294dcde70fde387261ccf391e4a0e447654c3186be0caa485c35b121524ee618851b187124c6498893b0a3624ca49ec93d2533142c49c5297856e17d294ac04d07e604241528b6496330d941af8b18a5271bcc3c6529181b2036c2fa528f85620bea589c29d05362c4a946d11321bd31963018c64a5170dd405552898b6e248a943c68b09ad245e5908917022e2f12942c009100d4a0e053838aa503085c17f527f876a108293ec235214208ba93dc317074949e608b8e82a4ef499416652758f1a3f9a939c60b1b4619425bac36516ea3f9a23ac475015543860c890e0952716ec5494acd8b4e2b32938c6230bea229e2af88a6a477158491d4aa18a362a82937c3d9096949b630581170db2368e86d84c289c712143ba87730e763dec6d184e2a4d71dcc3be8f7b0e9e403c29e835903220e82934c7292495499e185839ea10f4334843878ca26b44d43b9526583ce07d401352638c4a087c2af84170b3d1d4614d860d0ea1498618f83a4a473189c91c525f890a1554546525d8b722f52643c1cf04612ace55985b9190d2af62de85b515792a363038a8ca4b706646ec81391ce5441e88384a6a4b319843a1852096170a6c07682bc9497292c2dc8b0a9007200c64452578536184c3a85255864618da2bdc50f0af5494e36c8fe9238d24c6287851312610c5618a86368ea70f4424446ad8d5a1d4a835cfef20d60af27cec31d1f394946285853ca49f14cc26a4fd98c823f62926cf7f0c61492e3c58240a49312642fa52478b7230fa922c1990a7909063058240a487121c2858fd4a07b0f5c7e54343868e40f41a14af181da2bc2920c3c90b0148fe1e68fc6a47b125c649523b8432167a91cc31120294066284865c8917189420c859e8893122c24684489f9f187c6d04c1b8c0e306a530cfcf0b7e16dc5304fcf965e295e2dc8a56983740642444aeba0b2004254ecfcf0c612a1e54385bf0b6e2a72543cc1b0b722a1a521ca4315d543e6076891e8ef3049c3bc50718bf215648384aad890a43e2545ca8b155948de0fc8580a46b0f6c2bf52338dde0814918c29b0c0e0b7a7c8c68f1f2148be00487a8a45b489c1a04b018c02181c3018b5695eb2bd4580850b15f52bd6289850f15e948ae9138342a453123c859522785660ad4013522588ae11927ecc3411fb217d26d0c3770cb930b61db8450957f2afc2db85b915252afe55f85bf185930ae2858da11edd2a465488c2aa447144c5a391b0a443146c8d84a8b8b7216dc545518b9fce0d948c5521f81d2447a90bc3e32289402e156838106812db630e8b6c983f18043038b5a951f402c1604037a42e114c01b9099242e13f42fd91b71b022a3a556cc1f0b7e2ab290ec3e91f95486e2de8a78a42319049084c518a1e314290cc3652199485e85d8036a42b18942b085f498b7146c2878c5aa42706649064fc1868e3f041a151098bf614148a95099a132114c84c80370a0a17ec6c09108a4230ab4680520f8a36315a906d0e10c61482e27e8491095e3fcc904c3b7009a0fd2903c0e91fc9480e2ae81e90af9426684c803724060fa4902c49109fa12ba901d1b7213107ae2ae81eb0af9480631185f4a13342648ed51ff843215840ec51fd81d23fca84cc03709fa42628fdc4fd092247e602791f7809612d26d1d00f02ce368a8fac38b068147767e790de9f7f0ab41a44037806e3efc8ee51f381da12928e2c3d1094544267df91daa17316d45185053809e0fda6cbc6090ca12a3614d87692011222607685ca900716e455a47c1a21212a2120c5130ca100de01b8a8d048217143e091d3111242e23fbc4070b4a414a3e0c241151a171401b91dd0f821fdc85c47c1900613fc32085f90c9a365c8d685c1236611342dc87c0a0a7414c31847c18f8225ac4ab89630aaa184414d84830cd61b948e381db1889200e2e285b9100642e2829c77b0eae162a6cbc61f1a2e0cd432e4241806e09048ea4c4f977a29d62dc8a74988b16042be83ed1b2d2a6654c91c50b7a311254cca990b6a2a72130d053189d09065468473006e2a348ee84ff0bf2454c1208a8d23ba09847ee85e308b63f2a8f8c5b9144d) (ReplayFast.packedGroup 6 0x150220fc41f0f8912ee105858c883f17fc005811300be01747cf87c902ba0a6c90f41158bfe18c43b98f7b00161f7c311861f022a102642c8d9710b9045608a87df0c3e17fc31887731ef61f2436c87fe822b189c31081150a6a107a089c3710c56002c0898115064a102434c87bd0c3e1eba204c113022a17fc07484090c3e207c8d78834881317fc3f4800b0975045631386211135044e00580a5036e1fa42ff806300c2017c02e84b9022a189431088b710ba14d441587990f7a06640048e751d863b6c6ed905d022616142048139016e34a45474115801602940db879d0c560c9400d80130206045225dc85d24261ef220fc06300c23c347b28891112e189441a8787075f018402f8f0d05ba3a7216cc3590f0d002e00587e910ea17fc54e400b80161fa443a841f05b20ebc45786210bfe179431887750dce12ec3ef87c90026006c081811700121ea47f2917f09fa1bd425a87ab07c616ec3db44bb8c421f7c28588370a16045c3d8448d853a0cb21d8c3e310e616ec44943af883e1f7c1d887e885b31fa416c83af0763144c3ff43af883e1f7a16cc00b10ea107c16c8621106a0a6c30e88970c9e0e3c2ff863121fe1dd43b986e70dde0b8c1058209075e20643ad43af831e00243c980530eb611ac1d7840d0e321c74382874306de149486a90cb091a00e433142d98c421874284800b0fd221d42ff850b0a2212ec41e889f05363de487f87730dde0b8c1d8848305b2221a1d8c2810e66002426281c50cd60ec43c144bb90ea002c2ff84bb0c621dcc3778733098a196414d82e31033161c54646598c421f2225dc06300be12ec74a42d98bae1794419400b8fd2107c2eb85e5103e002c284850b10420b64241883310390b6620f881f001642d443a85ff00c2017c31887750ee6196473e87330bfe131431088110c3a209c02f85870b0a0b6232cc6211022142425f88190cb23cda40cc1170f420c7c77e400ba16a21d420f806300c23a5c784841f10ea42d474b86211022207c2ff86310ee61bbc00585d3097a0b8a005c5ff10ea1fa420f881f216a1874310881100162064318877d0e9e1dcc39987750e52017c02e8fd50f42206c40e90050a7a03a40c888a29037107c43a90b51d2e17940308f0d0dea14bc40d920507c6209274bc62110221874413881f0bfe017c74b85870b0a18b43ba877305b212f416d866a9d2f188440886571d2d3cde031811705ba1e8418f8f369d2f018c02f8e971e82045c18f87a0a16b1fa420f881f1056144c1b88874a01b1e1c16e91351ef122c644c888b00be006c00987bb0212045c0768e36833b02d40ce90b500d522be18f92fa91470c7c0ad488f8fd2228c289850f111d21e63de85130f5d21d682d87fa9073218c289886e906713f427a801b22a605d2406c8350a26210220fd26b083e186430f907919de422443d8533240a0f8c343c5bb1161107e935861f0c46002420f886919de422443c8533240a0f8c2dd88ae883f179430f926b2602107c34388078a0a12ba343d26b0c3e4c0434380a508fd107e34385d7014a11fc004840307d2141443385bd083e201a343c61f0c4e33bc84486870a6603a490283e310660a6c4068875201a35ca406c4fd0bae100c2dd85bf083e2032419c8330b7620e2980d0890a6648145f58cef25ff0f8c40d88258b762092935c7e926024c0c844850909720e3c2ff805f00ba49ac90680091bce4bfc741526ba112142430f86270bfe0c7c3d187bd0f0e18c41b587a5069649aa981c7e92602422428485ff00be017400d8013026a042431890e123694c0630c87faa5ff02d40bf819d0d7a19ec350806b00060472271c50f09c53c0630f806300be125c29684da9dfb018c0308efd097e3c0297ec139026e377297dc06100ba08d2750c29d0cd534a601790cf1a510b6632c86571d1e3a8416c84bb0ed14be627e864ca5ef0a8c1ad82de9f873f0c3ba52f580c6018402f862525e732342f88302a5e304dc978527b86a249ea6c2c63d1b090236059808ca57b0d3495e515d81aa4572179c50105e50c5630d83149fdb05f47f652f182fe4ae2862c08121894bbe0f78236a5db00fc03e505786aa415a975cfcb24060f5a974c3550c994b9e02683f2a5cb0aac16752e38c0a40226bccd790c5d4b8631e864c86fb0df405551258ab24492952c07b024e05828dcce591bce04e47414ea79b9e3ac475391b91cd934166828df5254a37fa96fc12921b94b760948fab09ad3db67b68f65085a37f296dc2fd044a0c0a766cb8b1d994b6617685f498ff319c63f850b18e54b5e09182fea5ab049c6cf85f31f194b4e11382fea5a30fb491b40bb8c4a087c64940978176025a967c55b07ba3f2a966c5810afa156c1f952c587de48da371d2c50dc521ae2dc886aa59717c42f182fca55b0bfc17e821b071149262cc85f49c6b14242a64dd38026007c1f948f786be23da6e3c627024e135a6e0c21b0b8d33068e58559043e32340fc8cc0991b18942cf4c6f80ee08d2632c5c304a5316e0268108985f316c6178c6e97c34ab45f043c789320f1a53cc627249129ce6468c64847708ec19747039c6a374c6e38dc08dc729e42db8a728d9b1c0c37186cca593095c1c952c787ba124c25a4b7b8b7e16e45bd52c58b7e16e45da4ccd8c463332961cf131e4a096470e52bf8c7e4afa774cee91e22)) (q (ReplayFast.packedGroup 6 0x66446c47198e3213e4616857e8fbf0d4c13647b1a2ce08b23d4c353063e0e7a3d3c4fb0a5213d23d2c0d5025d1e8e07691868f430d2c945839e8f33049c0b14797816e2df40364793851619d23c1c6711f8d10fe027843f04051dae027820288230c740fb84110af91d862f8857c87770c6c1dd475b9d0a009c07a82ce8e3b0d34169455f8abe106c2cf43bb83ee480c7c9857d05a20eec02680f5004d1c662f7912f09f11c1687886548d331ca43a585428a4b0d4429246598cb22722349c1db0cd51a1e1a881f70a4919be2de89668cd7472c2c085c715520a2c1178231063e010c21c807c8ccf126c26b46598cb247c44b346599f0a0d4c32781f304da15f42ac828e860b0c148004525860a343a28ec353074114567e18ff68007017c91580dd004d000604080010006412a288c2791a9d12f6306866f1fe100ee613918e80230eac01d8010881b015488d4283850602aa1d6c467075a103220fc0cb02fa05ba11ec0dd04790ebe0a781b0873713f464841c5a03214f20cec7df00a6464c0ce81c5022e1e721aeceff05ba3ce20cec053038a017c0308e7d00ba372c0318e9506ba0a6c00587e91d3e067432e8e9d06b2145474090ff0f2e1a4a0cec05d038a0b5c02f8e83064a0e3c6e5835d0536184c00487e90036004c284852f073604244588e3721fe0ebc3d6920d01de06040ce43afa36a43847bc439b9fe613f4735435d838a184c16b80530016017c5f587a1022e3a0c8c98829064a3de43b986ef0e660d74284852f1faa1204241881d075e48121aec65d1b420d6440982a305c10c3e1ac901885db142429e41c580a61fa405281c50a1214bc738830f036e0d743d188ab05d90d7602f805d0036004c95b91b502124814248835d11560e6c5f583af8dea4bfa1cdc39b10b6212c0cc90d51ffa1baa1cdcf79075e1df43a7924510890d76192882f03323b2a187c053061e1f22176c7a10f760bb43d2430f861645ca0e2c053038a0c3c3f480a5083e0d744089149102e06dc0cc839a883f002c20f8da1229220b220fc0a500be017400d8013036e0ec608191b48737018c02f83b086bb1fa4292800b014a018c02f805d06ba0e6c0db92b7075e216c0cc83b19ce612fc76c43af8c0a21fa1cdc05f00ba452432e883f0736181495b887e86bb32fc1ac835d06420c4c417435d853a1fa4052805f00ba0e3c83581b724b50c3e3f481c50a16014c3d087a30f6222ac3d282ed23261eea176c29d0c0a3de443f877501d21b9c3948ff321961eb40ed84831f8e1da42ba83c90a9e15fc3db41c580a61fa40528e71038a1eec3d087a31ef2452445587750efe06dc3d387a50dce1c4c28890cb00c2017c8ca8f0d1d3a3b8c3b08d1106ba0e4a0e2c0530016029402f8f49232a3a7409d8ee3036e0e6c32e411b86b24bd2089c60b0cde4332029c5350fd2044c029805f00ba05848dc88791e91014e08985350fd2018c030805f05da014c3008ff70ee63dec3ef8513219a46547b28f0d1d3a39941d78281097a2244064818b0272046c0e28cc680a70bb4089853500be0174029881f113239c44478ff310fa0c8c3d780ed1c6e46d405280610f5e06dc076839b061e39743338e4a80a71fa4031806100be017402985130c1639c48ca8f651e1a3a747328797005a12f409c80c90f7605740c883b111163fcc450853d0e961d2439d8f7b038a3dbc87a90cd075a330c28e43b1897a182c289853d0e961d243948f7b038a3f1c86683a9198634ea176c11300be017441582ed02ba06441d8832311710ec644d87e9081e3de2176c89b0fd2029402f805d0f7a46d40c881b7064222e47bc87750efa1ca43a79171111a3fcc447853c8227044c3ff42d9815e2d8a089c01b0026042c29a800b0226223c73882d9103e22641768835076203a480791d10f150ec617683af10690bb630080e900c2017c3c3835906060ab443f884685b3044c447853505da1f1430580e900c6018402f801b00263d947868e9d097a40340818177026a3aec58886a5206a1e1c6508ce0822714d408987df0922481400582d91ce241e437a83e30d0e21ea16cc60b00c6018402f8f651e1a3a7425e900d00c2124427e84f500be006c0ba87c9055a0b6418141138fd2144c2489205001220e437a83b08017044c00582ed9ce21fea005c00b02260bb43f480a900c60184284841f0ed6185430d86170c320e2c406889711360d947a98f030b0a3d6220fc41f02261fea292c06300be3cfc25f8e82883f1fa4289800b02260bb403180610c2a185c45b841f06463d2c79f85851dfd107e30d87e90a26185442084b9014a017c0db88790332045c73942ed8fd2216c73886150c32217428988508227002c1768817022614243f485ff0bc6107c84488510a262174310882f2202076c31887750e520a6c880911f01d214947f9884e8a4b3f1c1e485750afe215a20fc5090fd2018c02f88530a16136442844098a124222176c2ed0fd206643ce81130f8a17fc17684090536447c074906e88131fa428484090a261f2431087fe88131024031805f09b220d2204c6270fbd0bb62ff87e9022b103c31841138226002c2ff86310ee63dec08a84b9083e1894310853508120b5c2ff86310efe1c4c030805f00ba14941ca839303222dac1768f051be61d84746452580c2017c1ac831105f114463be874f0336) (ReplayFast.packedGroup 6 0x4c8e37982dea293045c8a4532185463f8298fc3d5095d0f861f08860a63b087c840531b8832188c24784d08a07140c6c053198d5e342a98bc87d1cd2123c7c8cf9120891b4642586d0998333048a253159a5e13e2989c3e922894c461e49144a61f15442d1858aa61b0d4c88252ffa5fe1e141a0530b8c46135a90dc5b5243516362aa858ca613480c0f98d7b017e4c1e139826f069e448a982c353073e37241d2530386220c1c0834f919f221532980c4d701aa4a1a171c11705c54bfe1448222950716d454152f9834e0e92650c34b19414bd61518768a5db14b46aa52c1897a1e2c3c886e70df21c4c86a92ab22b64b02889d1131fed40f62f882b1055e40f2975c0ed13854ba689a85631fb6005c08152e38a2e47728a1c3e10b014246885914302524242952ce5d1caa38dc6e18e3f0732392a935cd1d1f512b7e56f8ad995ae0f4c56c52698596421292dc14d05f11766653865c865302e41c883290bb12bae04081bd15d633ca6adc42b075b356c1d64edb810a3b6a924cf2f099a3cca67cc1c119f21dba80ac2172029417e06d905ea02f069c80b522d8622086c1bc929ca4570a3c9588340a43f2e2c44f859b202932262dd85b71911484e1a9889aa41b34bc87b52019b1a07f42bf51f1808a1b2a8e8c0450129407668e8420915b07f432588ad203a0b4a7c3c49f093a3e1a8d1c7fb03663b2a8cacc2f1901463e97592031b1a0f5c91b4fe99fd23f9a8c4c3551d0a0b4a8c3c3eb0a313e861a88fa086130a9418480fb05a12db631e848f1b7a227c25780fd01ee106c5c58b6ca2e70c4494e4c538b72314a8a4c633027e1aac3be4fad86aa3eb289fc35503de21ca89ac0230032040a899c0ed130544be0768980a237018414580aaa22317942f982fca0eb01fc13b825920e9211e4238ecaa21f123c83e48ad87ba0fbc25688aca1fb18fc27f90fb8bfa4ba287ac3e321e340fc25950e18bc6366285ccf0f05ba3a7a85ac5b5172142961ac8c54a0ef16ec595506f85361e8c97141fb83f60404169506b8be2178c17d490383e6472a480c0d702ed23de47b890106ca0dac481505d88ba40cc00c8450860b0d44182471d854e1c72275c4eb02ed167603180aa83a3074417a82228b2b115c22884ff09e908462ca859d0be9037615880dd05ee08423c4c593249108468b481cf0691003e16e8585085a12fc3c4800f0421412e0c0827b0e2909fe041827f21153ed65b290769083095c14942139f6a084a359c65b256105b642086da82430484359816ca033030c11b4b81859a40040258104952716f454948e18b7623825b3cbbb06be2e0258acb5517b20d6c5cb490b92162c741b58b6692170d941af8b14920323dc48589188ceb19d411b48f791ee24025f0cb1917c1403e5c58f8ca01b22ec4b080ed12a929967748a649ffb3ebc0084ff58d3e426c3b743f9809e0fe27efc04502153f56026810a971301245c4454b8a962c6a47cc8d3140603b44c348f791ee23e2674cce913191cf6242873d09c13f0e07181749edf030c9764f6591a216ec4634f419b6a041a79bc48324d2128a784c48f24013c1621a8fca9dfb418c29f4ee3843e08d2722cf771fbe3dca42bc3e31a25213e42786d88e130894137468183323fd212ec25d04b239122d6c02b0b5a215c38486809db7119c8994ecd88f206d2761c2312396088a755c3811f7d3a9e1a9839e856f009401182b69d2f087c11782310622459c13780c318ca005c03e45458a0a0fa42a28dae9d1b008c24e81751ac139d61a78e75049248b273ac02702e648aa738c35503de09b212dd0fb04b539ae06090a09ccb1d548d185d10aed070e0dd81c3057537ce30390a5238d05ae0b583ac9bb743f46e4c28d1aad196632c8a2a9b8f10ec6afc0bf08c2357a6d1c18b2571367e0d592609a9f42e451d4d3b8b6a278a681cd0301552e262fc85fb171134a650380ed1315344618892a49a1f0d9425e4d038bae177402f806309ad331e10d8234927b170c6ab4931926224f44a14cbf8c4a0c0a65ec317073d13b67b9823904d90f0e1e184ed08ad32861bb839e992334bc6b04b6b83aa09325b1c01719792c4605b910e951f07f48e548b9818206c245bc0e91b7922c676680269147015445148ab853e0af2451c05700b63722450c055016e198613b8660905f20bc887489f891e371a44dc5fb0c7e4be244cc50f2361182e3058da30ca9224e241860b219a144c6d14089806602c404485bf011522463258270812f00f404b488fa2520edc051488d891e36f4257804d104d21f62478d9e90f739a42808879809a12ba43ac36b05460caa439c3071a1d21761438d568f131614140878890b7020c0408eaa90b3188c91d855f004d215e057806c90ab0c2c10f822e90a7141425b48518de61cdc17085d30989213e8c4913e909703142a646e18d7e1b82423cde702763a0a422ce8102763792420c05b080a1c5241fc021020520f6066811c9073116c616483783aa092a41ac4dd02ed20ce12c8277052120be8888290905b074c753482b9b9e10b475e40058b0a0012414c43510a9209e06a8d02904b00ac035481b802a206a196c2a306592086684876c903f15e43b545d9837a095c2ec481b80460fd240cca2511a606644e6481793ce277428789da902703740964811877a1092406c9c50332232a3fdc9d31456))) (q (q (ReplayFast.packedGroup 6 0x1914325835306aa1b443c3853913820004247904510f639a41b680e90206035409090d50dca1bb43738f7b215a1dfc3868ff7060218d44e8430186be1b6499b92ab1be20c0474541218972269c2528ed11d46048473944a5894a37c409d8e8a894b0e44422400182f2142425c81070fca16244d889a70f9a26b4269879d0326065c24284a51cba38ec39e84cd0e620d9c73086ed08ce0af4455800105423b6a2c4c5890d6e1de23f2ced11c7e1f941af92ea9383152426347e5936226b4269879d090a129408791d68b13271c4e192eb0b111de631a87788f3b269c2698e371cba38ec090c36502411b463ce86d1137a1f3c3ca479d8fca1e5451046d1853a1b44295879d1412123c43d8e6901d2040c15e80d501b21bb43bf89c1232e18d451f8f770c66447c4d286031472106483889f793ce169c51949c18bfe18643188a3e8f3b33a42c4478791821e743c388d90f2b187c2958ddb0cb91e1e31a88c311ae1e068748b15032238d23bcca1f083e281c2c489ba8d6f1a743c389ac8d3b0d7c62a4689872a1c3438786e70eee36222c4d0112219131e32586490c8a212c2c4854c883f34a446b440581d234421f0c1d30ef10a561ad832c82db0d7c1ad89a4821b390497e8e7681170f847ff808b021a14241a78d17185a0d4c0b6408b88e20d3c1aa83e1021a149c0458627092e049c26b864b052a43dc1fd83bd1a2e4cec22884770b8602aa14ac627092e19243228fc31a3a34947d5428183663e1414a85b50502234214ac10713124cac8718e3e8503041c8ab8e3f0332272a045c353069e30b41f08d17021a14240458ffb02db27044fc8fc913ed022e086852706aa3244083834f07c2345c99d8627092e192c32486451d1a022c4818bff02da0a5426b828107ee2e2c01384650f2a131a140c34f05010a561a78129004e0a060f88e9682db0f84045834f04d63a5a045c64b069e3a34086852706aa0f8468b83531922189c616849709ba09547d584d71a8a43dc857831305d60bbc0b6845d011505b64f389bf13ca4cfc87489a8811706cc083808b1c7e3b647518ec71da2383447c805b080a09ec0c3803301661a72045c1b31032022c72a8e4b1cba38ec73080b9052a0a040c0808102d9022e045841f1d623ab470592af04f600cc3c0408b8d6e416468486890116388414a8e1aa15f06cc0838ecb1d5e396420f90590d1211740458e1c9f932c544d5410d892e192c1f0834f021a35148854c0198024cda68bc64b1a2d17562ea8bd09cdf0f244304b0f833226ca3c3c5cb09a726b407688c087c30d3c1a984d307c2269c3258d170c6a26f44dd86ff86ca31521f0c353185a1bfc4e084d306a60d3c73786ff0f0e0dac15184971d1a240c7e485e307c23eac86e8b0f09a13f263eb8e6e961f142408784bc8f0f192c68b89d28dff134c737834f06a6192c68b8387185a137425c835506b61bfc3c385090a4e4cec58789f91d1a11c431a8f39064a07cc48187d71f56311409290dc961f0d6c15192c10db11e1e08681671a8a42bc7d18b0e8dff192c1a78d1706aa26342698635092e0d5432586ff09ea142436c878d0eee3ddc4c544d3869e263c1a7864b1a2e26941a98991069e30b44ca835f0c963a343c3847109a51e1e28486350f0e268a737ce6f1d6b26742da89a09cdf3ad48c6835504aa12e47e485b5237e142436c878b0f1a1e4437386f30e2639bc4c251bf8c960d3c08686ff13693f2624b84b906aa0d3c325825513123fa44dc86ff1f9213d275ac3531d691bfe306816706d6425c37f87910ca546ae5ec85b517bd4636325834f1a2e46342da8a32a31b192c1a78a3d1a2f125c29693391a2d3f2628486d90f1a1e4437987131cdf0a6c1b28e6f231a0e547e482bd25e202e413c8d2a99230d3c8d58497241632448df45d98a5a187c2ec520d84a609ba905d0bb23570d3c32591ab1fe6483468983d508a146ae8d5834f0c96482c24b920d2666206c25a51ab8c960d3c43083e907ba4d147f9519980164662616d1ab185a11647f992cf0c960d3c9a2c45124194d0e9958a26a6830024426533f918a26fc0cc89dc89a7125c0868d4509a54cf6172838696bf09dc5af4c2da356218499e8459092e0d3c3258fc5185a4cca99ed1ab08b207ac0f9858107ce1b2c9834b1586be1e1a485c90b16294cee0059190a35716ec8d553398c3e351426a533786be123299ac5e70bbe17b42f987b298cb179c2f685f303aa3192999c17509f14cbe1b590cc968b181c3008b44980716d46014c75985e31d298bc0f701fa009a94ac17d265d49be28093168b1b18242c6524d833243a280bc31f202d3c262fd8f089d1b11347464833816620ca450c0831141485605b806ea03b17bc90a48258bb640720fdc35503f5207e282926e8d9b413c36641cd839a207a057c0af1049157e311855e850701841414a738c5629ca6c3c4fd1b0d21ee247887aa47b3f1494a47f785624932291c6050fed0cee301852281c7038c19d5215893a48f264cc0151931453631f914c94e718045394bff855e48525fec3b5077e12d25f9cbf317fe144c5fe46758cea08d2998c4ef0a5d4cbe058819e907b061441e4f6f82ae3dba275c0d709d54cb627784569a9b17946a6501d8bc617c42f4901ca65723540cc89cea65316f4476532781fe36f2874d2ab21d23fda992c35b2641) (ReplayFast.packedGroup 6 0x56471d8e6d1b9e1b3c81d8da28053060403540118002192c008854d005200cc0a78f24806700a40008011026a14e404584b909b23eec7998f3100663a02014c64b00224224425834f06a600a498c901e8067062403340298002192c008854d026a14e404584b906a60954014903704d209ac0198187007a02cc0b281511e42019c73f41659dee39e4033c4df08d2019c41e4151826a12e40de876f0daa19ec3508b11107a372c0ac8e8281673c7477a8e9b037a3fd441e403d8972053c0a68f4504f6061c6f38055016e3d2404084df08d24962019cf571eaa3c5c0c484df08d214843a087430d42228441e8df11f4a3a2a014c0010c9600442a681350a72022c25c80291eae06240198e8b09b220f47dd86a71eaa1d1c26f84690a4100ce0a78f388053342c000864b00221534425808b069e0d4c014803325aa00f47a484df02da26c201ec0010066192c008854d026a022c12a80b3029a3d147c4803d1bce3cec8bd8f3e81b307940f88026807b022c01e40b38022022c26c803d9f763d12019c0b304f6061c000864b0022153442581350a72022c25c814f02b2136401e80d900663eec74d8df907663c2a06cce9d1bfa0e14786403d85061c22019c08109be11a492c90c500aa372a014c135097238740aa814f02b2380c7038dbf107a3ebc33e86852236384a008c02900223874000817f0a920044765817d0a56142409a853901160d541a7835304aa40dc134826b1abe02fc019805d007a02ac13a80d91fbe057c0938387187201ac72a92491e563c447758f2d019600e402d83a915d5036613a817d026a12e401180c7024a057c06c84a5070e30e40358e8100ae0612035c0b905221b840d2403382c605940928fde802300a42a4852b010205fc00081350a72022c1aa801100aa00cc0358e0d1c7e40dc134826b1fbe357c76f8ec51d7e3b1c0638ed5037a00bc83d8b1080d714e4000852b0a9200a40088033026a12e40be80b500d60544703883d0d4a1a847d790350d7a19f40d28e1b069e0d4c58883911c1e38841328225070e385c3928e1282a31524000801100ca14ac0148539006601ac0ae805502fe04d404584b906aa0d3c1a98255206e09a41358fdf1abe02fc00d80c7015609d40c28151214e01540408e8b1eaa3c5c7788f4f107a0eac0de802f198506160408f111dd63cc47968e81037a3ff441e4151816a05f41c881a5105e1af473c86a1107901ae1a78353024e052c1c38e031cba09a413583288067019409a808b069e0d4c07480cb005a057402f8127099a0e1c0a880b500661af435d867b20a201ac346816d1c423d4c6af842b1e9d05b60b681d313a505460408ed91da2061c7068055206e09a41358d5f017e02ac13a8edf1d8a3afc7638ed50756119c0de80b7209100ce0be880e8023152400081350a7212e401980111f5e20f40c240338a7200042a480290066032c2958081026a022c25c834f06a61af435d86b90d42414441e81a1024e05441c38dbf1be209a46798de28343372c703903704d6357c74d8e791d260eac01c90cf045239f2008c539000215240148033026a00440c2c18502fa067c05c8de502a23a020c2cdd902a239ca008c0cb005215242958081000204d429c808b09720d3c1a98057030a09fc263903704d6357c18883871966068476f8ebf00223b520d0c19f034202e40b68f2a84ff061409a853904fe131e706819f0172386a13fc0e9021e05740c281350a7209a4135822904fe3afc2658eea84ff06f40dd8efa806704d404584b9098e20f43508faf0d7a00cc13f81571b7e09a41358de3037a377a13fce0304d209ac72881bd1c9100ce01984c7030a033402b8081026a09fc0ab8e3f099702e40cf427f9b7e40dc1358d5f1bf2377c0088df4806737940ab8e54805315240bf8001026a14e425c8255005209fc0be929519aa1af4019802b0d4220f4263c4c70296055c6e544c79c6e05446e1427f8a9212e429c827e875b3f147ea427f826a09fc41e8e7302a21fbc6ec427f826a1a7c1d6904304563b1c2208ebe805304d425c802904fd12963139055201d00a61aa813504aa0494765817d19aa00a4019810b1cb105fe000813501160d541a783530c96095473483011abe05fc4468149253505fe1808f8924de15247348d2f05e621ec29c817f02ae3abc180853910f639a493782f30a923e240bf81571abe3874734815724de152409a8539097209fe741883d0d421af494a8eca83a70dac4c8417f9abe123c09a84b90c9219140bf81d32616227c1c3827f075a20f43f78dca875b1a847d786bd0cfa4a5467a8dd884ff12944518e0d1c0e38b46df8e211c5220f405a84670d420ecc13f8e130f0a385a0e9c0f7091e12e403184cb1f1e0ed49388163026a4cf498b81d303aa0eb47038e211c2e33e470943ad894a0eb46e58e73005633521d6c83d0d421af494a8ed11d8a33e4760417f82c6357c69780f7091e39b47518eb91c16373c0bf80b100560eb42658f8f076a018c263933d026a1924322882d262d131e24786490c8a49c21d6cdcf09723adc41583ac894b061c0c28e8a8653392472883291ca90c0624790448243109c036400186aa0d3c1a9864b00021f140908795131904864ba8977024218d44c541218c961e02000c64b06a60d3c322835501161b44327901f069e022c26381790a12)) (q (ReplayFast.packedGroup 6 0x4dc000808b06aa032c0cf811501e607741aa835312ee22f44be8979130206649268485131a06fc10389850b4a09a2079c11501e606440ad40f381960d545f5800101e2189c045819f01e60d4c4bb89791306260413f898d061e081a0adc34f011603c41888179024e032c1aa811517d6000409b8353033e03cc074815b00e625dc4be89791306260413f8485131a06fc18789850c6607cc3ba872909120f240b2857e822b04dc074800106aa0d4c08a805d00be3e7c0ae917e822b032c045835513020d540658115117a032c1aa8001026e04540ee80f10c4e067c1a98977033209fc4c682070b82261c2d0930913090776576913311e5045620280f186aa032c0798972819703a43258dbd01960d4c4e183530116032c4e3848501e2067c14e811503b616048e5857d079227342a786030e4d04561a980cb033e432c88986ed13a61dfc31886030b822732078c0cb01e603a4045835301e203b44e589c71322230c24281bf1a2226fa078c13706a63d6c065c64b01d203c46de80f3019604546888996832b11c44f440cb8196187c000864b01d203c46de819f022a27fc464819902de081c37390cb03b615c4500914313d105be3a5870d033209947f7411581da03c40cf829d01e603a40b78485022a065468888d30c0618c43ba87290ed212242a7855107923f2c4684195890a267c30186310eea1ca43b484890a9e15441e48fcb133905be04580f301d2266468888cc822b1704065c19f0002032c34e8a2a8197022c000819f019603c4079827f0ffe269408a86310c0628e40b78a3308e216ec4fc416f8c9219140f591450ab24a8208ac19f01160004065827f01e6269407880e90efa1d3c2a1800106a634443fd40cb853a1f8c3f38a1714420d7c8748b151fee145c600819503361dd43bf80cb065605ba078c19f053a022c0ee80f101d60454194835f21d22c547fb8517180209fc0ca819b0eea1dfc040816f0fc60cae37c871320b20cac33090ee8653279c5108485037e28cc19485a5120628e2194c4850c6635a43ba81db0e5212241e4857f0ab228f40b88a38837f169c08f91c4822b107404580e9022a067c14e80f3037e26644ed830f1ad2076c2e0832914320cee2da8a1c8653022c50e808b1436187c20e834f0c9219140b885b7090227b42c083db07da2e2c2fa817902cb05946c641bf81e2107407780eb01d204540cf829d01e6121419486331ad21dd40ed86f90e52389c24483c90aea0cec1e583cd037e17041c241bf8c66076c3ba82550c061da42a781bf0afe1fb432f86c103c10e16045834f0c96267c51689f30afe156c2ae9225012205e40b280268677277c2bf89e30ab205c44f04329883a03cc18785c113c2180c2d0863113be1dd43eb854f0ed10c3e2d385a50b82267c516831103e640646bd40f183ba192c0748dbd033e022c4fe89d704fe282407885a505071704501427f8a1e2c52078c1dd0c661dfc389877d0e9e1dd437c819f053a35a401c87730116192c07481151b7a03cc4cb86270fba275c3ec89fd026a081c0ca819b04fe0d64246832b0726032c0de827701e21a5432f8715088a14341ff846c84ff189c32e85090a750996187853c840f18cc8ac877d06b207163a781c483bb192c0748dbd000227fc00089dd0116067c14e8a17090a074c31987750e5212246b483c903b615d4511857f144e15640b88a2483a7169c2d28a231206289208ac19f03a6077408a924d040e18cc318860304ca169c4f385c113c1099651985c11459081e0cc840e822b077407681d3040e06643018114840f03a41038f9b120627cc2db8a34840f240c50141dd833e0a7407980e901160d5446688bf118a0774468820711920994134c90311f1099624285a502e22352103cf9b118e16dc46a41dd918a1e6c3cf834f0b4e18cc6b4877503b600e42ba81dd0e52122474b88d308920cea0e9c00101d22fb44ff864b1b79067e074864b1b7a0d3c1aa8975033e0d3c04589b1090a134c079898f01d234444d481d30e5e1df47fb9013137a17044db41d3869e128c8e283c910c226d20cfc34f135903ce0cf80f301160d3c1aa89b112ea306c2429101079215d454681db136a06862a7857e833f192c1a780f301d236f44d6418992062eea079c08b06a603cc30383550312271c4bb848522022a3431881db0ad6153c3ba89cb0e5241042bf418986a603cc4e181378c9622da079c2a30c0e12e412a835b03123ddc84790ff0eea1dcc3bf813701924bc437c873b0dde1c4c34f86a51ee60cb416f839321361a5c684808322b609f40e080b9040e090c22384e1090a210488080f2831312e41ad82a31eee423c87f87750efe04dc0c180c925e21be438986a11ee60cb41c986bd010609dc8ad80b9040e14340cf41879a5620f20c2c1f30b0207ac6af9306830333a4504417f972a16d45cd41658be217bc0acc12901cd054606a92ac807b4a7c6808103007a2e2a059cbab00d716d45d64067974e169c5e340579f56437201ec3b5113d00ce88882891a9900a65c584a4802305b434d4001869e022c0008179002200a41888eae805300041a7808b02f2004475681350a7212e41a98ca71d6209ec7578029255e32940aa814f02b23aec26c8d5d1c7639b46e78fbb2572015c05b8eb90d420214234908a805312e412a827b026a00a47518155029e) (ReplayFast.packedGroup 6 0x3b7c76384670a21042e3e9801d0f7222d40cc80d1881e3fda005c00914d621a423c800a8153007497d800901a2464c7ee8619015221bc23c831d033902a605480d123263f7430d838b0c32007497d80090fa6018c030805f001611e4917883110c60d9408b8e7b1d12161474740d181a2002443684790215044614d8af08217007405281b70fd21f4c03180610f7606641d8400b9fba0c7400540d18c064024068801d00121b9c394810b080648bc4338fcb0b02132c7c985ef03b62fac82282c101da0cfa085c0d10792180c00e810b245e1edc23c83e30fd21eb47e38a9d08121eba085c01d0fa60294031810b09a611e43f481b7033204448cd44d38012219c19f83e910be06142df92848997007400480a500c6018442681b707633b04088ced90b0a3b92085c3c90942042c23c84731ba5042e00e80a500be01740db92b70951034608583b102220342164c35b25923dca068c40301a2002416485bb10bd034600e80a500be017406884ab835e46d21d8c01d014a017c02e801b002606bc1d8440380c6017421d42c9a5f617f420188530a0a0b2432641118b4215446b987750eaa0f242bb81db0221042e00e922f08e2132a00ed2fb0622042c054805d003a3a6425581f31d8512ae085886b2509042e00992fb0636044400e87c9021614ac101832303b6100c031805d003e006c23c800b00a617042b185390bf610ec26984ad0956360494b45399106222c40e88870b4237ca295c1f30a56202423885bf10e114ae031805d227114861e492048a1b17bc2f2806300c2167a029c00b00c6017c029919109b1138676082dd1ce5134e052805f00ba1382085c4a1014a017c02e801b0026134c08584e19d9a0572269c31b25f5132e2dd87aa86bb0d7474144c78be60b3a253c34d1f05129660485b914fd127e1429334893b0fa428285e0891b0ac409b41c78aba071c2be4333a1ce073c199827288db439c136444995be2bbc1e68ae8853b2bd414e8afc888f19241d24445947e287c28d8a12880b0d3c1a043ff8c4e135c86e85eb0be60ea21f0c60516890f2e7ba84b4875329e4458417982f2039a1c2c63f0bea0cb624f849d004d09f606d8cfe848719746e4854c8383070413e824286570d5489d432982e6127c073430f84f202dc7db879685db2f8c60c83d1184505b605b8b7d1aa10046008816d13790a76583851b15ed0a0e9078c7a84ff143c2858bfa84d317ec658426586960d0212ecf7d1fcd081e01b8d8683d7125c26a41dd9c06394412c8e5483a7097470141c597164b62034c02d016a04f403441bf957a2aca0cfd07d0bde36ba0cac4870a161ce2078c635000206146a740cb8c12143c32a408b97ae16d45ee403d87a21c9a000c353019603c401e808b0002065448189cb0b4e46820cad1211399059624784af1956227a000c0f1019600f486a86ed0efe022c0008ff70b96404c1418a08800303c4065803d21aa1bb43bf808b000205940e9863282cb03c4065803d21aa1bb43bf86e7011600240cf864b1fee21fc31990130bfe169c0b28a2d133e28e40f580f302de234a0b2c90301671704519408b81e200f4065800106aa0d4c32586490c8a022c05990d50dd61d3c0cf819502ca215c6898dbd233233bc1f2848f038a06fc0818f65004206641769090838b26542dd899c837f10d444f4165891e4354373870d083a264c0df8fef02ca23120dfc627083a4354375874f06b20d7c4f3865d0a1221fc29e8603267e2db44f04195819603c42e5819513ad04562da8a04816703c40658353022a172c0598f5b06a633bc0c389ca833f0a7488c41878b7616d45da4165913e03cc25783b517fe3eaa0adc07b0f3104561a980f10196192c08a848f10ae41f45d085b7175904562e589c2811703c4065803d21aa1bac39781150002022c32589dd142e215c4ff84851cde129a09bc12706223e3208ac001144616d40008a26807b0d3c000803d022a42d45c7408d811a41b48464115826e123c1a78001007a41f408a8b78826f00041a780cb01e200f42e58b7e822b16dc5c8403d81e2032c01e834f0b9626b201ec34f06a600f44d340f3891e36f444f9317076a12ba01ec08b069e000407880cb06aa192c32486450f9e26c424780f3161e23046de84af022a1dd437382bd0536263c43e8d3f007904563e786311fee3ddc30189bd131e2db44db40f38d120d64079911f057a17fc30086eb038a26f2079c5cd053618c44c7877d0c4e1d3c29e853f0a1219744de403d81fa123c313889f007a0ed42f883e1262d03c61aa800113060d3c4ba835312ee12e412a80f112e60d6c1518f77211e43fc3ba877f0332066c37c87131ee60cb41c98277030d03c60458355130200044c1835312ee189c079811512f204dc078877d0e9e14fc103898c826f0d542d385a5130a240c4c3411581e6189c1aa808b130200044c183530196192c08a81b31d9604dc4be848f1a26223421a84d6822b03cc0458355130200044c180cb0c9604544be81378d32443208ac89f086a344a079c3550002260c1a989770322066445e8127062203cc896897881e70d54000898306a625dc0cc88bd06221f14325842701e625f42478dbd01fa227c25783b5243e3eaa079c35501162604065910d0e5e1df4809898712063f42078c35521be26341aa90130b82261a065c0f10c4e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e922eacbcd0b4e2ea2130c2610baa2f0c2da8bc48bab1c3c13092230ba91c3e8d582618f9e098438787c90f9a315c2d38bf48f9b1f342d389d88f9b3fdc3be874f1b2224d23e4d2231446169c60147959ef609023bccc7b0b4e301a387c26113ed14fe5f885a7189112964a585a7124109863e78261214a0a042528a0d1fee1df43a786ab0572189410f880d21d214fc50789fb0e1e26bc50582ad0f42124465f8795021e1de4118470f8b6a24da252cff70ee61ccc7bd860124c60a04312821f0902090451189ff0bf6129489482ad197e17d44098e04894b31541af90b484c31f3c13083590ff60e5438787771ef22852130d2630f9e087c130806500ea15a465f810f0ff628cc3e48f790efa1aac0a185b512a1098613087cf03661fec36b8a330f9217ec10f86250c0a3de43ba87730dce1ccc118848103b60aec86585d3053232fc2fa810f1026130c284839b1c0a2e342528b928f9316d4633426185020982035c5a700d51ef62898b4721991e1e5d885a717b11e0690d87808ccb12443ca4281843e189425087cf05020c2c35d88551dc601041fe8203054a0d4417f8c9917010ff601082af25650a062e0866505020c1c4c485b5161a2c0c9118af885030a043e7821f0c4a0ff415286cb8a4a0bec793927c87fb0ff42d387bc8ccb1f3c10f86250d96429436586651446128491187868d971f24444894a8503170436587cf05020c1c811821f0c4a19941ac8c550f9322243db89388ccb19943d087cc85031f3c3e482810a4a1f4e2e1838885031f3c250828087fb2b7457183fd15b51f3e18885c3015601dc77143098622087c312879b0611199644487b71272199448247cd91121edc2de88e48f93087c312879da51e04b417c46cb843e18943e4879d054a0c1c89f82fb05fe14940968021002a3f4c23886cb258625a23cec79d13091f2609a87c5127e24d42e0922312951f16188807b1dc51ef65868b0307fa2be23b7c127245a405c05546658ae2444a184c5fd054a0c24332869b0edd1ede7bc87750e521eda3ddc37b07451ee6810912887fb120c289862507f91ede2b78fc687fb0ff42f8906b05fe0d64087889287fb180464683fd0982436c8d847b1835214423d7c0f9004d1eb60d687ab86160e8a030c4fb00c11e861568303102645a2305c51b090e0bec17f8359021e182a240c625090217bc2f98c8d06060ff408784c48f3b128415c91570b951e6e15892d68f2b17ec31f91fb19591e1e49a888918651e0692e8a768ef301940a14525908607d489f834d0bfa0ab43208625043e0bfc64c805f0d3634746464305854a0c1429280d505fd1dbe8108c8d1a3a02ea3b2c7f72565122e10f848a861307d418445258ace14923adc1ad07491d56153834b1f720c5c3a6c1f50eca4af406b81048e8f0a9c18b90568e87304c2dc8a848e83123c2808f911cd10676242819c8a4f0d4465e405d835601720f5c52703d51cf65f9850f0a362fd239cc5b5164d1cc608b8112897b045c28d84bc8e4b1ec484f4711863e1aea384c48f0d311bb628684b08dcb029c0da42438c2a090a370c35b03323fac9904671843245aa15bc2b724d50f2e3389170801300241e546d58012388a1ffc00907fd0e160048384865b002419642438012090a1d4c009075103ce00480f281b3002406c46d180124c5a0e2c009038900a600480288d7b00246e446bb80124c1235cc00916d91ade00488ac8d5f002481e46a780124622352c0091f0d1a8600492008d3f002482f469b8012229a34cc00924e11a5e0048fb48d2b002473a468d80122c8a344c0091b191a1600488588cc3002449e464f801221721bec00906f90eee00483ba8c1300243d045ff80121d6a2f5c0091af51786004918e8b13002495f457780124a2a2bac0091d0911d600484748ad300245c54567801249922a6c009244d14f60048c4487af00241eb45398012358a295c0091aad144600486ae8157002405540278012009a286c0091ee9134e69d8c0a89972f9448d888915ad129e2fe84a6896b0a9c18d9056894b49443a686051ac9113e1758130883b181424182a3083a159c2b78726883b1814241862d0eea1ca497a85691f8d103e2dc8c1288131294201c5bd15050ec669d89de867f0dec933411b862e0d440f7811a833b4bd42b4848882370cac11b81530749042e04d913d008a12d2084c2b5024a0ca2054c31b10850296074871c80c30024294824280bf002493b405d863e0e8a029c5290a99006e388854280270f644034009802622bc0044013883a02a423c80a5036206748cc917f0026006c084908900a63c0402e806100be34fc95240a98012018402e83170469018e169801f8be6334200ec4fd1f61003e26e844e80170a6c30683651fce1e2c3c68b750dce1bcc86c82e0801302a400e80090fa6029402f805d001617048c988690f7222d423c87e9036e066495b85430e9a364c3bb88871ef246a444b400b8152007497d800900c60174005800f10de1ef421d847910720cfa007c0a90012003c23c907910d200243e986ff18aa046c418400f803a0294031805f00ba06dc00f9079245e4d048cd8ee51ce6376476c837118aa11ac007401f8fd202a400e806300be007c238810b08a20cfc3dd850d2616488c3d7433f803a02940db87e9015200243e9819900c601748cd8dd91db2) (ReplayFast.packedGroup 6 0x480c968853d03660ccc01182b108420cd418393030e420cf435191b501c20bac17782f10bea08c42bc8d050a6a1b4c4df8817254d0cf6554807c866b033c1f9806724064b4419980770a7a06cc19a80d5067a1c84245847721410cf6033920325a20ccc06a8813045e037417b872121ce122c8b3826f14c90cd6033920325a20ccc1588077019e0ffc29e81b3066a07dc0f981070e421c0c8b390a1044e029c17c8d4d0712039c19e87cf9cb24b0c8064721918a1694469433580ce01dc067853d0afa08bc965821b066a1c6e4218388866b019c2be92cb00ee08bc10d85f10bde033c0af83ff0a7a041c0738389066a0cf48828e590e2f40342dc90e48a7b4b44185847700fa331c2e3448b9bce396409e8eca87ff0fa481f907c87e7033c033920325a20fcc0948333804e1a2413ec3db1f95057e2c083db0a7901de033871707b60fb49018311004e048c3e7827d02c2057c03b81b484fb019c38b83ed07b6480c013812306220ccc13e822705f2033c958427d80ce0ccc1ff848b06221c5c1f683db2406009c0918163019e49fc2b483bb192a09f407487cf03b629cc22d8ca51ac21c8438d89e68e4329cc7b68ce105390cce033871707da0f6c901802702460c441ff80cf0afa19ac2f192cb0f3608dc03b8333036a057a199c48b01d20d64230833304de3ba439085a512b91c865558abb15364184551471b9fee1dd439483c908b6358429884a912763db454e89dc8e2f019c7e585e3246e0c44344879b04361f62369c4ff09e613d401b8d4489174b3c1f4849d1f96157436843ff80ce033c09383f38bf208847e583ed24063e3c1ff42218ab6015a0c6cbdb0b4a2ec2067c067228a472c02785590c4a160c16b80cf01760fcc9678c930ad20884113848b088e009c2989163111e1c6c06387211f520bdc38b818d0da50fce66080bba28a15641ed80ba819f45148e5804f0ab217e43fb80cf259e123c346888f07fa030c05f86cc819f18942fc83f30772157c20d80cf09a11fde2e187d88fdf169c2d28a2c8fc72ad42df8c28894f1904253406780ce1f8c2d283b1145e11c48aa47e380ce1f8a3f6c5c50fb311dc05540678b4e0ec42d0806708e21f623f4c5c504c11f967ed929e8fc7019c51647d98b7627ca3e9c34b06e6499a02ec30b07460174062847901560a2c93e47cf8f9a0de418680ab202e030c5b747cd861a0e8c3db8cc70516496a3dbc52b0745136e24784da85070a0c63547af892213f498a4787817e11fa34cc37904c10e0e1c182608bab17ec2fa86430961122e2fd863f092217d2240d09518d9111e2fd850d0d190dfe64489f8868b0f247e3430986fe02aa182cbcd11322f1a119c1010f5d070e28281c3096212bc1ec86d083871414249850d0da20fac25b40d1891e365425940cf8b36164c98582f5229a14ca038c8790961019e312821f0466157c3e7806706160c1435d822f1dc601042b4820305f60bfc2b083790386122c0558e6b204e111c65640678f9e0d1403380710902033c365860b033217040688280819f23c42d388f480e31f3c2e0830880cf1704067807104661f3c1a285d50f0e3fdc3b98f7b0c02087c2af86250ca60dc41ac850922521edc033901b0f9217ec247887b060215a434c8de109a91f265d185a717751ede69b87a188e61142038c34500e21e1a387c6010a1e2a722eac9130b4e2432038c3450baa08cc7fb87731ef61804329837111320d642848067092e087c2af91290b86189426a80ab0f6e15a417480708d97170c29c44c990f60fd418040cf8466087c2af85c30e1e31541b88ff706b20da41b3877522521b9c3d08cbf0156070c05685090abe160c36587b708ae033a0e1c5ef09923232067cd4b1b56070c04280ce8f6f125c8f28d250c8e13cc23b84508f4308cc1b88509043e157c2f9856900e20ba4885470f868a27da365c6251a4a1342038c5c3015601c477143458b86098623d80aa8467170413087b704661f3c184834509032b3456943458b82098411987b70f9e0c242928f790ee61ccc140821f0c02149431285c318aa0d641af84810d96190415687a1197e204c1a283490c922daa365cac90b4e2b2a184c21f0c4a1b2a119c2610f6e0c242e087870466087c3e787c91fee1dcc3998f7b0e1e18043128c5524420d64033848109f613cc27a880510264bca3e4c50906e10ff62e180aa86131edc2e087cf13ee0c244ec85a7141d0c261b8850918aa0d7c7fb87731ef60ae4910830907fa169c4d4820713b50ff650c820713690c2618483fc8f8b4a24497430991120c223dbc5c104c211e411943fd822a2802184c7b711a1098610f862506161aec42a8ee3008209843e783fd1cd649ec101426180820c2c10f862524c601ec18283fd040508ce10f862504c208cc18487c90f8a1b2e15283070d951f263e48280861308cc130830905021f1629292230c172b742d38b028a4b2b6c2d38af885032b8c2d38b0c8467098414082330a4a182c5684525843e189415283070a4a1f4c17d460ba4462b3a140c7cd141a098411987c50f9a0a04312821f160a0a94183860b05fe14d450b8813073627fa3e6c26104661f143e687d9060e14944d7924d11951f664c485b515f11f36911823384c208cc51990230f930c1c8d14233a4c6189410f83110f3601ec11985671a362622387cbc30b4e)) (q (ReplayFast.packedGroup 6 0x149c18b81830eaa0e3210ec0ad00ce02b401481790a4d02b607380ad019f00a4067821d100502b6073802900020f84056826f22ae46bc527426f967e2b1c47d83cb1669058e0148c610a7e0a04252906f16a902b607380ad06b2292c0b189f680cf019c29340018b820002126c5fd03de12d418d8e7118ca0b3210ec6ff139501ae85286610a3900064fb806b049a1bfc10e806b0002272a126c02913390006000824c80d7087400080290b4e093439c86ff00d509362e190a50a560e8210ec0e723b1060e053821d24f905e62e1838c82c70c7c01480cf22023fdc0ed8773246608ba073c5a70805033e52f85b916a102b618f80778cc20e8a033c35106324be42bb402980521fa4033818500ce01dc1738163019e00a4310863d0bf2170496282f5259e480c2b480270a1a0e0c21285f507fe02b42bc85eb0186039a056c3ff0b8a480c12686210b0202b40c184b10c96402c297865d05d605e20c1c4ad01ae36147558356815b13f47f980d70e3101de0148077060e019c0fb833480ef00a417a806700520bdc0b1826f03f207cc067862b0c4218f42fc85c51ad61fb403b865b0bd602b423d84230d7a40cc061818305ca34646828a43150e222426585bf11bd060e7a48f251e7e3c4c7658e1d08d6060c02d907480ef00a42e2826100ce00a431e862102c609bc0fc82f7070607cc2e28d6b0fda0eb411280770456033c21180290c4218f403385f906520ba468c8d05077101de2fc908500ee4a421d6c0290c42019c3f681f903e618f42fc83ad01361f3a1d6d08525220354965438386160dec3db830b014e06c43dd433da37608c2194c1b3236a1c82137c0290fd200a4033862124061604067816305ee18f42fc8329259a48f47e28043009204b41379307067909be01485c504de3ba429591b511d6169446f4335a03217aa194c7ed0051058e014816305eb171429c4163862200a4033816305ea07e40f486210d5e0f5c091838305f90bd6194802882c700a403383110c420ca40fc82f50d12048c3cd92cb044e1af40b142f5865207e490183110c4218f42fc8fcb066a0ccc17a8696866b0ac440e42f585ea31bc2f542f5844e0bd458d816286531714188901901550bde2e0802885df4a44082418d8ab245d41da8c92819f033c3f48028819f033c247806706520fbc014863d07ba15a46808689031a203a175c2eb05ee08ba0e8c49b101d033e194818d0052188431e80670bf217143f6920301563f1406180cf05de1a5c0e882e904690bbe80c82ef04610ca60148067031a18842c08fcb246e17c42ad86891f5604a4662865b25b5063603385f9005218f42ac929f043e157c0c643038a5a3522173c1f7033e1ffa11dd0450b02124c24a8160831b472c0b0d20303f2009a0a8c55b0aba08ca03bc5f10bc61a2406a830280bb0b9c17a8160805300a423c8067030a019c014807708e61ffc967805d258a480c2868151004e334414780d7256244a47df8357222d05462fc85590f721a32099cc0f0b722a0203bc067030a019c01486cb08e601743ff823b08fa07e403b84232562171c10d83291f8a0eb419a812d026608d40a683c9187205440c6433585f20c4411584ab0e410ca67e5906b0456039a03bc47d00ba17e43138077024e04a403e80ab0d1246dc6638fcb1bd20ba468c423b80ce00a436584730b024b340218dc10461017602e828d0a71054640b8a870906258c2dc8a1081cf341440440778c4e11cc0674029805201dc03385e1002a480c28683e301ce048c7c983350965039e014807700ce1abc2f08023242e0f8c00a92030a1a36642f180e701bb344c27e924e8053019c0c2807700ce17843e686af00520c1c0fb82d1108640a40a840298a7a00a44208a7300ee019c2f084710d5e08ec31887750e360ca42f080231f9616048a585e301ba01e41158cd9251d1c6e53986310eea008c073832987920ca2073c581229608ac073423b94e608ec1e486310eea0ca638b882c847720bc2c040e79f9616048a585e325a500a603380770f9a178401180150d5e04a4073830703ee3e34014871a81cf01dc03385e1093604a429e84710f9a1abc08380e702ce08ec1948abf1fee290c5458a870eea172c39d80ed155a233211dc167157e3fdc5218a870eea172c37c900d21ca03b4654823b118120be0ed882f157d14f603b806700f60c4429e81f3046d0b667188dfd1d3a0b6475d453d80ee019c2f088410f9a14f4188807b08e2048c011914b02c2058c1e480e9032220b43a58543151514f6188853d02b51f36185847b0d321f340d883a2908301dc03386250ab2087c782917487af0f5c41ec6891f9520be4178a43150e444c0768b7b11b920c65218a8b157e444c54e8b7b14d1202e55f8ff70efa202c545482f8c023384521482d8e5212a4543482b950e2a2c55f8ff70e1e1dd452186e70b96432c89788c0903b048c17f82270d464a440b048179fee1dd47de8a868fff480c18382a503ee3e4c2be82d10ab608cc97343b9918a275c4448978819f0ee411084d71f960ed43ff4077819e01dc818480f8c4e4b72404c95d0b7e2752402c2a507751ffe7e58cdb0af90cd606a810300960cd2369c535236e361a29ecaa90369122e8be827087e7189c24785d4867b0934053847e866b1604178c57d07de1a2203bc0cf00ce17e403b83f307fe) (ReplayFast.packedGroup 6 0x3d0224fc0c51a1909f62ad827c86730ce424f474d8926207a3a3c64504e5001e02d80068d7317ec35c47398c262142002c42d00091c860188d5a8e3702e482543c5878a165238cc0c51a051c269a185b50dc7272c468819914451b4e4cd8199117d1b2e74889828d5f058c34ec62b064a19ce0008f4a88070134678433d81d205120ecc001187e2ce449781992291058e2018163080619cc0f7833d0e3a1d1c153913f06aa07642e0827301220bda34ac08f04e519d600c8091009a489217bc2f702090766201867303de0cf438e82a706aa450408084ab0d36076400982328ce70cf420181ef0e3a0d548f882728ce311443d7466187a20f3c491433d88060d540f7833d07970f2c32dd16704e50cf6238840303de0d5473890e7067905e618d8351073e17040bc46318466159c16a460b855208cc8c385748b4f1d3442145a58926017a126c38b050e09322d0c53f24f1076610c81d88a7f04bc3d2849519a114f60fa80fb1f41076612481d8895712ac286452786a6367a292c6050c0e2cfa27bc3e310c1136e8a584932089132e4a588fb06ca244a255c2490ce1122e238837e88db0f8c2c0440984f21e5a1fec50d07fa040c01383d500110ff6258931f0da10a0e20c86848237314414140798c0e180c5a74001800211ec03c81850bd6046a1bfc3551ce21e140f7833c823701e408d834f08120e84035411b800201e4204811b07fa31541bf43fd805200421e5c46d0461046e23c83530e220ff408d43a1848e02aa1c6c3250ce901e603c87e900010c163018304856b45b441c843a80f3000423c807882374ac42454079800201e423883cb07c63e4c2c081db0052046a056c2b5074101e6000807908e22afa03cc40900f200a40568b010c621dcc3718f7b07190e861a681f71f82035c38e438d80523f9c255407980f2102455f407980f20d2c01480ad1602102431887731ef60e341d08191101501e62048abf081201e437186ff005212ae4ca85b71341039603d831f094901e605680010052039493d8317094a01ec03c81b081cb00042388029015a2c041e5866b08f6076c8db92b109560c7c245864b105613dc072850906e22a7451544ab894a0e8c03d81b087970f2c00044a5846e1e4c11a448b83620e82212c3e507aa15d2204c471000102b60568403a24a478a1ebc7291f8e2a1a1e5c47118490e2e1c582a7069a210c6b58340870711ec0d840ad80020e0c7ae8a430706472c0ed8029220202b21dcc5b10d7a0e921d6c509109d0e361ac86528707293c1c191010ae247621c1c029066b26742de895686530d5473881ef0f0a09cc118822f0636459a182c6050c0e2d02000c305065200044f085a1030a277a194c305000206143f74305a3da1694000896b0b7228d2001cb270b722952000c0011206000a175c0bd04e1000e00183b080030bac001800126262022175c00308110b9e339923081cf0f74154823280071b2c00140d1a1f639c489580a28007039c48180e7000607bc06842818bf61c2210ed1670461000e10e85a70b82000401482eb00060f8431887750ee61b9c7bd80d103b60a0418291b105ce14241034305a38e2d52173cc5523620c141b282e6850300a45638ad30502182c90c852481a3039c175834f0c820004068827285cf31445a440d1817e09a423f400385d6039c10e800105ce07940f880d101ce07c40f28001091e188c2e080290c560c94001802308364a1a001c48f0c460d3c32085fb0a9a1e24692927d25061a54001853309b50346068841b0abe08941138f3f085a379a17bc0d706850b9e1a780290c5609b4139824905ee0b9c3c342f7864a459c11b42eb843a169c2e080291216315451940d18da20342173c48f0a0a004c3688dbc843b039c1a98001242617042d385fb043a0b9c320910908fe2c6c05f80c30a6614740f281f104e20ce42868d251f2a42947b6877918e2142c63042e781ce000410e80e70b860d4c0f2825304e202fc1fe421d8fbe427c05f847f2212024487390a881cf1b2c17391cb03ee0b9c2e085590002087432092cf228a0fbc8bb8f092396076c90e86d301ce0b9c2e085590002087490e802905d60004967914507de45dc2ac86411e124874014832924461c3c59e421d85ce472c0fb82e72396076c0008559243a039c01482e70b8208740008559243a0bac4c8869d131d087610e82f705cd08761738001228a0fbc9678559243a472c2e0802905d607dc10e834b22ee170c6b590a50681087630091cb03b6156490e88310ab248748e581db259e170c1c691291e120a6410e432994ba16fc59542f7a396076c00081f70ab2487407342eb966216fc53142e78b4e4762172c473184909be57991011675093664d8e08843b3fdc8698a42819f29642dc8b388003000448180ce823702b4073d1011485033e00091cb03b600a40fb80ad019e44044c440cf8b7244044aa40ad934216e44ab40018b820002035c48b04d9000601480ad019e00046068b2500d61bfc5d54001819e02b4000802901ce046c59a853f0dfe1f2208dc0cf1466000405680cf01ce046c01483e10c621dd43be8729043a47bc91f86ff179a11cc5d9421d8dfe2f0a08dc029167e046c7bc416386aa093208dc7750efa1ca48f7923f169211cc59640e780d61c4408d8162819f169c1d840ad81ce033c0568029043a))) (q (q (ReplayFast.packedGroup 6 0x1adc0fe81fb1f5a4b1c1f7857483c703fc18d832a832f13f46c040d189224a8a063c5b511e902b665492eb121d018e053933504d9016e02d89a1015a018c239805b086102b602d800103661b4c772406380b606143d7405b8002181c02d862d0ee61bbc3ba87290df2018c25c80c701a202b40cb81e305ca3e4c1e4820d08e620b43e78a8705460d6c14a907f0912456c170420d83ee15f42ad92031f26129c25d92e70e39078e063805b015a034400086070c5a1dfc3899343036641fc1ca83591372382433681cf257613820cbc05b015a0004303862d0ee63dec03181970f7506f60d98ee4832f0bcc3a085090db228f2068c0c70002181c02d862d0eea1b9c4c48fe50f0e438a063c05b00c602b434e8185018e0344239902e81a307bc07882730002181c316877f0e264d0c832839506b228f430f81bb0bd61974047852d0a0d031e34e80ad0c0e016c06880010c5a1df43a788d51b22289a056c9cf00b71a740cb81f70b0215f40b181850002018c90185b90b6e257c0ef8f8f08e6178c2f781f7057215940d9928726023d9c7338ef904423b9406380ad00b600e495d881904a2078c42d8f230d8206f432f840123d907660c28396832f478c0cb816309160ca20cbc5b51eee1dd437381970942455c7f28984832f065c7d341bb8c7a43ea0cbc69d23c6058c194816300c633bc1bf4143a2ae3f92031c1431342050c508869d032e07dc0a18063140a49043c14197a3c6050c34e8163032e0004182862d0ee61f344f1419780c6050c34e8163139e065c00083050c5a1df4355877503de0d5473884790f0a08c4787806502623a7c16d82dd1eb206ec19c893718b20b4c0cc833c8377120c08b8769129a15444a3419780020c1431687730dde07bc4978c35264a2e0c38e80e908f207620a1c063028606ec34e8163041a065c00083050c5a1dd43948f93079249fc7b3800309b616e47e38a5a89b72ccc2038b36868b16d459a41698906181c0b441bb83763ddc3ba87290d3a065c1068f93079216e419acfc712c508360cb91e283771a740b18063028600040cb81bb1f2649fc7b385b914f62a542038a9a8377018c54c81978d3a058c19481438002050c34e81630376065c19a81df83ee450a0cbc143032e16dc59441978002050c34e8163068a06ec182862d0eea1ca40cb833483770ae412a81ef1ce21e1477c8f0f1e6a06ec13c820d0d921b0c2da81de868b050c031899682871a740a18345030a07dc8a185b90b6e2a2225dc0ad0bc10d16290814380c61a740b181431eee1dd43948001068a065c2418f770eea181c25d84db05464bd40b885531289136e2da890689773ddc3ba87290b6a401407485b90e3a07bc474434588e21f120cbc3451f25064e2dc88da82d315540b884070b1e0b6c67b41438002045c0988e9e814b399c6ff813d1dc9018e0b4814307c618ac00086af014a018c0d986d30325050e03189a10f5e018e0b486af0002018c1f188610286065c1cbc5b912b5065e31580a503660f8c7c98581064a076c76791010d95064e7678f930649050e000816900c618ac35780a503664d0c767832503ee11b2052c3e309b616041158f4a80c7029403191da814b28bc03187810d5e0c140b480631422109c000862d0efe1c4c3be86ab014a4d0c1cb839506c24ca400081172292050c01685bd0f2d02960318a11265214fc00081171d3d018e0c9862b00021abc0b487db014a018c1928a0f032e06cc3718ece832f168446841938b6a0292031c35503de450409780630f3616d4489811701a206cc3718e7280c707bc1aa83050c5a1dec3ab84bb0a421fbc2da88d1228204bc316877d0d56045c03181b30dc639da031c117084e018c73c80e9229205040c98197005e1fc420647ef8aaa102c2c545218b6a283a25dc55509750296052862b064a05a423c8520814b0d540f79141025e029448b80d103664d0c73940a583de2844068934320fe000446a80a513711f6e3578a350b6a28b23cdc5b517851e1e4c4896d23c244043ed81db01d215148e04169800205a431583251e9514860d993431d9505a63c3879b03ee05440b48a60886316dc52b41698d5e0c143c3879b03ee05443ff8809000218b43b987330ef61c8c0b489c9139a271446192430a4210c20b4c7ff03661fbc3cd81f70f0e1abc18280010c5a05a42be8ee5104a3d9c203880d14191ffe3cd81f702a21e1c3ff88088f7706cc3dd47ef8f3607dc0a887870fde20220a8c1511b5d1ffe3c387ef08e647320b4c1f70eea1be44b58169136e0d3438e914102021a242be47ef8d5e0c14000862d0f9a1dca3e7cb7b14dd05460a885448f9b1ccc46a8a351422045c20384c50b9e148a290c521138d1e6e3cd87c98f9206cc00085b50dc63b923e4c1b300021eee9a18ee48f371e1c19a878723b61abc18280010c5a1dcc37789cf11aa284451793250b7626e425389f48f0f06143158787064a1e6c0d987091d951b4e36989908f371e6c75a47af8b6a26723cdc5fb0a0236041d886af060a000431687730dde1e6c2da88d1141e272c99289b48f370004316877b0eae28bc5088a35080e4c3a3c3c6af065103461aa85fb0a023604970838701a107ee1aa91410d4215fc2f881fa877f10841df84ae814b02948a4460b8be6182a110c55904411de631f8fe2878b17bc1e247558c8a) (ReplayFast.packedGroup 6 0x17c4073857e82f307bc32d92ee82ef3eac6824147859e179c2f992bd0bfa1c0c0b48227014e30e41ae88372586294a0a2c5bb124d03d60bb8342813305144a7406786a20c5c0a98067073e11ec1be406786a2019c6cf829480cf0a5403382950a7a0d4418b8179227e1a1c439900103ce03d404c8c251d1a009a04cc2d3052a0d4418b8179200203d40a98639227e0b5c03d813502f614c416e820108e20e9404c814705b10b7618b817905b700a47a542d3852a1dbc0bc42c9a1e631c20bcc29502a601ec18b817909490a560a9847902a60d4418b838307490836298820c84ff0f5420a843a84bb16ec610423b8b72322a10ec53509e908361008f4883d7105c40883c10c5207ac2fa4201985e465463a850b18d1078e2da894882d3428403e803f05a9054e18b927b03c60d440b4815283fb347426b41fb816e1c820f6d0c318f9078e18b81a303c507ae36680a283c70c5c1a883b91b69076634792e50d1504ee26f8dfa821b043409e813b1c71070601183f6837737fc74f8ee51c663af409d8cd282a739ac0a941b1a5fa37320d6cf592172323a0d0c4c709650676282846482a7054c16a41959dca37fc09d8e9e82fb01341fb4171835a17aa0b4c31906a20e9435e839e82cf008c00c810482bf029c0d84095812a029c3d941458b7223ba08ec73d17e609fc603405f8c16017a084c5b516a503fe07f8f3a807b154c01e40ff9bce10ac79f40fb88060b52069c6ad02890336313812703d50186310806081530f8c11d406fa0e61a6c3464039843e087413940098012268400485b912ae061401c40638a8a36bc02dc0f701fa1a2201cc7af00130024037825100b50026004806f0aca00044c48063139e26e4303862f0eea1b9c8e3877f0e261be4164803880c7016c004806300de262430380010c5e0a6c84e80e90eea1b9c8e381db0e5225b42df89f50a8a28140698a1d0152057c0848a1080df00248f080638012181c02d800101fe05c41aa806303fa01bc0fd84b501d203d407d86a10792033431787750df21ca427684a9170503360378001177a22a4100406380b605c4031817104aa002402d813502ce05a40f18607000218bc3b986ef0eea1be45178a0513720a8c1ad82951ee64bdc20e82e11fda03340e0870b0239059e004817101fe181c02d800117aa05a45b4817d177a10743168bc50eea1dcc37c8f7b032a2f2427f849703762f7c1b5909702ce369c32a41958e5206720becbd10a0a07b45e28f790ee63dec0dd932f17bd05a60b481708073181c317877f0e261dd437c8df30536427401c835b1ee62d7c1c94171801203fc23986070002273c317877f0e261dd437c89891be6289c0b88001131237cc0ed834f0d2a0e84136417193720d6c7b9907f0726066c5b0405389f6014a07fc185001240ba054c48301523f1a069c485183602a654683c9034100260ec800101fe002425c805b026a083488780a904ba16e44b086070c5e1dcc377877512b21be41ad829520fe05f437c860705460a540ca82e101a6121465b40a9841a03fc0ec800900b6097405482db00020b4c2dc817112a90b4e2e085b905a625ac4aa925f12c90b4e27f82d285b7443c8e942d3860614b484c425d830a08320b8c6070c5e1dd43738df31fca03a40b8860704ba18ba0b8c1db23960a6c51c8171090a2884084815e841b476c169800100b6002407f81d9041a07b4303862f0eea43f47d385b5143226d42428194841b03c4303862f0eea1be42da89b5041a13b2169c05b096a000400480ff03b216d416986ff14650b4e07885c50156023c139820d83b637cc4c241fb83fa0b4c0fd85f12469080607480fb041907ee0fe82d30d4e17c427841ed8a0a4c9a0cbc48f100d03fe8e6818522a901be07f81fa80c70c6c03185ed20ad0026004806f03b2016c1288196815307dc0544197a3b612d430380010c5e1dd42da8a01141e120c4da81958c0e39142d792f482d312d402d400980de016c07f8169032a054428283e903da0804004419580b601bc0b480ff03f647320b4c06f00b6078c8ed406f832a01bc0cb82db08e20b7430380010c5e1dd439485b9148a291c0b482e5a6223f1a16ec607000218bc3ba87291be6076c2c083c90b720cd44b042db830a01ba0cbc06f032e06540378607000218bc3ba8df303b616e42db8581030a0f241eb8a8882d3181c000862f0ee61ccc3bd87570b72291452681691481065e0c28a42832b0654037819707d245144bf89870aaa11c42918978832f25ec0cac06f0c0e000431787750dce37cc7f281db01d2065466885ef0af906560008df303b601bc303862f0eea1b9c7f280e90a8a16dc4f586070b6e00046f981db00de472c236862f0eea1b9c7f280e90a8a0a6c0cb89d513de27cc4f685550329065e30381d90b6e16e40008df303b601bc31787750dce3f9407485450bf213f496380d102ce0b6c0cb895e85b7181c31787750df20a542db89aa80df01bc08cc47322a902ce1b1811905c101be03781d90b6a283c00083b10c0e18bc3b98f7b0b6a288c2da9219016616d451682938aaa148a037c1d90002016c09a842700f611c461282550c0e37fc79a80b700de19fc684829306c209e4173914e83b3076445240638bfa0d5419584b503de415c7c180fb04e6018c04a4251877607dc3b0420d81ea12a41e486a083f7)) (q (ReplayFast.packedGroup 6 0x27c2167d31d251e04b2166c4b100e212bc40d8102858f2bbc7f28b34830715940c1415b8622056a068c4fd01a1074601181d0858b17ec91442c38c961d52009c49300250aae8708fdc81bb123c06e42a9818611fa11dc50102ca08ea153c4871d410a8e0c28168852b08842be416982d216e48e0427f8002096e1888f4a82c7073c78382f8803b058c00e4253891e189c093924e84a317e42be85e90c9907de2478dbd00e207da11dce6910f6123c0fbd135101e040a0f3c3732569053618683a3029a42020efc37b073d06c600f8a4282f71b9c9034169a39225b20b3c52d1f9d058e89a867082a3096c67a40a784da47440538252828f128c543410594be16fc596409596ca0122045c6890709019e8b484eb0cb901260e58d20803f058c00f403d809209ca00fc01f1ffe019a00fc03d069a019c43981e70bfa0a9c3208307200244fc00f8fe302f5019e00f87ed011500f601e808b227e025403381f7037d019e01e808b227e02540df803d011605440a3801f060e019c2be92d10bc605a410d8805020a03541c492ca82a300f4045913f060e059a0a3c03d0116007c0a3913f04fd051e0fb8150807b00f40a390571ce20aa48914147812a06c401e8095028e06fa0d8c251037d059e04a8167037d051e00f81f703be4b440a3403d803e0c1c01e8471065100f6183863d003e02542fe823b03ce07dc16382c303620a54134847100790a5674684970ac642ca0d8c23b03ee0c6c183801f012a019c23981b0847708ec13fc095037d09361b6823083632af40d842498e6a131211dc31b060e15f47c985c50aba0db476140e7844e039c03e41ef844e0be200fc23b0492007c7ff81ee84933e740f7c23b012a2a440f78355237900f61d889a3146e26ec5038a1f147628c430882a3090a00f211dc23b060e0dfa11dc31d012a2a420d8cbd7036231e20fac0270d3e035426a41eda44a07ae022909283b3383470d8dbf1c26381c1cc8e2082ff074c72140e79e4e0bea04ac0e7012a0b6a0bcca930fc505a61528db105fe325c116412f8332259a084c64b08c9025603383070011022e084808b03ee15f42f4912502d202541944109803e0c7403380091522019c00f831d02d2022c0fb800917c244942c083870636077c7c787431eb23d4c216836d1be1022e033808b02d2007c18e812e8117022c0338169070e007c18d831d0bfa039c0bc81ef06aa09cc23c91670d6a3e0c01d408b80ce007c18e816900122f8418d808b021232040ec82391ce22b02084c067003e0c7400481ed0116019c00f831d02d200245f0831b02fe05e473882390012235c0cc83950e1a1be443a810882ff019c00f831d02d200240bf408b80ce007c18e808a83b32e7c4a98b5d03321bdc7b941b192922d4c5ca86e118bd06864e881991451060e61391a482d305a4153834d245505ee4808fc082d3019c00f82a7069a190418d85fd02d205ec0f7871d04e6011417b84ab0f1208c42388c9c82f744940bcc0670012007c18e81be82d30a9c320801f063617f40bc81ef02d24c1c38e9167008a08c42cc87890b2612ac177417980ce0d3415385c323ea002400f831d1ad6472c0df409583ee450c2fe835510c21f5c1f385ef0bc609cc04a826c82d30924738408b8012022a084c10916b1043608681b11b89059e0fb857d0be20b4202fc05f1bda10b47a6405f885e10a46f7401f80ce007c1a683870c76017a0a3d01900fa08da080d01900f903ee11d8ab881f316d464540a38c1a194c991878c803f007c05184b500ce093207acc41186e30ac61d40a381ea415c2f3863701ea415c2f685fd01463e0c08040a381ea0cac00f81ef20ae0aa42f385f300ce0e1c07d810101f239c40a3800921ce028c1168149249d051e033812f80122f82051c5310145040607a81ef237903d607a841123c503ee0fa90b081eb019c07a81f7013503e674685fe81eb0b342f8857d01ce06fa04dc009037d007e00f809b054e415c2d3409b8c76026a073c0670011026e033817880bf00240a3401f803e11e402f81f503de079c00f80670c76026c07d82cf01f2039c11983d5240a03d2073c01f00be019c0f381ef03ea18ec04d80fb059e039c02f81ef003e079c0fa863b013603ec16780f90c62123c67783d5082a481498085e308a60f1a07dc2c50872068204dc09b059e17f4119850d00260f5413f91cf03d610ea073c38704660f5490285310c7600245f080a384023d5a04dc2c5084a068202fc01f059a17cc37a91bd003e0b342f985f11b321bd4612401f803e030c0b4401f803e210c0f382a720ae019c1c5823503064bfa00fd2ef003e0b3c2f3863700ce007c02f91b90529017e16782ab03b234d200fc01f00be07dc07d858080bf007c0b3817d0c76019c1c383b100122f847a78df1085e3d6200fc09b00be007c167405f81361404033838701f2040409784af00be039c1fa83b7014640e40bcc009070e051e5f08f3881cf039c6bb412f8be6169202fc3d900bd026e0bc809b025e0a9c2d3412f80ce002431d83871e722c648d1409b8136210c95e81e703ee07d416982328137019c0d983870c7605ec16a82cf034207d42f985ed0bce0aac2ba83b500264a1c14a809b025e051a0bdc10101f205ec0f381f70ace0b4e28682d282f7040416685f30aea05ec169c01318490a56004809882f7) (ReplayFast.packedGroup 6 0xa486f417583e640aa0b8cb05030a01868f48a4880a7399c79a8dff1eb21a4477240378b82014c030852909f6090c01b801f02e20a342f587b101820e3201bc01f0a5213ec32e85e509e61e9c01b817500461e82056c0ad12ed05c60b8805286eb000407c43499dba3b5c2158ddc868f16d448442b38116115a103c01f004907363e982dc833b11f423c8c9d00fa428400b9306800b3d547958df11ea63c0c233800482e711cc151409b9a7a15f2047c55b0afd022e103809b0116023c31f84ff072e05cc00c932d1ade0d1c8a983b708ee0e641848fbe8137081c0478173011618fc27f8397003211cc15985fb221247ec0ce86650fda073429a85890c32026a103c08b011e18fc27f839702e6006401b8207056711c4829866908c905ce27f817323660cca0b9c08f011607a47eb827d011607e42a6833302e60d22045c2370bf215f42c092d10bde17c42f1855d011605cc41c8d60849b0214233837e848f15dc1324237811e091c27f823705661f64145822f046242fc232824d06460c4404d42b389fe454c2ef826506ea1f6211bc2470c7e13fc1cb844d006e13bc1db83a1002e0acc8ff86b3046d0ede01b85e706930d243fb86b2874313fc123863f072e00dc27783470fee0e821a3c6490bbe0d1a1d0c1ff0c7e13fc1cb80370786023c8a985f5055a0e667ee809a872f17f48c2424788ee1b52047c4ff069e18fc32682470bbe0d3c1388405011e14421c9c3291cb1091e12387d88337418c3294193803e2b12063c19b0a8500964c480c7131206140c94019804a0064101435f86be0daa1c5d247152e061461e414b829649a21c1c54908fd0dfe3b6871b0db50de626e8f8882d7156466640af82d602ba1b1c1070206036c25742f9803e040a0f3c5a905f216aa044c679208602220a8cced19d6193209cc1e7073d04de09c815081f70ab409b40f981f6061407c8c8286a30c2c8764329a2ae0b7420f42418a262d1c1204319884e108a0e9c01f204505fe0e9817e860f005c41f42f980520b7217bc4dd0a610b7e013856925010b6e30682df25263fc20b7c0ed02de0b26373872905910ade15b8a7d204a06145fb42c9857a174c8f942b78b722fe214ec3210d75092e31790df049509e660a8baf06be2dca125c603182108de2a68348845b233c46588d91e6e232210fc46b000902f605e917c842b192c139411b842a046c63041df83be10a42178dd6843b144c241824124e61e2c3c787290e9e38f48024217856e3ea2002c0b704f2001210ac11b0591084e9358d0483bf3b4c2168dd4838300540e041d7865210820c5d143054504b6864822e81fb0c2c16d40e18c960ee2064c545054502c6185835480eb01d423c80b080eb01d4083830b0c7201d472c8f4b0052107a03ac0b1019201d418580fd0c42077c1bd82f70c960ff407082b101aa0bf207ec0b10d32084a070c5fb00ea1bb410b80e10961032605880c9061618841bd879d01eb086c13040e18bca0c1a064c0c90d3202c2064c30b046a0c2c05880e101ea3ce47928e830316041c7418de705ae46e472c86cf0192075a07ac30b01623a9c18580e12222085c2d88351046d038618585b10746109c409915d025a038410e853101fa3d2479c8f251bce3abc72c818f12620a7405b827b010200b4076840d127611a407a40fd861616c41d1812d01c2457425840b1861602c4310837b0f3a086c3db40b181fa02c41bc853881fb02c43d6830b042a01f400a812d01fa0be210ac0b106163a9c3d680fd05f208b40968021002a080a07ec21b015502c6185838f05ae0c648b38e1d04260de41b988b91d9602c41bf85830c4a087c17b8eff042a0954792827901f90856185838f05ae092c7898215216e1b7c4198f2484270c2c109431986160d8c18c837906ff1f64818436b80523e021b1c30b1dc505662b48027075240b40ac435d86a601aa175d13522c901ae175806a8673227c20a86d085f70ce4138403380660bea0acc2b102b103ce28080f280b7366402d90f48667480c9688332831b18940c6914486b7011c363418d843e06321aac5c506f61eda031c06305450d46101876b23ed0cf61ed83ed0ad10cd61a981de8657123c5ff80f283a7380c0e9825f1c990ca689a8bfc863b43e4570431ba26a1d32109c21306330e8c0af85c6862f457c22a41e784e209cc0e481e686070f4418143078bde17cc3b2430587a22b92167c2b101aa0b3a181c4070c1e3f1c3968757261d0bfe0ea826c833b424c0ce42cf843e479a148c2af2029056624d815880e733bc282816480a301cc0284213843e189416740fd84260a42028c09101fa0fac02842fb8712444217bc021055e085c95942f384da439c11642ef8396009a173c1511c390b7616e800885c3154429142dd8002007c2da82dd05a2477c1708505131244242fd8fb316b6307c5ce862f1be644743ba80e90ad636f497a8c672426121c63942e1a3be262417082dd147a0ddc50285cb0f52438a170c6330eea477c4c482dd147a1b9c1a982d11372432c0ed86950bd50b762da801f13420b448ef898906a6437c3ba86f90dce37cc7f281db0fbe1a5411c88751372442487185770f510b6623982d085ab012c65c810285a703c41ab40a7814e09ca033c3810c420ab468982d300ce3dc2169c5fb07021884156848f1a26192c7ec42d18546)))) (q (q (q (ReplayFast.packedGroup 6 0xe201ecd8304561ac201cc01501e2104c01c4023802a07c401180f104d2123c03585fb004641cc0c283f5004e00f406d82f8807b123c03585fb004641cc0c283f51ee100e61a8830b017a04e2011c015091e190c8fc8039007a008c02181a3044a00e42af803c8087089c342403d8bd2189c8949131232d00e6321848f083612bc00f863f0c7a00e4299848f002a190c8fc85e900d6189c2ea81e503e900e624780150c8647e401381a11cd1009e0c2806b091e227c43e803d004e106c01c863d0c7e190c8948533095e413c23084c88073227c24785fb042248e2013c89f0bf605947d5864322dd005601c8027002a00f6021816b0671009e01c812700d6189c078848f0bf63dc4257864304da04cc0ea86d0802b005401c889f030a03c45b1881b076a00f401340158072049c2478cef032e33241f58014807300e4021848f008a12bc03881b8808b00e40218cef030a01ac31380f1091e17ec321850109fa12b468080a700ce0114026c01f25d10116299931a80870614035862701e2123c2fd8dbd02023dc41f9864307ca010c140815e807301140788038808b0b44078848f0bf6189c02680450e9a06140358d0105fe158a026c0f103a1011602281e100d601bc68080f1030a07bc026806b00de34040f0856100ad07be01c856283c301ac037804d0c4e17ec09941c7816a1c82037c04d002a123c32184ae802b03c40c2806b0c4e123c26b910b076a3eac1fa80150c7a18fc894826d050a11d42994015891e17ec00a806e809b071c02681b883a319041e540a785fe029a0e3d20503820b442828674838304a417c41b9803e068600a810282bf158c02482fe80d7068403582af055a03c40dc815f024e065c18887990566029c17d817e82bf06e415282b10206057c16841b99ee206866af82ad01e209cc7cc827082bf03c42478091230e012c139406b8bda03c42fd904702be17b40788269055a1b9499a806a82bf17b40788269055a0c2c19a889b04a6057c99a835c82ff08ac0f74045808a03c43b3410187aa3dc207ac2bb02e1036e09482b1091e189c33384af0c86340406d859103a1036e24784af0c8604a42fd83a70fc9010e3138129086a199a00ac01f0086005408383df05a103060d088d68087005424d81290562008c313801f020e17ec256866703ee0b3c18587b91a49005601080230da203047e281c1002a472c0e84015856200540108043062248e411381a281830ac407a9238808717e419e8579075100fe3f682a2806b00a43194017802e0a2c2954017844e005c42a87ab06f64ac200bc229002e03041d240178086005c1458222802f0d4c1a58e2b007e08a400f822720b60e3c00b81b9038e040485f80db1c0605fc7238e531c9e396c01a88330dbe1b140f085730872395a06dc64b06520db425b4043843200fc32580430452007c11380da808712dc02186ec81b7472c82d8392807f08a400f803f01b643ac1d282c306da0672106c6730419036e01f801f0512036c08142898512192c161836d095d0a2611480c181820e7c14480aa870712dc01f819c86370e0c18d4387917e265c0768972870744d47d5431b8636041a1b1c3f922950c6620383191d2a1e9473043578b6a318a1a4cdcb1bfa12fc6fb40d986920d4c0d9835719a2124c24a80d886af0d241a981b308f2191432590fb0096040c0ce81f308e6206a1a4c357069219141a990830c9643ec0ce8017069e48321abc349069e0d4c84181b308f205cc2398b6324190d261a990d6868f14bc8d64333a1aa26ca192c333064a0d1c2dc8480868f2a845534333954a16e463f43258a26143c629857a863b1d2c6c8431b891e4c02097c8bb025e256a15bd0cb13650ace0e18c9c853b007c19241ed83da0d1c4834217805218ba0f6c18511ba16e448440c98b6a23442da801f00020a7437385b903da061401288e911ba432c62581db01d2032480641ed803e0b4404585b5053a16e439482b311d2085c0f688e3201a44320f6c08b0a0a0c6c24e83e903d90ace2da818511a10a763009008842f16e4473419d86c612da02fc05f08e6238202fc05f0a02159423982b900fb3844166405f8aca0ae4148829d08e60fc47ff863508fa017c3258a6b084634148b3876700f9017e31a856507e20a4433085f71b020bd447b83871ea20674383805f0846165c10b4291923a16e446f8251830a0ec20efc1df0691092e159845081773d7405d41fd818a0e0a0b5c3110521039e02080e6826712640fe40dd86020372059c6130165047639885d324d9042600183b104a23ffc084818507920c741f483ed07b61d0c15686410bf205cc3e9808b0666279c099811d02d6063208ec9e7023a04a409182b68267090c3b98f7b0eea1ca437380e91ff22fa444c8be6823b17e4014824b0ee63dec09981730c06279c01086510a1204747d1815882130ec4084831d830a2022084c3b100060944156831d0ab2156c96882b310c2424c084922a863b3f2c1d842b785720adc18e802904961df43a787750e5223148b8838b17460664759431d980a30545d78bef123e0c7434042519ffe061412891450b02076c1c6835715090e36000824b0eea1b9c8658b710b72299a128c25103b606144f3895d06ae000494685b916e10d5e7ff840e84a3061415c866b06ae202422f825080070ec40c280028487) (ReplayFast.packedGroup 6 0x3402340698b32088a006c46904aa0034798806b1c5a02fc03f8cd91cc63d540348edf0c9e3c7412b835b1de901a6234809d013e02845e5813d00d23ae433b867d0e021afc6a281a5064e145c1b7407f84aa01ac0f58e2c80d7095412f82591dea35bc78e400d88d611a4040809f001a36dc6b68d7d0bb609547dd905d1072335c12f80851ade34ca006c46b08d20204284806b0b360032035c08722d900367dd825520ba0ef400680650b22165c04485f30b2a020c961807f0d0601ac071805324aa0c7c00089d0811345b42c885971f7600342fa84712039011e2348e9b00ca09540238e8081070a1c5b5404f80ca11a412a804f1d023a6c023c0831cfe096412b8e07008e39e2027c06508d2022412a8f4501064b0c7768047808e013a044c00d08d2022479880951e3a0a1c67e80c5017e3b7c716839100de3d545388e62812b36ac1c7825904ae38b477a80bf19b23d541c88edf029e328a044c25520ba022470d8f3510720004796842f0b7a16b2044c46b08d2020412a826320ba20e48b68e331c4a00042178d510cfe1d142d58583010f11c41fd4085810e3ba412c8f19240a354433b8443010a077406a814a810b13746ac91611d5201ac0a7806f1d89020e6b78c86810309547b18f2f010238a412f82591de635bc78d408184aa417203fc2e901be04aa03bc58303cd01be044806880d74aec40982e92299019e0b88b1301e9013662182a2808302644a7818503c500e611586a30596041c2568579060e05cc025810301ae17ec6838a9f226a03a4948804107c615e41f481f3045614340858225007218743108d8503ae0a741ce838f0cae06ec00088d7142603e44f284070692467418c40398a1a17ec0269153053a06cc16b81c5199e06b48db802909f200e410085311ed90136286810b01a214c40268447053a0e3c7d48b1b037600042228f6d13c9013629885fb03ae18a416b830b038a06cc0d692a9000211147b6827880830f8c2bc83e90c460b148184021804216d43fc40218ff2008400080410ebe1ddc319404180de1fcc0268067004201041c780090c4a0004042807f010617e48e585c300ee1904156806b062e3c7c71782671ad501de0108001010a020c82691b71e3d01ae31f8559013645148e585f9004201041c780090c4a00040428083055a2d941c2845103923c7a026c02100820e3c004806b00de1fcc0408085010601dc2a785c90b9e174410b87750dce1be439d80950bf2472c02681db013609f4273868d06620aec04b808b0d4a205204bc01f104502560208081010a020c4598c311092022c44e871f09d22214908889480ef021404185b280d717043f9806b0eea1d743fc806f810a020c626406b80420004319404180420104035824300de2002035c06b010a01fc0418185240601dc7eb8e1920ba3c7a03bc001004101ae01082dd008201aa037c021005201042e091510fe501ae41d8607000218bc01040418faa1dd4020801f0fe201ac3e386f91c4e1f42035c1cd0041019e2db88768083010415185f922a600840248001010a01fc2318e2e80933e5c12540418fa2007c3ba86f91c4e1f1a010c04100421f0a020c04900821fac3fc85b502e61fc2020c8010ff201043f38081010a139439f87590ffa020c03740418082007c3e34049a3261ff2020c0490fa20d3c44d80410faa019c40080370fd61ff430a87dd02de1e7c8bc87fc8093019c02083271002007c3e38e270df61ba4024806b0fba03b43cf80770f96471c04a85d90fc102560ed872b0906495c7e3854f0ad60f242bf87f080ef0c543fe406b803e1f1c8fe804880cf019c035406f989a29ac3f9406b8102021404187d10ff201ac37e87590b6a31343f887f323962a3c0ed843d0f8d01ae020808101061f4419787d480cf019c3fc87fd0b6e16d40ba887680cf0d3c3fe804d09fe40e202bc0ed0715013e22e9032809b40b429b40499b5a389a020d05b0ff900862dc87f8802f04d400b802106962ddc1d24021802e0d2c3ad8608802f01242e080e1009a1aec31d813506da030c8a28017045e49f4020801908e211e421b820308a2008491d82830bca14d4279820c802f013409a8016809b012411a85c100ee354c35e8846809301242528cc706aa171a024c135009e0e3c31d86bb0092015c2388097009a089c77f84371e96161479f4057826a019c09a804f802e08ba026c0f900023ca470f8f15226e09dc4198a6d156e1b7c36e823f216e410c1078eff044e11047774049839e04b2022c02521aa07b2021c33302e100e60848ae0804f33bc1684015891e189c0358185002a009c0118039009e010c2f481b90ba9010e00a85fb00d6061401380230072189c24781cb012a0e9c09486968073344c7b8864300963404026848f03820e9a011c023004e00540c28ffb00d6189c24785fb0072010c68081cb009202540ff83c10602015c022806781864282022c4b9036601147678deb1e863d1c0e38f3c80af00e401385fb091e189c0358185002a008c7fd8043012a0c0468080490782072c0ff822b036612e402287091dc2377476b8edd03f63b22022c1b3005203040ef83b08087189c00f823b0366010c11586d7007a00a406040438c7a190407381a28073008c0138153047600e418583511172068a01cc027002a06140358627091e17ec680809525d2)) (q (ReplayFast.packedGroup 6 0x26c2be8fcb03d2076c1e48669086601840468043000218cc3be874f0a7614242a18839079201bc8808a43065a117c279406f800218cc3ba87290012033c254871700de0c7c70f40618c661dd43738061238e266a046c04509120e2c44c826e810b027c036407780322c72036c00923c60b4401b82dd00da054c3888a3314461c3c0218353242600dc16e915714663fdc3ba86e70e520b1c8868043000e1de2036c2dd006e28cc00082dd133a0b4402a9115136901ae1e8800280ab001c2814043943a16d42dc8a19030a2592016c01f00d5006616b8008801b007c58640079afa001c00685f90bee34cc06d8db6800f08ac003400d800236da003c019001a191c2ee8471000e0ad427c4007801a11e400385330fd2003200cc00d000e00b400c847926610066003802d0032175c2ee823d09ad00b6016800d08f61b52016c0190bb6175c02a859f0bee00b46578c9f008632ea016c6490bbe003400c85db0bae01542cf80070d660d0421386470bf217ec2fe806d08f611c40558275046210fc12a8d2f1ada1e5c0168cdf02a2038c187406d800e19242ef800d0032176c2eb80550b3e1acc1a080770bee11ec2f5806d1ace35d40218d3880db003423c80070a6a12e400c8055016e01b46a18d410e42351a03bc02d006234bc671406d801a11c421385f9081209546124055801a11ec88d4019996a003400c8435001a11ec0038d9b1ada33ec6db8d51016e19fc2888d091b1609ec3b682971a3e0e3c295849f051604d41d98d4a8033001c266800d08f611e42f58534801b32d400385f90bf6003400c8d6d1b360fc45c483b51a5a116466b817d20a633ec67380e71a65006606f8002801b369400c8002800f32d40038003001a369400cc42d1b6d00360038003196a03846b68007196a17e42fd83f108c20ed4414845902fa414c6998cd719ce023403782750e32347a003c019001a11c42138d7d196a01542fc85fb0bfa36cc6b68d8b1b4a02dc13d818f08d6021433b843b1b6e091490a821f00da001c01081351a9600b425f8d1f18b611bc66e400d801a00661468260801b362c21a8d9b1b6e35b465a8031001a36cc0c785d70cba177426a847108f2109c32385f90bf617f405b827b1aa205b404a867f04aa11a43a280770032204469884f30ae6046a006c43508f211ec6be8cb519b200346b88d9d1b76363c05b827b1aa219fc68482970eda0e3c691814f036d003665a8d7d08f611e407a800d075e3452006ccb5021e109c0c78101006235b405b827b0f2e003404a4101886a366a07ac4351b3635b46db8d5119b219fc4108d8a81cf097c09b40e399ca161466f40e19b36037e2178db681b715c451840438b0a0dd2001c3b1000a09441d8800305ae007c01f80430b720424520404382122622001c0db07620004021800902a6000c4ae85b913121a4c6f940db89a606143a140b1808a464c6234045816201142b28043006a1dd439485c1003e16d42dd8989146a27d444488d508e20ec43a9830306764bb450840b1822a011601f8a0105ea00fc00f8043006a28bc3b985c1145a26148aa86030aaa222423888d10762011414992ed141d011600f8985143212147508045136901e60b88ccb136501161c080fb068d010e01b8008803300641b14037807e0bd401b8001063e3d2a01bc01f01620b742e08079000218b43ba86e714461df43a787730e6600dc31580450a86179430f81912306010c0748329017f3324168404581620b7400f85c100f218b43ba877d0dce1d3c5118a9d0a1219741be80bf018638cc6ff85431b42261403790aa808701148558043158e2bfc9218af8806f0b4401f803723c60d4c2f585c520d2413434a4037807e0d2c1bb80e1006e38541438d6b046e0b4201bc03702ce000401f837706960cfc16e8525003e142406d91810c5a06443ba86e701bd038600080e081bf226c06f40e186ee46043d4834b067e059c01f8037003e484c070864f1c29038616e85250c5a1dd437381910a12037e7e68171127e0e2c5858b4881b70c7c65040d1937216e44ac40cb9dfa032a002d193000a05cc31a8534800b29ac7ee85e31f963e3c31d902b045618d48688fff232604c445181731552416c0db8839256205d455782250c5615940ec8005035a034421385ad1bca37646fc824d1bed034631a90d11ffe29ac8c9813102e62aa482d81b70c7640ac1158fdd0bc63f2c41c8f8f003e179423f845f20fa13cc08391b5052224c47b64005800a3d6205ec2b702e102ee86589bc814f0d5c62e8185154616e463140a19eb600fc62780a10ee207cc5dd40a1814e0e2c5e080bd0a262edc2878bb90a1202ec5df80a10ee200245dd86270546450c04584ff218235148a340bd81762efc1b88bc081771dc45dd8bbd02ea29d2053c1731eb502865de8a750b6a062204fc3ff054502760b982a8809b06344819217013a00d43ba86e70ab201340ed82bb0ba63d7439491450792051a04ec559013a36640c6409d8176007c2e0803502e605c43ba8729013a262491185b715cd027657d82e515e502660448336804300841bf40078042001a04bc02120910256010840c80b3008402c40898042198a043c0212205021601087148107120c289870481032b641e7830480ff07cc0c5406383e6018a035c321002d013e07682c8808f42ec228400d809e) (ReplayFast.packedGroup 6 0x36a00ec3ff00110036248804280030004004910905a1000607e800900c2000403b800d01523092000c03700c200cc000800907c63e2c87085e101aa0372000c0330012018402d803707c200240308033000218b43ba86e70316076c1f18077001a007c00e8067157e0c948ee4033801a01dc612400d801a008603b82d0801b0d4c00f803506161dd437c80330a4e01540ed800d04da0bcc11c90e7029a0d64665804900f1003601985270042002400a8037003e01cc57c800d008a05c202ac0330a4e008401a87750dce002400a8037003e01cc05e804921962be4022800c809300cc0108009002a00dc0398b85172e011684383590f5100ce010830b0012005400f8d7f00e90086185800909ee018c0f980e326190026004818500910026004807311a2037c4448073140100260248185006600840398a2f001201140398a328013002400080550232033a02ac035009201cc04a9155136a022c1a782ad01c900ce18f86bb00910086024818500ba01240228073189201b4019802106d62d9c02a8c1680430174039806d00660c440228c49071600841b5835901f62d9a019c05d00da0c4402483530a4e0e2c010803324c10086039806d0052011462492e3006a1df43a788811866421c75980211e490176024871108f2012403f807317760114624838b00de01749118c3280df0114039804900fe312437f8b348093012406f91e305ae039c0ed91008093000406f80f5006a1dd4373872923aa01bc0ed808700920f2415d85d30945021e01a87750dce01bc0ed80df003e1c5c160404981ea00d43ba86e701be01bc0ed90cb23c6040407991d506220aec160829f054203bc05d8f3d228a18043be874f01a201247a383ab013216e451387f5139e02249718f7f018e021a04cc6010ef61d5c4b6896b0f7e256c2c6809906ce3dfa05dd1e3003e0332037d1e30b02475408080350eea1ca406f83c9233e1454037825b019224da037d1e30546062c8ea83c900de010c19e83ed239602ec65592df0d11040602281010b7225c2080c04501be4754444825b12a103d64ab85bf00ee2652079c17323c5039e0c5806081cb138c02140df803e01cc06f898481c7439c39240df830a007c8f5408786ce0da404340cf80e6288a066c1850546034438b906715620dcc045830d02c502be0bb8002812b01cc04a835f1395025686f877d0e9e1dd437c86e700e6007c4c2928d21aa076c3ef823919960d6428e8ea703220c347599157002a283a03bc47100c101ce8d382dd006a1dd43948471000601cc03b808b00861d4c08a40778a0a477c05b80738b6a01dc039847103a60ae416e80350eea1b9c8ef85651d1a26e450890cb21aa03c400a81db01d243940b590bd1d2e158c06f40778b6a0b7401a877503a61b9c03b90cb137101de23882dd03b6000c8ef8e9705c228d2039c1d305ba00d43ba86e70ee6010c03990cb012a15ac03b409585ba00d43ba872908e2000c021875323be16d45028015142101ce2da81d305ba00d43ba802900e603a48e181db23be1dec057801508e2000c3ab86e7170e0af430285d11d2e02545cc4073a3be0b7401480350ef602bc00a847100061d5c3a680730b6a2e1c3028e971732154404ac4070b1501ce8ef82dd005200d43ba81d3015e0054282804303b616d47328b87079201cc9128b9d04d60252057c2dd006a1dd439484710006010c3a985b5170502ae279804281270e6c02140778c0a0a9a039c7731ef6488202ec15b006701dc02e8311015e00cc1568da906b20dac03b8311015e017401982ad1b520d640b5801f0356033401a877f0e261dd43948191072a2b5403980f30006010c5ec8753014101ce057805d035601dc1888033055a36a41ac80350eea1b9c01481911a2203a415e85cd1af2274a019c1ab062206a409386270066135c039929d04361672039c127062206ac019910b0a8e007c1699021013d017603b805d018a024a02ec0ab0dca038c0578389019e03c403b801f00e601741688695036901762468627024e0c4417e8cff02fe0172071c0af01561b941c4917300ed02ae03b81a7245a02aa067c0af00ee033c2848d550086038c519850f1445038e2de866f0a1e25c2067c19100ee00a4225866f144501ce0578077024e189c247924f019e01cc16840af80ee011416885050d7201ca03dc06d08e2041203bc06d00f6038c03b831f084e12e409a80e50832449c6e3800110723d0c70f8f47015e37aa072c0e500d901de16e807681c70b741c78019133903861e68002819f18fc27e80ce800f001c69340df800e056206dc0070425033e003832a8177001c8a640b7800e360204fc0070c99026e30982e2812b001c9704093861203ea042c007024a133c177406f823e1222030c06d010a0114004866b00da021402280610ab20024554801f030a35bc0ed85f100de091c02280010c661dd437380bb14a101be04a81db00da05cc0428045000218cc3ba86e7003e01bc03380610ab2002455485790efa1d3c0c281f901261e4c958847f23ba150c232850903220f141d18d45045606b204ac1db00da05cc0428045000218cc3ba86e7003e01bc03380610ab22aa43b98f7b08fe2264046c4ff008501be0368061001206146b785f1214a0992030c06d02e6021400180010c661dcc7bd877b0e461dd4394801f030a))) (q (q (ReplayFast.packedGroup 6 0x3802008c02b002101b600b8439011d0046008806c811f01e4257406da18e005c03a85e5095e00047ac405d805a01a2019c033002e013e03c84b080333dbc00c403d82ae0062019c01902aa031402e4005803200f4019801f0b6a16ec47f8989165e01b42398b4d048236445a1874b0012013c002408b8416028a03dc07b1419015e2a8806900ae019c2418769249502262388924804306041c383650041021e285851b1455008601080ac80bf008440c400780be001a042c0210995020601086e280ff0aac00340118042004203ec0210ff501ee010880c80f33844003407780420d0a03acfdd000d01ce30d800680e3185c003406f80422f3a036c021164101a601089c480cf00840504063804225da02ec021035d016e010891280af0084488405580422462026c0211229012e0108b1e808b29ac003403d8646001a01cc0d30a8500de8688006806b005c004927f077d003e0078006800b2ce40038005068900ce1898006805b18d4003402b9ffe001a014c06b0f81009e04084488047015c0b84021a0b6001a00dc01b2532250a00dc51b0a1e24ca00bc0170a0a05a200bc0071fba179400b80071fba464c30b8d5f051e224200bc007001212bc403801f00320c8c17580171fba185c01e8c9d0429006631d8006802f001c1158fdd0c2e00f200ac005000d003e002807c801b00340144009801218d401b4009802a3dc41f7801d002a3e6c73480270c6a00246de8043001e0064311804d004e005473492cf1b7a010c00b8643091e135404284d0803300546de80271f3639a496780090c6a003c04e8fab003205740fe84d88033009c00a8e69259e36f402180090c6a3e6c0078017024a4b3c0b04017803a472c2be8fab009a3daa007c09d006a010c967801d0002152c007804d008a043495d801a802b18d424780150032008401a8173095e00e400b81b300663b2a010c0151a260f7407b8161003300640138294803303541788d13002b009c00484ad002a15fc04785e30aba156436882330635005600a80d5095a012c41e4015804e08842568fca80133ffc004910f002a0062004cffb002a002200dce0102763742000c00114d6006a000c0230042000400d8903003100a602180aa80470fa401b401b803600a41f18471004500a600d802907d2061400c401b80aa00b4708805b08e20174031801b0056019c030800521a23d92033d05b08e2061a015c01d0cb211c400f90d102e2051414d8365097a3f8402186f102f612c200dc05d00b611c400e805504ba416c00e89d321a2016c82d84710872001400e802d00aa357c0bc801d0ff606cc12a8dd900363834763802b06c22c5a031c05d00b60f942388e110c6a00740168055014e018c2dd8c1c80c718d4506863520b627141b2801f21a2203406580430962040c06b83ad0125017682d8635005a015402e40618a260d9408e405d800a007400f90d111a2018c5698b0d02e22be41b287bc80b718d4002801d005a0b5c02a801f21a20db402d805d00c2019c49a894b09960094489893f0536144c16d9253040a2192033c01d00c62b4c586817115f20d9490c8051022e1ce43c64063803a018c4e28c5718c201960cc8b7480c700745198a23022e0a6c0898365139501860538c8518ee2c244a28bd30a260a6c08b8d0e80bb004c053801d1472289428988190a821d247bd86d9139900b67ff905b0059016e19084a4805b015401690d100b618d4002801d00ba2c745aa8b3f11f6144c92287491ef6365a02ec055005a016c31a801d002611c42dd8b2904822cc202dc0051692004c2389076805b01547ff8b4b003a2d5c31a80a70a26434447e802d163e49143ca874880ab11e402a90d100aa384400f850102e611cc166405582e600a601480130001000e215800280a710bc0014051880e000a026c4dd0a65010e27e8042809318fc021404580ca0292020c28b00d1005e00f8016807f02c4624403b83be000a00ed193000f001c01d85b9003900f68a580ae806f00dc003403b830a00de2da8001800228c201ac001008100ce00080c08053000407c4023800200ea010c00103050076000896e8033000454840138b46000a004c001037d001e51d80018012001c168819f00020b4413f80768003000416c87c8800f0b64003800100e6004c00c807b0052004c12d80368027002401190f10046001c00e8021006a1dcc39987750dce000401f802903b600241f185790006004c15d8299006606cc01e8d01009a3fcc7728043025e1fec40c90030b7e27aa019c0090042076c01a87750dce004c15d80290622001c00e91cf0046428c09a82a105824b3c16b8001094205840918e870066401c76740338ec6093a009c01d0025008e00e8021006a1dd437381db01d20b04009c1b1000f0b4403b80291e96004c004847100ee008c01981f100520b5c00f82250456001c6478827089e014a003c00900ee00a40198db900020364003403780e6000437181bc8067002400981e50385004e2398077006a007403980130efa1d3c00086e30a86033a009c0330012004c03b847100463ea401b8d5f079200d43bd87230052000c22c8255026a0c441738432806f00240098471000601dc282801f100e12dc0ce85e5092a0c4416f814901fd00ce004807708e2008c0018505003e01441f5809100e20e0c3a385e50be6) (ReplayFast.packedGroup 5 0x3e000800301c20114176400b808a11cc0008003006e23e40838b7700be38fa003c00100ce000c0048045006e00ac026804b02220172001c011006e002400380030002003a003c0130016004400480170026002c004801100d616f42a88611002a00dc00380190b6a23b200cc00100120a6c00e8727090a012411680f11eca023404f401781da0a6c014400b8026004401b80090016000c000802d0c220a6c00e8037002e015423c8056802f005c24185510c220064241829b003a00dc39383d308e224a200cc75124e9005e01680370b760222005c001005a004c008801d006e002400b80ed003601a40058b0b0dd61cbc23c919f020e01f45bb856f1c81005e00080090022003e00e80670016003a009c0010022007400a802b006e0024009802d0032008400d8016804331840058068803703b4308829b0906045c3d186a90de21cd40a0813f1fc2026c26184c5016a102c02c867b024200bc0189107057d00660008611053624ac4a5805b0f6a021449a918b1fce028c04584830f161e343c882090ea21b9c37987370e26155c2c38fe501660e5426080ef01d602e428f80968027004c00080090022007400a80371296016c7f3878b0dce050a009c001002200540048013002f019c005803e80270024008801d002a004c00b802d18c1005e004801100160174009c6110536120c08b80510f460922008c02b002a3ad2004c00100c600dc012800902e20664008897d16ee041c0098e41002e014c01c401789521ca418e40138002018c01b8025001205c400e802b03020e1c010860d03363642004c001006e004400a847307e2002403a8001020e00540388f5f1cbe455c00988f8802300740168479131a018c01b802502e200ac0088065032500460008063006e00940b8802b00c20874561400f80022822006cfe91fc90026000802680072324000c045000200dc001801f0a0211cc007400388f2000603c8001000600f405f40038006000403c801901860db428c847e800701b4000c037002200d401d8009001a007417b80331026000c00b80011dce065400d403b8012004421180370012003400e82f70066000c00b837900023b9c77084df1d49005e004800d003a0bdc00a801100f6017c040808700a2004c7b44003803a0054008800d00660024001803b00be004c04040118086004403a85e700e6007403b834d006e004400b80b700ea01cc03c84b100fe0c1c16a80410461010e00b80790962035c41a800d8012023c0068811008610ec1ea80468087023c006804300f2013c257845b002a4822047c009003a14d2008c01d0021000e17b803b00f6021c7b48f610006)) (q (ReplayFast.packedGroup 2 0xdc4a04005800a001c14d83650c1a16ec04485131e6e020c2b69252801b00340024003803e000a003c01f002a00dc00340018002008a007c0011405002e000892c800f003c0058007005600447b2801d001203b42dd8995001a27e2008c0010229003e000800b1402003c0008037020e455c00583f11cbd) (q (ReplayFast.packedGroup 1 0xb640018011000a00b4053800f043a007c00a806f18ee0024000800c800b00540018011005a001c01b804d128a002c00282068023000c00e8a38800f) (ReplayFast.packedGroup 0 0x8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28720 : (runProg 6 (evenMask 217) (s28720,get4 s28720 0) p28720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h69 h78 h79 h84 h88 h108 h116 h117 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u119 := (R (R u120 (R (R (R Z2926 u88 88) u116 116) u118 118) 120) u128 128)
  have u104 := (R (R u120 (R (R (R Z2930 u88 88) u116 116) u118 118) 120) u128 128)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u103 := (R u119 (R u104 (R u71 Z2013 71) 104) 119)
  have u40 := (R u104 Z2030 104)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s28720 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4119 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z910,(R (R Z5015 u14 14) u78 78),Z910,Z910⟩,⟨Z1768,Z5687,Z1768,Z1768⟩,⟨(R u57 Z3019 57),(R Z6881 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4565,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),Z5253,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z5852,Z2083,Z2083⟩,⟨Z3359,(R (R (R Z7244 u44 44) u88 88) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z486,Z4812,Z486,Z486⟩,⟨Z1392,Z5396,Z1392,Z1392⟩,⟨(R u126 Z2386 126),Z6248,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3606,(R Z7594 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4944 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1592,Z5545,Z1592,Z1592⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6560 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4282,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R (R Z5035 u14 14) u78 78),Z958,Z958⟩,⟨Z1815,Z5737,Z1815,Z1815⟩,⟨(R u121 Z3057 121),(R (R Z7005 u44 44) u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4642,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1245 57),Z5278,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2136,Z5980,Z2136,Z2136⟩,⟨Z3425,(R Z7290 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z519,Z4848,Z519,Z519⟩,⟨(R u84 Z1438 84),(R Z5439 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2423,(R (R Z6336 u44 44) u108 108),Z2423,Z2423⟩,⟨Z3651,(R (R Z7682 u44 44) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R Z781 u14 14),(R (R (R Z4962 u14 14) u78 78) u117 117),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R (R Z1656 u88 88) u128 128),Z5587,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2668,(R Z6624 u116 116),Z2668,Z2668⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4366,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,Z5196,Z1044,Z1044⟩,⟨Z1874,Z5773,Z1874,Z1874⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7080 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4737 u14 14) u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5312,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2210 u44 44),Z6044,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3488,(R (R Z7419 u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4884,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1495,Z5476,Z1495,Z1495⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z6418,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3753,(R Z7751 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4980 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),Z5616,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u119 Z2856 119) 120),(R Z6738 u28 28),(R u120 (R u119 Z2856 119) 120),(R u120 (R u119 Z2856 119) 120)⟩,(R (R Z4054 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4474,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u54 Z1089 54),(R Z5218 u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u104 Z1963 104),Z5806,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3318,(R (R Z7154 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z428 65),Z4773,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),Z5361,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6134,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3548,(R Z7477 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4927 u14 14) u78 78),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1558,Z5510,Z1558,Z1558⟩,⟨(R u121 Z2548 121),(R (R Z6496 u28 28) u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3806,(R Z7815 u116 116),Z3806,Z3806⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4997 u14 14) u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1750,Z5652,Z1750,Z1750⟩,⟨(R u121 Z2954 121),(R (R Z6814 u44 44) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4087 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4214,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z932,(R (R Z5020 u14 14) u78 78),Z932,Z932⟩,⟨Z1779,(R Z5694 u117 117),Z1779,Z1779⟩,⟨(R u57 Z3029 57),Z6925,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4574 u117 117),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1172 71),Z5259,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2097 57),(R Z5859 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3376,Z7258,Z3376,Z3376⟩⟩,⟨⟨Z490,(R Z4822 u117 117),Z490,Z490⟩,⟨Z1423,Z5403,Z1423,Z1423⟩,⟨Z2401,Z6284,Z2401,Z2401⟩,⟨Z3613,(R (R Z7614 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4948 u14 14) u78 78) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1603 u79 79),Z5560,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2633,Z6580,Z2633,Z2633⟩,Z3881⟩⟩,⟨⟨⟨Z35,Z4306,Z35,Z35⟩,⟨(R u84 Z1004 84),(R (R Z5040 u14 14) u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1821,Z5742,Z1821,Z1821⟩,⟨Z3069,(R (R Z7018 u44 44) u108 108),Z3069,Z3069⟩⟩,⟨⟨(R u71 Z328 71),(R Z4658 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1270 121),Z5291,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5994,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3433,(R (R Z7339 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨Z535,Z4858,Z535,Z535⟩,⟨Z1461,Z5455,Z1461,Z1461⟩,⟨Z2430,Z6352,Z2430,Z2430⟩,⟨Z3708,(R (R (R Z7695 u28 28) u88 88) u116 116),Z3708,Z3708⟩⟩,⟨⟨Z802,(R (R Z4967 u14 14) u78 78),Z802,Z802⟩,⟨(R u1 Z1663 1),Z5591,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6648 u116 116),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4399,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1054,Z5201,Z1054,Z1054⟩,⟨Z1888,Z5778,Z1888,Z1888⟩,⟨(R u126 Z3206 126),(R (R Z7091 u44 44) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4741 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1326,Z5328,Z1326,Z1326⟩,⟨Z2230,Z6056,Z2230,Z2230⟩,⟨Z3500,(R (R Z7442 u88 88) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z574,Z4892,Z574,Z574⟩,⟨Z1499,Z5488,Z1499,Z1499⟩,⟨(R u104 Z2489 104),Z6428,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3758,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4984 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R Z5628 u117 117),Z1712,Z1712⟩,⟨(R u57 Z2939 57),Z6757,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4062 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4494,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1110,Z5226,Z1110,Z1110⟩,⟨(R u7 Z1992 7),Z5816,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3322,Z7179,Z3322,Z3322⟩⟩,⟨⟨Z440,Z4778,Z440,Z440⟩,⟨Z1370,Z5367,Z1370,Z1370⟩,⟨(R Z2321 u61 61),Z6158,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3566,(R (R Z7508 u44 44) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z615,(R (R Z4931 u14 14) u78 78),Z615,Z615⟩,⟨Z1563,(R Z5517 u117 117),Z1563,Z1563⟩,⟨(R u54 Z2566 54),(R Z6508 u88 88),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3835,(R Z7830 u116 116),Z3835,Z3835⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z5002 u14 14) u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1755,Z5665,Z1755,Z1755⟩,⟨(R u121 Z2958 121),(R Z6845 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4094 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4254,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5025 u14 14) u78 78) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1790,Z5701,Z1790,Z1790⟩,⟨(R u57 Z3033 57),Z6964,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z292,Z4594,Z292,Z292⟩,⟨(R Z1203 u20 20),Z5266,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2115 121),Z5956,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3386,Z7265,Z3386,Z3386⟩⟩,⟨⟨Z496,Z4831,Z496,Z496⟩,⟨(R u84 Z1428 84),Z5423,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2406,(R Z6308 u88 88),Z2406,Z2406⟩,⟨Z3618,(R (R (R Z7639 u44 44) u88 88) u108 108),Z3618,Z3618⟩⟩,⟨⟨Z758,(R (R Z4953 u14 14) u78 78),Z758,Z758⟩,⟨Z1614,(R Z5568 u117 117),Z1614,Z1614⟩,⟨(R u119 Z2651 119),Z6592,(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4322,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R Z5045 u14 14) u78 78),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5754,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7031 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4686,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R Z5299 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2185 u108 108),Z6004,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3443,(R (R Z7366 u44 44) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R Z544 u79 79),Z4868,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5463,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2450 u79 79),Z6378,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3715,(R (R (R Z7719 u44 44) u88 88) u108 108),Z3715,Z3715⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4971 u14 14) u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u1 Z1675 1),Z5597,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u54 Z2729 54),(R Z6668 u116 116),(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4018⟩⟩,⟨⟨⟨Z87,Z4434,Z87,Z87⟩,⟨(R (R Z1074 u69 69) u117 117),Z5207,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5790,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R Z7114 u44 44) u108 108),(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4745 u14 14) u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1338,Z5345,Z1338,Z1338⟩,⟨(R Z2236 u108 108),Z6074,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3517,(R (R Z7457 u44 44) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z580,(R Z4900 u117 117),Z580,Z580⟩,⟨(R u126 Z1539 126),(R Z5495 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2509 57),(R Z6452 u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3763,(R Z7774 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4989 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1726,(R Z5634 u117 117),Z1726,Z1726⟩,⟨(R u57 Z2946 57),(R Z6777 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4067 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4514,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5234,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5827,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z3337,(R Z7192 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z462 u14 14),Z4787,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1377,(R Z5378 u117 117),Z1377,Z1377⟩,⟨Z2339,Z6188,Z2339,Z2339⟩,⟨Z3574,(R (R Z7535 u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨Z625,(R (R Z4936 u14 14) u78 78),Z625,Z625⟩,⟨Z1579,(R Z5528 u117 117),Z1579,Z1579⟩,⟨(R u54 Z2573 54),(R Z6522 u88 88),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3854⟩,⟨⟨(R u84 Z902 84),(R (R Z5006 u14 14) u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1759,Z5671,Z1759,Z1759⟩,⟨(R u121 Z2962 121),(R (R Z6852 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4099 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4266,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),(R (R Z5030 u14 14) u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1799,Z5712,Z1799,Z1799⟩,⟨(R u121 Z3047 121),(R Z6980 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4614,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨Z1235,Z5271,Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z5968,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3415,(R Z7276 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z512,Z4837,Z512,Z512⟩,⟨Z1432,Z5429,Z1432,Z1432⟩,⟨Z2412,Z6320,Z2412,Z2412⟩,⟨Z3644,(R (R Z7663 u44 44) u108 108),Z3644,Z3644⟩⟩,⟨⟨Z777,(R (R Z4958 u14 14) u78 78),Z777,Z777⟩,⟨Z1633,(R Z5577 u117 117),Z1633,Z1633⟩,⟨(R u119 Z2657 119),Z6608,(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z3971⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4346,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R (R Z5050 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u104 Z1857 104),Z5761,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7051 u116 116),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4730,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1288,Z5305,Z1288,Z1288⟩,⟨Z2189,Z6020,Z2189,Z2189⟩,⟨Z3469,(R (R Z7384 u44 44) u108 108),Z3469,Z3469⟩⟩,⟨⟨Z548,Z4875,Z548,Z548⟩,⟨Z1484,(R Z5469 u117 117),Z1484,Z1484⟩,⟨Z2454,(R Z6406 u88 88),Z2454,Z2454⟩,⟨Z3722,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3722,Z3722⟩⟩,⟨⟨Z811,(R (R (R Z4975 u14 14) u78 78) u117 117),Z811,Z811⟩,⟨(R u65 Z1694 65),Z5609,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R (R Z6696 u44 44) u108 108) u116 116),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4030⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4450,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z5212,Z1079,Z1079⟩,⟨Z1924,(R Z5798 u117 117),Z1924,Z1924⟩,⟨(R u119 Z3255 119),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4750 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1352,Z5353,Z1352,Z1352⟩,⟨(R Z2240 u108 108),Z6092,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3524,(R (R Z7470 u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z589,(R (R Z4923 u14 14) u78 78),Z589,Z589⟩,⟨Z1553,(R Z5504 u117 117),Z1553,Z1553⟩,⟨(R u121 Z2535 121),(R (R Z6478 u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3799,(R (R (R Z7792 u44 44) u108 108) u116 116),Z3799,Z3799⟩⟩,⟨⟨Z859,(R (R Z4993 u14 14) u78 78),Z859,Z859⟩,⟨Z1743,Z5642,Z1743,Z1743⟩,⟨(R u121 Z2950 121),(R (R Z6789 u44 44) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4081 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4534,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1135 7),(R Z5243 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5841,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3352,(R (R Z7211 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z476,Z4800,Z476,Z476⟩,⟨Z1388,Z5384,Z1388,Z1388⟩,⟨Z2346,Z6212,Z2346,Z2346⟩,⟨Z3591,(R (R (R Z7562 u44 44) u108 108) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),(R (R Z4940 u14 14) u78 78),(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨Z1584,Z5535,Z1584,Z1584⟩,⟨Z2596,(R Z6536 u28 28),Z2596,Z2596⟩,Z3861⟩,⟨⟨(R u84 Z906 84),(R (R Z5011 u14 14) u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1763,(R Z5676 u117 117),Z1763,Z1763⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6870 u44 44) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4107 u14 14) u78 78) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4190,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z915,(R (R Z5016 u14 14) u78 78),Z915,Z915⟩,⟨Z1770,(R Z5689 u117 117),Z1770,Z1770⟩,⟨(R u57 Z3020 57),(R (R Z6897 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4566,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5254 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z5855,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3372,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z487 u78 78),Z4813,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1393,Z5397,Z1393,Z1393⟩,⟨(R u126 Z2388 126),(R Z6256 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3608,(R (R Z7601 u44 44) u108 108),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4945 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1597,(R Z5547 u117 117),Z1597,Z1597⟩,⟨Z2613,(R (R Z6564 u28 28) u116 116),Z2613,Z2613⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4283,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R (R Z5036 u14 14) u78 78),Z969,Z969⟩,⟨(R Z1816 u103 103),Z5738,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u121 Z3058 121),Z7009,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4646,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),Z5280,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5984,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3427,(R (R Z7303 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z522,Z4849,Z522,Z522⟩,⟨(R u84 Z1440 84),Z5441,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2426,Z6338,Z2426,Z2426⟩,⟨Z3656,(R (R (R Z7683 u44 44) u108 108) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4964 u14 14) u78 78),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R (R Z1657 u88 88) u128 128),Z5588,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2669,Z6632,Z2669,Z2669⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4369,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,Z5197,Z1046,Z1046⟩,⟨Z1879,Z5774,Z1879,Z1879⟩,⟨(R u126 Z3198 126),Z7083,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4738 u14 14) u78 78),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1316,Z5317,Z1316,Z1316⟩,⟨(R Z2212 u44 44),Z6048,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3489,Z7420,Z3489,Z3489⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4888,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1496,(R Z5477 u117 117),Z1496,Z1496⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z6422,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3754,(R (R Z7752 u28 28) u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4981 u14 14) u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),Z5619,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u119 Z2858 119) 120),(R (R Z6744 u44 44) u108 108),(R u120 (R u119 Z2858 119) 120),(R u120 (R u119 Z2858 119) 120)⟩,(R (R Z4055 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4478,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u54 Z1092 54),Z5221,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u104 Z1965 104),(R Z5807 u117 117),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3319,(R (R Z7159 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),Z4774,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),Z5362,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6138,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3550,(R (R Z7483 u44 44) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4928 u14 14) u78 78),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1559,Z5513,Z1559,Z1559⟩,⟨(R Z2556 u117 117),(R Z6500 u88 88),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3823,(R (R Z7819 u44 44) u108 108),Z3823,Z3823⟩⟩,⟨⟨(R Z890 u20 20),(R (R (R Z4998 u14 14) u78 78) u117 117),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1752,Z5658,Z1752,Z1752⟩,⟨(R u121 Z2955 121),(R (R Z6825 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4089 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4218,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,(R (R Z5021 u14 14) u78 78),Z935,Z935⟩,⟨Z1782,Z5696,Z1782,Z1782⟩,⟨(R u57 Z3030 57),(R (R Z6928 u44 44) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z269 u14 14),Z4582,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5261,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u57 Z2100 57),(R Z5864 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3382,(R (R Z7261 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z491 u78 78),Z4825,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u84 Z1425 84),(R Z5404 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2402,Z6296,Z2402,Z2402⟩,⟨Z3614,(R (R Z7619 u44 44) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4950 u14 14) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1604 u79 79),(R Z5562 u117 117),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R Z2634 u55 55),(R (R Z6586 u44 44) u108 108),(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4310,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1010 84),(R (R Z5041 u14 14) u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1822,(R Z5748 u117 117),Z1822,Z1822⟩,⟨Z3071,(R Z7020 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u103 103),Z4666,(R (R (R u71 (R Z333 u69 69) 71) u79 79) u103 103),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u103 103)⟩,⟨(R u121 Z1271 121),Z5293,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2171,Z5996,Z2171,Z2171⟩,⟨Z3437,(R Z7341 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R Z540 u79 79),Z4862,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5457,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2433,Z6356,Z2433,Z2433⟩,⟨Z3710,(R (R (R Z7701 u44 44) u88 88) u108 108),Z3710,Z3710⟩⟩,⟨⟨Z803,(R (R Z4968 u14 14) u78 78),Z803,Z803⟩,⟨(R u1 Z1666 1),Z5592,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2691 u20 20) u56 56),(R (R Z6658 u44 44) u108 108),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4414,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1070 u69 69),Z5202,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1893,(R Z5779 u117 117),Z1893,Z1893⟩,⟨(R u126 Z3209 126),(R (R Z7103 u44 44) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4742 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1328,Z5334,Z1328,Z1328⟩,⟨Z2232,(R Z6060 u88 88),Z2232,Z2232⟩,⟨Z3501,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z575,Z4893,Z575,Z575⟩,⟨(R u126 Z1530 126),Z5489,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u104 Z2495 104),(R (R Z6434 u44 44) u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3759,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4985 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1714,Z5631,Z1714,Z1714⟩,⟨(R u57 Z2940 57),(R (R Z6760 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4063 u14 14) u78 78)⟩⟩,⟨⟨⟨Z163,(R Z4498 u117 117),Z163,Z163⟩,⟨Z1119,Z5227,Z1119,Z1119⟩,⟨(R u7 Z1995 7),Z5817,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3323,Z7181,Z3323,Z3323⟩⟩,⟨⟨Z450,Z4779,Z450,Z450⟩,⟨Z1373,(R Z5369 u117 117),Z1373,Z1373⟩,⟨Z2325,(R Z6162 u116 116),Z2325,Z2325⟩,⟨Z3569,(R (R (R Z7518 u44 44) u88 88) u108 108),Z3569,Z3569⟩⟩,⟨⟨Z618,(R (R Z4932 u14 14) u78 78),Z618,Z618⟩,⟨Z1566,Z5519,Z1566,Z1566⟩,⟨(R u54 Z2567 54),(R Z6512 u88 88),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3837,(R (R (R Z7838 u44 44) u108 108) u116 116),Z3837,Z3837⟩⟩,⟨⟨Z897,(R (R Z5003 u14 14) u78 78),Z897,Z897⟩,⟨Z1756,Z5666,Z1756,Z1756⟩,⟨(R u121 Z2959 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4095 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4258,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z942 u20 20),(R (R Z5027 u14 14) u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1791,(R Z5703 u117 117),Z1791,Z1791⟩,⟨(R u57 Z3034 57),(R (R Z6967 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4598,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5267,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2117 121),Z5958,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3388,(R (R Z7268 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z497,Z4832,Z497,Z497⟩,⟨(R u84 Z1429 84),Z5424,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2407,(R Z6312 u28 28),Z2407,Z2407⟩,⟨Z3619,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z764,(R (R Z4954 u14 14) u78 78),Z764,Z764⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5571,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u119 Z2652 119),(R Z6596 u116 116),(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3939⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4326,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5046 u14 14) u78 78),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5755,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R Z7032 u44 44) u108 108) u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4691,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),Z5301,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2186 u108 108),Z6008,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3445,Z7367,Z3445,Z3445⟩⟩,⟨⟨(R Z545 u79 79),Z4869,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1475,Z5464,Z1475,Z1475⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z6386 u44 44) u108 108),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3716,(R (R (R Z7727 u44 44) u88 88) u108 108),Z3716,Z3716⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),(R (R Z4972 u14 14) u78 78),(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨(R u1 Z1678 1),Z5602,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2745 u55 55) u61 61),(R (R Z6690 u44 44) u108 108),(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩,Z4022⟩⟩,⟨⟨⟨Z88,Z4438,Z88,Z88⟩,⟨(R (R Z1075 u69 69) u117 117),Z5209,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5792 u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R Z7118 u28 28) u88 88),(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4746 u14 14) u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1339,Z5346,Z1339,Z1339⟩,⟨(R Z2237 u108 108),Z6076,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3519,Z7461,Z3519,Z3519⟩⟩,⟨⟨Z583,Z4903,Z583,Z583⟩,⟨(R u126 Z1541 126),Z5497,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2512 57),Z6460,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3764,(R (R Z7778 u44 44) u108 108),Z3764,Z3764⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4990 u14 14) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,Z5638,Z1729,Z1729⟩,⟨(R u57 Z2947 57),(R Z6783 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4070 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4518,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5236,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z5834 u117 117),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z3339,(R (R Z7198 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z463 u14 14),Z4792,(R Z463 u14 14),(R Z463 u14 14)⟩,⟨Z1379,Z5381,Z1379,Z1379⟩,⟨Z2342,(R Z6192 u88 88),Z2342,Z2342⟩,⟨Z3575,(R (R Z7548 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z644,(R (R Z4937 u14 14) u78 78),Z644,Z644⟩,⟨Z1580,Z5530,Z1580,Z1580⟩,⟨Z2576,(R Z6524 u88 88),Z2576,Z2576⟩,Z3858⟩,⟨⟨(R u84 Z903 84),(R (R Z5007 u14 14) u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1760,Z5672,Z1760,Z1760⟩,⟨(R u121 Z2963 121),Z6853,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4103 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4270,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z948 84),(R (R Z5031 u14 14) u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1805,(R Z5713 u117 117),Z1805,Z1805⟩,⟨(R u121 Z3048 121),(R (R (R Z6988 u44 44) u88 88) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4618,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u57 Z1239 57),Z5272,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),Z5972,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3417,(R (R Z7279 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z514,Z4838,Z514,Z514⟩,⟨(R u84 Z1434 84),Z5435,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2413,Z6324,Z2413,Z2413⟩,⟨Z3645,(R (R Z7669 u44 44) u108 108),Z3645,Z3645⟩⟩,⟨⟨Z778,(R (R Z4959 u14 14) u78 78),Z778,Z778⟩,⟨Z1638,(R Z5582 u117 117),Z1638,Z1638⟩,⟨(R u119 Z2658 119),(R (R Z6614 u44 44) u108 108),(R u119 Z2658 119),(R u119 Z2658 119)⟩,(R (R Z3973 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4347,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,(R (R (R Z5052 u14 14) u78 78) u117 117),Z1032,Z1032⟩,⟨(R (R Z1868 u108 108) u116 116),Z5767,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R Z7064 u44 44) u108 108),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4734 u14 14) u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5306,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2200,(R Z6022 u116 116),Z2200,Z2200⟩,⟨Z3470,(R (R Z7392 u44 44) u108 108),Z3470,Z3470⟩⟩,⟨⟨Z551,Z4876,Z551,Z551⟩,⟨Z1485,Z5472,Z1485,Z1485⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z6408 u88 88),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3735,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4977 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z5611,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6702 u116 116),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4042⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4462,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u54 Z1080 54),Z5213,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u104 Z1951 104),Z5800,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u119 Z3257 119),(R (R Z7135 u28 28) u116 116),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u65 Z422 65),Z4768,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1355,Z5354,Z1355,Z1355⟩,⟨Z2241,(R Z6096 u116 116),Z2241,Z2241⟩,⟨Z3545,Z7471,Z3545,Z3545⟩⟩,⟨⟨Z593,(R (R Z4924 u14 14) u78 78),Z593,Z593⟩,⟨Z1554,(R Z5505 u117 117),Z1554,Z1554⟩,⟨(R u121 Z2541 121),(R (R Z6480 u44 44) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3800,(R (R Z7799 u44 44) u108 108),Z3800,Z3800⟩⟩,⟨⟨Z864,(R (R Z4994 u14 14) u78 78),Z864,Z864⟩,⟨Z1744,Z5646,Z1744,Z1744⟩,⟨(R u121 Z2951 121),Z6790,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4082 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4546,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1137 7),Z5248,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5842,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3353,Z7218,Z3353,Z3353⟩⟩,⟨⟨Z480,Z4807,Z480,Z480⟩,⟨Z1389,Z5389,Z1389,Z1389⟩,⟨(R u126 Z2377 126),(R (R Z6218 u44 44) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3593,(R (R Z7574 u44 44) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z4941 u14 14) u78 78),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1586,(R Z5538 u117 117),Z1586,Z1586⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6548 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3862⟩,⟨⟨Z907,(R (R Z5012 u14 14) u78 78),Z907,Z907⟩,⟨Z1764,Z5679,Z1764,Z1764⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6872 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4114 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4197,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R (R (R Z5017 u14 14) u78 78) u117 117),Z917,Z917⟩,⟨Z1771,Z5691,Z1771,Z1771⟩,⟨(R u57 Z3021 57),Z6910,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4567,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),Z5256,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z5856,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,(R Z7254 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z488 u78 78),Z4817,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1421,(R Z5399 u117 117),Z1421,Z1421⟩,⟨(R u126 Z2391 126),Z6272,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3610,Z7602,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4946 u14 14) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1600 u79 79),Z5553,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2623,Z6572,Z2623,Z2623⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4290,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z998 84),(R (R Z5037 u14 14) u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1817 u103 103),(R Z5739 u117 117),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z3059 121),(R (R Z7012 u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4650,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1265 121),Z5284,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5988 u88 88),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3428,(R Z7305 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z523,Z4850,Z523,Z523⟩,⟨Z1443,Z5448,Z1443,Z1443⟩,⟨Z2427,Z6340,Z2427,Z2427⟩,⟨Z3663,(R (R (R (R Z7693 u28 28) u44 44) u88 88) u108 108),Z3663,Z3663⟩⟩,⟨⟨Z783,(R (R Z4965 u14 14) u78 78),Z783,Z783⟩,⟨(R (R Z1658 u88 88) u128 128),Z5589,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨Z2674,(R (R Z6638 u44 44) u108 108),Z2674,Z2674⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4370,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,Z5198,Z1049,Z1049⟩,⟨Z1882,(R Z5775 u117 117),Z1882,Z1882⟩,⟨(R u126 Z3199 126),(R Z7084 u88 88),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4739 u14 14) u78 78),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1322,Z5318,Z1322,Z1322⟩,⟨(R Z2213 u44 44),Z6050,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3491,(R (R Z7430 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4889,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1497,Z5480,Z1497,Z1497⟩,⟨(R u104 Z2482 104),Z6424,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3756,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4982 u14 14) u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1704 65),(R Z5621 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u119 Z2860 119) 120),(R Z6746 u116 116),(R u120 (R u119 Z2860 119) 120),(R u120 (R u119 Z2860 119) 120)⟩,(R (R Z4058 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,Z4486,Z141,Z141⟩,⟨Z1107,Z5222,Z1107,Z1107⟩,⟨(R Z1975 u118 118),Z5810,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3320,(R (R Z7167 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z431 65),Z4775,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1368,Z5363,Z1368,Z1368⟩,⟨(R (R Z2319 u46 46) u61 61),Z6142,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3563,(R (R (R Z7484 u44 44) u108 108) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4929 u14 14) u78 78),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1560,Z5514,Z1560,Z1560⟩,⟨Z2560,(R Z6504 u88 88),Z2560,Z2560⟩,⟨Z3830,(R (R Z7827 u44 44) u108 108),Z3830,Z3830⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5000 u14 14) u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1753,Z5661,Z1753,Z1753⟩,⟨(R u121 Z2956 121),(R (R (R Z6835 u44 44) u88 88) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4090 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4230,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u20 20),(R (R Z5022 u14 14) u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1787,Z5697,Z1787,Z1787⟩,⟨(R u57 Z3031 57),(R (R Z6942 u44 44) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z270,Z4586,Z270,Z270⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5262,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u57 Z2102 57),Z5868,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3384,Z7262,Z3384,Z3384⟩⟩,⟨⟨(R Z492 u78 78),Z4826,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1426,Z5407,Z1426,Z1426⟩,⟨Z2403,Z6300,Z2403,Z2403⟩,⟨Z3615,(R (R Z7627 u44 44) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4951 u14 14) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1605 u79 79),Z5565,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R Z2635 u55 55),(R (R Z6588 u44 44) u108 108),(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4314,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z5042 u14 14) u78 78),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1828,(R Z5749 u117 117),Z1828,Z1828⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z7023 u44 44) u108 108),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z334,Z4670,Z334,Z334⟩,⟨(R u121 Z1274 121),(R Z5294 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2180,Z6000,Z2180,Z2180⟩,⟨Z3439,(R (R (R Z7349 u44 44) u88 88) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R Z541 u79 79),Z4863,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5458,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2439,(R Z6360 u88 88),Z2439,Z2439⟩,⟨Z3712,(R (R (R Z7708 u44 44) u88 88) u108 108),Z3712,Z3712⟩⟩,⟨⟨Z804,(R (R Z4969 u14 14) u78 78),Z804,Z804⟩,⟨(R u1 Z1672 1),(R Z5594 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2692 u20 20) u56 56),(R (R Z6660 u44 44) u108 108),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4422,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5203,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1902,(R Z5784 u117 117),Z1902,Z1902⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7107 u88 88),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4743 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1336,Z5340,Z1336,Z1336⟩,⟨Z2233,Z6066,Z2233,Z2233⟩,⟨Z3503,(R Z7450 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z577,(R Z4894 u117 117),Z577,Z577⟩,⟨(R u126 Z1533 126),(R Z5490 u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z6436 u44 44) u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3760,Z7769,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4986 u14 14) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1723,Z5632,Z1723,Z1723⟩,⟨(R u57 Z2941 57),(R Z6762 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4065 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4506,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5230,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R (R Z1998 u40 40) u55 55),(R Z5819 u117 117),(R (R Z1998 u40 40) u55 55),(R (R Z1998 u40 40) u55 55)⟩,⟨Z3326,(R (R Z7184 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z456,(R Z4780 u117 117),Z456,Z456⟩,⟨Z1374,Z5375,Z1374,Z1374⟩,⟨Z2332,(R Z6164 u116 116),Z2332,Z2332⟩,⟨Z3570,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4933 u14 14) u78 78) u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1574,Z5520,Z1574,Z1574⟩,⟨Z2570,(R (R (R Z6518 u44 44) u88 88) u108 108),Z2570,Z2570⟩,⟨Z3840,(R (R (R Z7849 u44 44) u108 108) u116 116),Z3840,Z3840⟩⟩,⟨⟨Z899,(R (R Z5004 u14 14) u78 78),Z899,Z899⟩,⟨Z1757,(R Z5668 u117 117),Z1757,Z1757⟩,⟨(R u121 Z2960 121),Z6848,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4097 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4259,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R (R Z5028 u14 14) u78 78),Z943,Z943⟩,⟨Z1793,Z5707,Z1793,Z1793⟩,⟨(R u121 Z3045 121),Z6975,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4599,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R Z1206 u56 56),Z5268,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2119 121),Z5962,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3412,(R (R Z7274 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z499,Z4833,Z499,Z499⟩,⟨Z1430,Z5425,Z1430,Z1430⟩,⟨Z2408,Z6314,Z2408,Z2408⟩,⟨Z3620,(R (R Z7650 u28 28) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z768,(R (R Z4955 u14 14) u78 78),Z768,Z768⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5575,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2655,Z6602,Z2655,Z2655⟩,Z3947⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4334,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R Z5047 u14 14) u78 78) u117 117),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R u104 Z1845 104),(R Z5757 u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7043 u28 28),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4702,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),Z5302,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,(R (R Z6014 u44 44) u108 108),Z2187,Z2187⟩,⟨Z3446,Z7370,Z3446,Z3446⟩⟩,⟨⟨Z546,Z4870,Z546,Z546⟩,⟨Z1476,Z5467,Z1476,Z1476⟩,⟨(R (R Z2452 u79 79) u103 103),Z6392,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3718,(R (R (R (R Z7728 u44 44) u88 88) u108 108) u116 116),Z3718,Z3718⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R (R Z4973 u14 14) u78 78),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),(R Z5604 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z6692 u44 44) u108 108),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4025⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4442,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,Z5210,Z1076,Z1076⟩,⟨(R (R Z1922 u69 69) u117 117),Z5794,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7124 u44 44) u88 88) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4747 u14 14) u78 78) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1340,Z5351,Z1340,Z1340⟩,⟨(R Z2238 u108 108),Z6080,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3521,(R (R Z7464 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z584,(R (R Z4921 u14 14) u78 78),Z584,Z584⟩,⟨(R u126 Z1544 126),Z5498,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2518 57),Z6468,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3776,(R (R Z7783 u44 44) u108 108),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4991 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1740,(R Z5639 u117 117),Z1740,Z1740⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6785,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4071 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4530,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1129,Z5237,Z1129,Z1129⟩,⟨(R u104 Z2071 104),Z5837,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3341,Z7199,Z3341,Z3341⟩⟩,⟨⟨Z469,Z4793,Z469,Z469⟩,⟨Z1381,Z5382,Z1381,Z1381⟩,⟨Z2344,Z6200,Z2344,Z2344⟩,⟨Z3579,(R (R Z7553 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),(R (R Z4938 u14 14) u78 78),(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨Z1581,Z5531,Z1581,Z1581⟩,⟨(R u54 Z2579 54),(R (R Z6526 u88 88) u116 116),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3859⟩,⟨⟨(R u84 Z904 84),(R (R (R Z5008 u14 14) u78 78) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1761,Z5673,Z1761,Z1761⟩,⟨(R u121 Z2964 121),(R (R Z6859 u44 44) u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4105 u14 14) u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4274,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z950 84),(R (R (R Z5032 u14 14) u78 78) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1813 u103 103),Z5724,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 Z3055 121),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4627,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),(R Z5273 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z5976,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3422,(R (R Z7287 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z515,(R Z4845 u117 117),Z515,Z515⟩,⟨(R u84 Z1435 84),Z5437,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2415,Z6328,Z2415,Z2415⟩,⟨Z3647,(R (R Z7674 u44 44) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4960 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1644,(R Z5583 u117 117),Z1644,Z1644⟩,⟨Z2659,Z6618,Z2659,Z2659⟩,(R (R Z3974 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4350,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1034,(R (R (R Z5053 u14 14) u78 78) u117 117),Z1034,Z1034⟩,⟨Z1871,Z5768,Z1871,Z1871⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7072 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4735 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5308 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2204,(R Z6024 u116 116),Z2204,Z2204⟩,⟨Z3471,(R (R (R Z7393 u44 44) u108 108) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z557,Z4882,Z557,Z557⟩,⟨Z1487,Z5473,Z1487,Z1487⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6412 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3737,(R (R Z7746 u28 28) u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4978 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),(R Z5613 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6704 u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4046⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4466,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,Z5215,Z1082,Z1082⟩,⟨(R u104 Z1954 104),Z5802,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z3260 u128 128),(R (R Z7141 u44 44) u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4770,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z5356,Z1358,Z1358⟩,⟨Z2295,Z6102,Z2295,Z2295⟩,⟨Z3546,(R Z7472 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4925 u14 14) u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1555,Z5508,Z1555,Z1555⟩,⟨(R u121 Z2542 121),Z6484,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3803,(R (R Z7812 u44 44) u108 108),Z3803,Z3803⟩⟩,⟨⟨Z873,(R (R Z4995 u14 14) u78 78),Z873,Z873⟩,⟨Z1746,(R Z5648 u117 117),Z1746,Z1746⟩,⟨(R u121 Z2952 121),(R Z6791 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4083 u14 14) u78 78)⟩⟩,⟨⟨⟨Z189,Z4554,Z189,Z189⟩,⟨(R u7 Z1141 7),Z5249,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5848 u117 117),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3355,(R (R Z7223 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z481,Z4808,Z481,Z481⟩,⟨Z1390,Z5390,Z1390,Z1390⟩,⟨(R u126 Z2380 126),(R (R Z6220 u44 44) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3594,(R Z7590 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4942 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1588,Z5541,Z1588,Z1588⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R (R Z6554 u28 28) u44 44) u108 108),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3863⟩,⟨⟨Z908,(R (R Z5013 u14 14) u78 78),Z908,Z908⟩,⟨Z1765,Z5680,Z1765,Z1765⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6878 u44 44) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4115 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4206,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z928,(R (R Z5019 u14 14) u78 78),Z928,Z928⟩,⟨Z1773,Z5692,Z1773,Z1773⟩,⟨(R u57 Z3022 57),(R (R Z6913 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z247,Z4570,Z247,Z247⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5258,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u57 Z2095 57),(R Z5858 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,(R (R Z7255 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z489 u78 78),Z4820,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u84 Z1422 84),Z5402,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2396 u78 78),(R (R Z6280 u44 44) u108 108),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3611,(R (R Z7608 u44 44) u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4947 u14 14) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1602 u79 79),(R Z5555 u117 117),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2629,Z6576,Z2629,Z2629⟩,Z3880⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4294,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z999 84),(R (R (R Z5038 u14 14) u78 78) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1818,Z5741,Z1818,Z1818⟩,⟨(R u121 Z3060 121),Z7016,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4654,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1268 121),Z5285,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5992 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3430,(R (R Z7328 u44 44) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z529,Z4852,Z529,Z529⟩,⟨Z1447,(R Z5450 u117 117),Z1447,Z1447⟩,⟨Z2428,(R Z6344 u116 116),Z2428,Z2428⟩,⟨Z3680,(R (R Z7694 u28 28) u88 88),Z3680,Z3680⟩⟩,⟨⟨Z801,(R (R Z4966 u14 14) u78 78),Z801,Z801⟩,⟨Z1659,Z5590,Z1659,Z1659⟩,⟨Z2680,Z6644,Z2680,Z2680⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4386,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1051,Z5199,Z1051,Z1051⟩,⟨Z1885,Z5777,Z1885,Z1885⟩,⟨(R u126 Z3205 126),(R Z7085 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z387,(R (R Z4740 u14 14) u78 78),Z387,Z387⟩,⟨Z1325,Z5321,Z1325,Z1325⟩,⟨Z2226,Z6052,Z2226,Z2226⟩,⟨Z3498,(R (R (R Z7440 u44 44) u88 88) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z573,(R Z4890 u117 117),Z573,Z573⟩,⟨Z1498,Z5487,Z1498,Z1498⟩,⟨Z2484,Z6426,Z2484,Z2484⟩,⟨Z3757,(R (R Z7757 u28 28) u116 116),Z3757,Z3757⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4983 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,Z5626,Z1706,Z1706⟩,⟨(R u119 (R (R Z2877 u103 103) u117 117) 119),(R Z6754 u28 28),(R u119 (R (R Z2877 u103 103) u117 117) 119),(R u119 (R (R Z2877 u103 103) u117 117) 119)⟩,(R (R Z4059 u14 14) u78 78)⟩⟩,⟨⟨⟨Z156,Z4490,Z156,Z156⟩,⟨Z1108,Z5223,Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R Z5813 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3321,(R (R (R Z7168 u44 44) u108 108) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z436,Z4776,Z436,Z436⟩,⟨Z1369,Z5364,Z1369,Z1369⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6154 u44 44) u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3564,(R Z7486 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z599,(R (R Z4930 u14 14) u78 78),Z599,Z599⟩,⟨Z1562,Z5515,Z1562,Z1562⟩,⟨(R u54 Z2561 54),(R Z6506 u88 88),(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3833,(R (R (R Z7828 u44 44) u108 108) u116 116),Z3833,Z3833⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z5001 u14 14) u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1754,Z5664,Z1754,Z1754⟩,⟨(R u121 Z2957 121),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4091 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4234,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),(R (R Z5023 u14 14) u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,(R Z5698 u117 117),Z1788,Z1788⟩,⟨(R u57 Z3032 57),(R (R Z6955 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z289,Z4590,Z289,Z289⟩,⟨Z1196,(R Z5264 u117 117),Z1196,Z1196⟩,⟨(R u121 Z2112 121),(R Z5871 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3385,(R Z7263 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z493,Z4828,Z493,Z493⟩,⟨Z1427,(R Z5414 u117 117),Z1427,Z1427⟩,⟨Z2404,Z6304,Z2404,Z2404⟩,⟨Z3616,(R (R (R Z7628 u44 44) u108 108) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4952 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,Z5566,Z1606,Z1606⟩,⟨Z2637,Z6590,Z2637,Z2637⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4318,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R Z5043 u14 14) u78 78) u117 117),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨Z1834,Z5753,Z1834,Z1834⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7025 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4674,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),Z5297,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2183 u108 108),Z6002,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3441,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z543,(R Z4864 u117 117),Z543,Z543⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5460 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6364 u28 28),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3713,(R (R (R Z7714 u44 44) u88 88) u108 108),Z3713,Z3713⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R (R Z4970 u14 14) u78 78),(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨(R u1 Z1674 1),Z5596,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u54 Z2726 54),Z6664,(R u54 Z2726 54),(R u54 Z2726 54)⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4430,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5204 u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5785 u117 117),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z3211,(R Z7108 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4744 u14 14) u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1337,Z5343,Z1337,Z1337⟩,⟨Z2235,Z6068,Z2235,Z2235⟩,⟨Z3505,(R (R Z7451 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z578,(R Z4899 u117 117),Z578,Z578⟩,⟨(R u126 Z1535 126),Z5494,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2507,Z6440,Z2507,Z2507⟩,⟨Z3762,(R (R Z7772 u44 44) u108 108),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4987 u14 14) u78 78) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,Z5633,Z1724,Z1724⟩,⟨(R u57 Z2945 57),(R (R Z6775 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4066 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4510,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5231 u117 117),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u104 Z2067 104),Z5821,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3333,Z7185,Z3333,Z3333⟩⟩,⟨⟨Z460,Z4782,Z460,Z460⟩,⟨Z1375,Z5376,Z1375,Z1375⟩,⟨Z2336,Z6172,Z2336,Z2336⟩,⟨Z3572,(R (R Z7529 u28 28) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4935 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1577,Z5525,Z1577,Z1577⟩,⟨(R u54 Z2572 54),(R (R (R Z6520 u44 44) u88 88) u108 108),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3841⟩,⟨⟨(R u84 Z901 84),(R (R Z5005 u14 14) u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1758,Z5670,Z1758,Z1758⟩,⟨(R u121 Z2961 121),Z6849,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4098 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4262,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z945 84),(R (R Z5029 u14 14) u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1794,Z5711,Z1794,Z1794⟩,⟨(R u121 Z3046 121),(R (R Z6978 u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z296 u69 69),Z4602,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5270,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2121 121),Z5964,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3413,Z7275,Z3413,Z3413⟩⟩,⟨⟨Z503,(R Z4834 u117 117),Z503,Z503⟩,⟨(R u84 Z1431 84),(R Z5427 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2409,Z6316,Z2409,Z2409⟩,⟨Z3642,(R (R Z7656 u44 44) u108 108),Z3642,Z3642⟩⟩,⟨⟨Z775,(R (R Z4956 u14 14) u78 78),Z775,Z775⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5576,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u119 Z2656 119),Z6604,(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z3967⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4338,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R Z5049 u14 14) u78 78),(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R u104 Z1851 104),Z5760,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7049 u44 44) u108 108),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4706,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1282,(R Z5303 u117 117),Z1282,Z1282⟩,⟨(R Z2188 u108 108),(R (R Z6016 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3447,(R (R Z7379 u44 44) u108 108),Z3447,Z3447⟩⟩,⟨⟨Z547,(R Z4872 u117 117),Z547,Z547⟩,⟨Z1481,Z5468,Z1481,Z1481⟩,⟨(R (R Z2453 u79 79) u103 103),Z6404,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3719,(R Z7734 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R Z809 u79 79),(R (R Z4974 u14 14) u78 78),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u65 Z1692 65),Z5608,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R (R Z6694 u44 44) u108 108) u116 116),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4446,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,Z5211,Z1077,Z1077⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5796,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u119 Z3254 119),(R Z7129 u28 28),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4749 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z5352,Z1341,Z1341⟩,⟨(R Z2239 u108 108),(R (R Z6086 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3522,(R Z7466 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z586,(R (R Z4922 u14 14) u78 78),Z586,Z586⟩,⟨(R Z1547 u78 78),Z5502,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u57 Z2521 57),Z6472,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3789,(R (R Z7791 u44 44) u108 108),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4992 u14 14) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1741,Z5641,Z1741,Z1741⟩,⟨(R u121 Z2949 121),Z6786,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4074 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4531,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1132 7),Z5241,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5838,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3351,(R Z7200 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z470,Z4799,Z470,Z470⟩,⟨Z1384,Z5383,Z1384,Z1384⟩,⟨Z2345,Z6206,Z2345,Z2345⟩,⟨Z3589,(R (R Z7561 u44 44) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),(R (R Z4939 u14 14) u78 78),(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨Z1583,Z5534,Z1583,Z1583⟩,⟨(R Z2584 u58 58),(R (R Z6528 u88 88) u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3860⟩,⟨⟨(R u84 Z905 84),(R (R Z5010 u14 14) u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1762,Z5674,Z1762,Z1762⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6865 u44 44) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4106 u14 14) u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4278,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z952 84),(R (R Z5034 u14 14) u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1814 u103 103),(R Z5734 u117 117),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 Z3056 121),(R (R Z6999 u28 28) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4630,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1244 57),Z5277,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2128 121),Z5978,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3424,(R (R (R Z7288 u44 44) u108 108) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z518,Z4847,Z518,Z518⟩,⟨(R u84 Z1437 84),Z5438,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2418,(R (R Z6334 u44 44) u108 108),Z2418,Z2418⟩,⟨Z3649,(R Z7676 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4961 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5586,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2663 u116 116),Z6620,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z3975 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4362,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1041,(R (R Z5056 u14 14) u78 78),Z1041,Z1041⟩,⟨Z1873,(R Z5770 u117 117),Z1873,Z1873⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7078 u44 44) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4736 u14 14) u78 78),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5309 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2207,Z6034,Z2207,Z2207⟩,⟨Z3472,(R (R Z7407 u44 44) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4883,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1490,Z5475,Z1490,Z1490⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6416,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3738,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3738,Z3738⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4979 u14 14) u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1700 65),Z5615,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z6727 u44 44) u108 108),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R (R Z4053 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4470,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z5216,Z1088,Z1088⟩,⟨(R u104 Z1961 104),Z5805,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3317,(R (R Z7148 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z427 65),Z4772,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),Z5357,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z6118,Z2310,Z2310⟩,⟨Z3547,(R (R Z7475 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4926 u14 14) u78 78),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1557,Z5509,Z1557,Z1557⟩,⟨(R u121 Z2547 121),(R Z6488 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3805,(R (R (R Z7813 u44 44) u108 108) u116 116),Z3805,Z3805⟩⟩,⟨⟨(R Z886 u20 20),(R (R Z4996 u14 14) u78 78),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1749,(R Z5649 u117 117),Z1749,Z1749⟩,⟨(R u121 Z2953 121),(R (R Z6802 u44 44) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4086 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4562,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),Z5252,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R Z2078 u103 103) 104),(R Z5849 u117 117),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨Z3357,(R (R Z7234 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z482,(R Z4809 u117 117),Z482,Z482⟩,⟨Z1391,Z5391,Z1391,Z1391⟩,⟨(R u126 Z2382 126),Z6224,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3596,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4943 u14 14) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1590,Z5544,Z1590,Z1590⟩,⟨(R Z2611 u118 118),(R (R (R Z6556 u28 28) u44 44) u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3864⟩,⟨⟨Z909,(R (R Z5014 u14 14) u78 78),Z909,Z909⟩,⟨Z1766,Z5686,Z1766,Z1766⟩,⟨Z3018,(R (R (R Z6879 u44 44) u108 108) u116 116),Z3018,Z3018⟩,(R (R Z4118 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28720 ok28720)
