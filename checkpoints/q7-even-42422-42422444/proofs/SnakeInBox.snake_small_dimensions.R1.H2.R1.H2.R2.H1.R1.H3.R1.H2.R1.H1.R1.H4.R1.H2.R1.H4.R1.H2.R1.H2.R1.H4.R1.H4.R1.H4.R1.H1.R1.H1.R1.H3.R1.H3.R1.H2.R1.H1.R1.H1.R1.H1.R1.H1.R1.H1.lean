import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33095 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855211858086892765208) (lf 57349) (lf 57349)) (node (lf 1008894837687255184) (lf 1116992771199696950) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13490495621) (lf 1130485979774369812) (lf 13490495621) (lf 13490495621)) (node (lf 1080995317645164718) (lf 855771895499833376) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 13490135177) (lf 136349643374616) (lf 13490135177) (lf 13490135177)) (node (lf 11812503688) (lf 109964048269376) (lf 11812503688) (lf 11812503688)) (node (lf 44535388921869) (lf 1130534359360454692) (lf 44535388921869) (lf 44535388921869)) (node (lf 17249018049) (lf 891809490222497840) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013723795) (lf 8412679153700431380508) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645491191824) (lf 7114276940) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287348809) (lf 138004682096720) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309863) (lf 122052770775120) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 136350985551916) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 8486529217773582450784) (lf 12953559213) (lf 12953559213)) (node (lf 1603338648727339076) (lf 999876089399148556) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3457383))) (node (node (node (lf 1597573) (lf 1080947480969297944) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 8855464076158700388406) (lf 12013887651) (lf 12013887651)) (node (lf 127008023109831) (lf 1130494776001740822) (lf 127008023109831) (lf 127008023109831)) (node (lf 974947) (lf 792723701350400036) (lf 974947) (lf 974947))) (node (node (lf 85771571798148) (lf 9150395794262824747036) (lf 85771571798148) (lf 85771571798148)) (node (lf 26941055131661) (lf 8412724209487914467392) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1130514568553513002) (lf 7449862223) (lf 7449862223)) (node (lf 3482023) (lf 13288276038) (lf 3482023) (lf 3482023))) (node (node (lf 99516339658901) (lf 123155772080156) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686353) (lf 15435874380) (lf 16174686353) (lf 16174686353)) (node (lf 6376087579) (lf 9127526408) (lf 6376087579) (lf 6376087579)) (lf 3522869)) (node (node (lf 2214830107) (lf 8855337974269622157364) (lf 2214830107) (lf 2214830107)) (node (lf 105565935550638) (lf 1080989262411546724) (lf 105565935550638) (lf 105565935550638)) (node (lf 108203214782563847118798918) (lf 720658409120333846) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408249))) (node (node (node (lf 2483200005) (lf 1035911484024651800) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 13422362682) (lf 11611185285) (lf 11611185285)) (node (lf 57729259986953) (lf 1130496975293464602) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023543) (lf 122056931524646) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 1008892084880883740) (lf 1695879) (lf 1695879)) (node (lf 8707655931444491223180) (lf 109958276939848) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553901350691461164236816) (lf 16845946950) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3244303) (lf 7305793463174249873470) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279781031942) (lf 9150404810258172526636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856916) (lf 8855446079352376918102) (lf 169328347856916) (lf 169328347856916)) (node (lf 12913148743045081579550) (lf 7010438364923710062604) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3342661)) (node (node (lf 846764701413179532) (lf 1008905279020679220) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1153027620231151776) (lf 1130485978969063432) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 57731273498697) (lf 882787996242837526) (lf 57731273498697) (lf 57731273498697)) (lf 105560230330375))) (node (node (node (lf 581639) (lf 1116976278525394968) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 1026943867054456890) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 1130507970812559392) (lf 1663051) (lf 1663051)) (node (lf 206716307161176) (lf 792726999885283370) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11879456909) (lf 900805693421453340) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 125357748158536) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 138001863344196) (lf 1761367) (lf 1761367)) (node (lf 3195163) (lf 107758045757508) (lf 3195163) (lf 3195163))) (node (node (lf 18143619751945) (lf 963864884297777196) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841239) (lf 1080987063388209242) (lf 105015642841239) (lf 105015642841239)) (node (lf 140752589668512) (lf 91268860657676) (lf 140752589668512) (lf 140752589668512)) (lf 3293521)) (node (node (lf 87045020344130017658339344) (lf 100061598400566) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161600707) (lf 1130484879725854732) (lf 14161600707) (lf 14161600707)) (node (lf 131957302001836) (lf 891797394520850458) (lf 131957302001836) (lf 131957302001836)) (lf 15435874315)))) (node (node (node (node (lf 548869) (lf 7379508360984463310872) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 8855401025763917086774) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 1130496974890811412) (lf 1630279) (lf 1630279)) (node (lf 62129856913457) (lf 891800694129475616) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 352267) (lf 8486276978811053899804) (lf 352267) (lf 352267)) (node (lf 58827831894059) (lf 1026926274868248640) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436448781) (lf 1130507971215212582) (lf 5436448781) (lf 5436448781)) (node (lf 3162371) (lf 12751339582) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 117658213859356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 1026943867054456908) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106505241) (lf 1130534363252768862) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244331) (lf 1071978764487688286) (lf 3244331) (lf 3244331))) (node (node (lf 50031738707987) (lf 100067638165556) (lf 50031738707987) (lf 50031738707987)) (node (lf 12684992669) (lf 1035951066711900256) (lf 12684992669) (lf 12684992669)) (node (lf 125909316706469) (lf 91269397528596) (lf 125909316706469) (lf 125909316706469)) (lf 3162479))) (node (node (node (lf 1335443) (lf 8855301930079440338968) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 8855473083357955145782) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466157489772093574) (lf 1130507970141470742) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1666396739890462770) (lf 11006574628) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 253969) (lf 819740899189112860) (lf 253969) (lf 253969)) (node (lf 1351106279510409228) (lf 8486529200181396406336) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972615) (lf 138000118644778) (lf 14966972615) (lf 14966972615)) (node (lf 3211529) (lf 13556711498) (lf 3211529) (lf 3211529))) (node (node (lf 12147957909) (lf 1035913683316555804) (lf 12147957909) (lf 12147957909)) (node (lf 3691421747) (lf 1117024657037197388) (lf 3691421747) (lf 3691421747)) (node (lf 745549) (lf 7231979435594699227144) (lf 745549) (lf 745549)) (lf 3391803)) (node (node (lf 2214830101) (lf 98962086920244) (lf 2214830101) (lf 2214830101)) (node (lf 175926223028272) (lf 136354743648356) (lf 175926223028272) (lf 175926223028272)) (node (lf 127008828350631) (lf 93468555034646) (lf 127008828350631) (lf 127008828350631)) (lf 3506553))) (node (node (node (lf 10000343173) (lf 10201169944) (lf 10000343173) (lf 10000343173)) (node (lf 15369281669) (lf 126450682921018) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745221) (lf 1130511268944838682) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798679) (lf 855775195645329446) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140957193) (lf 10469457948) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 8265105225299742343240) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 16846143582) (lf 5839151123) (lf 5839151123)) (node (lf 3178773) (lf 8191246185913173721150) (lf 3178773) (lf 3178773))) (node (node (lf 819738705199775878) (lf 1080958476085575724) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103915996881045) (lf 125358687682646) (lf 103915996881045) (lf 103915996881045)) (node (lf 15034212558) (lf 5903651734897633214476) (lf 15034212558) (lf 15034212558)) (lf 3260743)) (node (node (lf 6375612447) (lf 8855446060660679245876) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 1130494775062216712) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 82469278318614) (lf 66528037642341) (lf 66528037642341)) (lf 1008916276754251848))) (node (node (node (lf 1630343) (lf 8855446045267516456984) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 1080989262411497530) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979639883) (lf 1130525562998865952) (lf 58829979639883) (lf 58829979639883)) (node (lf 17181909238) (lf 122057199960106) (lf 17181909238) (lf 17181909238))) (node (node (lf 792721505079361672) (lf 900805694495195164) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12819226795) (lf 13422641224) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 138001997561926) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211553) (lf 909835983359918150) (lf 3211553) (lf 3211553))) (node (node (lf 10330573015638421454868) (lf 11543461932) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 135802505322647) (lf 1080989262411497562) (lf 135802505322647) (lf 135802505322647)) (node (lf 6778806339) (lf 792710506137124876) (lf 6778806339) (lf 6778806339)) (lf 3227993)) (node (node (lf 87046201075363972919787536) (lf 12214288438) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 1130493675819008012) (lf 1613893) (lf 1613893)) (node (lf 62129856929839) (lf 765699902952259616) (lf 62129856929839) (lf 62129856929839)) (lf 702645108646051864)))) (node (node (node (node (lf 286731) (lf 98966247473176) (lf 286731) (lf 286731)) (node (lf 3422871587) (lf 1035927976699183158) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768226848774) (lf 1130512368053829652) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1657386792662138928) (lf 87967910264864) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 42334217805837) (lf 810733698726395932) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 963875879414054976) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 137999850078246) (lf 5436465223) (lf 5436465223)) (node (lf 3227907) (lf 130854635290686) (lf 3227907) (lf 3227907))) (node (node (lf 29139004497941) (lf 85769021243420) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460909) (lf 15033172044) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769369) (lf 675614716802023432) (lf 66526963769369) (lf 66526963769369)) (lf 3178801)) (node (node (lf 85232590957989897410068490) (lf 1080962874132086836) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211759) (lf 15033253984) (lf 35738356211759) (lf 35738356211759)) (node (lf 125909249589412) (lf 122055723565076) (lf 125909249589412) (lf 125909249589412)) (lf 3408241))) (node (node (node (lf 1089541) (lf 900803494398197784) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 9150666024534118629430) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964805) (lf 137998776270870) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023603) (lf 93469628776486) (lf 2023603) (lf 2023603))) (node (node (lf 253959) (lf 8412535038512355262492) (lf 253959) (lf 253959)) (node (lf 130303739125925) (lf 126456722931776) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395977) (lf 1130512369932877872) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326217) (lf 852048) (lf 3326217) (lf 3326217))) (node (node (lf 12147925125) (lf 1116978477548781596) (lf 12147925125) (lf 12147925125)) (node (lf 12282405043) (lf 1026938369496268886) (lf 12282405043) (lf 12282405043)) (node (lf 630813) (lf 891787498916200456) (lf 630813) (lf 630813)) (lf 3375425)) (node (node (lf 86322065875085) (lf 98963160662068) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421857) (lf 9150666050922397696102) (lf 106115691421857) (lf 106115691421857)) (node (lf 1108016365720846534) (lf 10067050518) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3416479))) (node (node (node (lf 11074117765) (lf 8486466127796380549144) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 1008923970718318650) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874249) (lf 137999044771866) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712130775) (lf 8191246172719034187814) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214731785) (lf 864776896402423836) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 1008916274136957000) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 1130512370872401982) (lf 1728659) (lf 1728659)) (node (lf 3162391) (lf 104459510874174) (lf 3162391) (lf 3162391))) (node (node (lf 963870385950048390) (lf 105564659515436) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 846776247694688404) (lf 1117010363385987158) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510338129) (lf 7305631306099873546252) (lf 6510338129) (lf 6510338129)) (lf 3490121)) (node (node (lf 4228112407) (lf 8855473082258443518004) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 1130507969201946632) (lf 5033746499) (lf 5033746499)) (node (lf 13282196226605860044872) (lf 7010483408616565243930) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 117653784674311))) (node (node (node (lf 9740205138888510980100) (lf 8855464059666025971736) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11208532105) (lf 15435874362) (lf 11208532105) (lf 11208532105)) (node (lf 99740291233317385855918090) (lf 1130496975964553252) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056429) (lf 891806191687614506) (lf 2056429) (lf 2056429))) (node (node (lf 5570207763) (lf 1008892084881031196) (lf 5570207763) (lf 5570207763)) (node (lf 16040583343) (lf 117653784674380) (lf 16040583343) (lf 16040583343)) (node (lf 122609976533143) (lf 138002265931850) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178789) (lf 1071965570348023878) (lf 3178789) (lf 3178789))) (node (node (lf 88520954929289) (lf 8486529189186280128556) (lf 88520954929289) (lf 88520954929289)) (node (lf 1107986125593821334) (lf 1080990361923141722) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15369789635) (lf 111060070252556) (lf 15369789635) (lf 15369789635)) (lf 3162463)) (node (node (lf 106113677893777) (lf 109963377180726) (lf 106113677893777) (lf 106113677893777)) (node (lf 55530236715013) (lf 16845471756) (lf 55530236715013) (lf 55530236715013)) (node (lf 13503521126143666798638) (lf 111061412429856) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 702645110793535512)))) (node (node (node (node (lf 548899) (lf 100065759117336) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 8855446061760190873654) (lf 15235063971) (lf 15235063971)) (node (lf 118211393167559) (lf 1130534358286712852) (lf 118211393167559) (lf 118211393167559)) (node (lf 132507124990128) (lf 93469494558756) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 81000834017453136398098442) (lf 8264952078723155656732) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11544125602) (lf 1008911876090445888) (lf 11544125602) (lf 11544125602)) (node (lf 6375989323) (lf 1130500274902138922) (lf 6375989323) (lf 6375989323)) (node (lf 3318163) (lf 13154058308) (lf 3318163) (lf 3318163))) (node (node (lf 99516339626131) (lf 8412724189696705167388) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607917) (lf 15301640268) (lf 132504104607917) (lf 132504104607917)) (node (lf 12691900403601495359512) (lf 107761266884616) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3375413)) (node (node (lf 1269906) (lf 8855301945472603127860) (lf 1269906) (lf 1269906)) (node (lf 106115691372719) (lf 1035953265735155812) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029942616135) (lf 7010456384819777716246) (lf 61029942616135) (lf 61029942616135)) (lf 3391859))) (node (node (node (lf 4630585349) (lf 963853888912982040) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499043) (lf 963875879145439290) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729796874311) (lf 1130534358420930582) (lf 57729796874311) (lf 57729796874311)) (node (lf 1859795) (lf 108862791794726) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 100066027552796) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 109957203198024) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553310987325458780586000) (lf 1130525564072607792) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3260685) (lf 15972810840) (lf 3260685) (lf 3260685))) (node (node (lf 84022336846697872777953286) (lf 8855247897879028072492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 1117010363385856086) (lf 12282388627) (lf 12282388627)) (node (lf 53332690001951) (lf 999873890375893000) (lf 53332690001951) (lf 53332690001951)) (lf 3547567)) (node (node (lf 720662262378037388) (lf 963869282344288308) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115557105825) (lf 16643981418) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108016365720617126) (lf 7453340372176197894166) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 94565113888779))) (node (node (node (lf 13221798021) (lf 1008889885857890328) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 126450683035706) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490503876) (lf 1130494776672829472) (lf 13490503876) (lf 13490503876)) (node (lf 16577650871) (lf 8781650069469870669862) (lf 16577650871) (lf 16577650871))) (node (node (lf 5436088337) (lf 8855301932278463594524) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 123158724870216) (lf 4228243495) (lf 4228243495)) (node (lf 1720516) (lf 1130525565012131902) (lf 1720516) (lf 1720516)) (node (lf 3293463) (lf 891820483728162884) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346069) (lf 1026915279751970860) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512784544503578662) (lf 136353804124246) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287299617) (lf 8781370831999322030092) (lf 53332287299617) (lf 53332287299617)) (lf 3178833)) (node (node (lf 35736342732825) (lf 131953475846196) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624713411) (lf 137997836812296) (lf 13624713411) (lf 13624713411)) (node (lf 1630361895557480490) (lf 10335485978) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 737287))) (node (node (node (lf 13490004101) (lf 1080947480969691160) (lf 13490004101) (lf 13490004101)) (node (lf 11812520100) (lf 16643981370) (lf 11812520100) (lf 11812520100)) (node (lf 1663170) (lf 1130512369127571492) (lf 1663170) (lf 1663170)) (node (lf 1941693) (lf 11811881008) (lf 1941693) (lf 1941693))) (node (node (lf 10403094675) (lf 1080949679992700956) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 1080981565829988428) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553951382) (lf 1130534361910591562) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162407) (lf 111057654382666) (lf 3162407) (lf 3162407))) (node (node (lf 87971199107220) (lf 126455380754476) (lf 87971199107220) (lf 87971199107220)) (node (lf 1414164371814629418) (lf 136347495776346) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1035953273856082082) (lf 9396092940) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375461)) (node (node (lf 123705863905425) (lf 1026920777310109750) (lf 123705863905425) (lf 123705863905425)) (node (lf 13490495683) (lf 137998105182220) (lf 13490495683) (lf 13490495683)) (node (lf 132507192058031) (lf 10738270240) (lf 132507192058031) (lf 132507192058031)) (lf 8855139800492854706200))))) (node (node (node (node (node (lf 90117) (lf 9150359763266782461976) (lf 90117) (lf 90117)) (node (lf 1008911880453062808) (lf 12214435894) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 125907571875973) (lf 1130488178797658132) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407076245678) (lf 855771896036704288) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7379382255801213173892) (lf 774704902915325980) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 963875879145537600) (lf 1400875) (lf 1400875)) (node (lf 5167996997) (lf 1130496976098770982) (lf 5167996997) (lf 5167996997)) (node (lf 17248952545) (lf 1071953475720249392) (lf 17248952545) (lf 17248952545))) (node (node (lf 14161207443) (lf 8486466129995403804700) (lf 14161207443) (lf 14161207443)) (node (lf 11216124835161333678096) (lf 131948912263244) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526963769431) (lf 138003608223832) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326247) (lf 130849266532432) (lf 3326247) (lf 3326247))) (node (node (lf 50029725442067) (lf 7896026217641687826484) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559197) (lf 8855464099248444571744) (lf 12953559197) (lf 12953559197)) (node (lf 1603338648727339044) (lf 1071933684510949388) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342697))) (node (node (node (lf 1204359) (lf 10201022488) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 9150611981338590085174) (lf 15235113123) (lf 15235113123)) (node (lf 7896134315035445444742) (lf 1130496975025029142) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 974899) (lf 104464611000356) (lf 974899) (lf 974899))) (node (node (lf 94567664820356) (lf 98966515908636) (lf 94567664820356) (lf 94567664820356)) (node (lf 24741897609229) (lf 1008911876761583680) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 138000118448170) (lf 13893198023) (lf 13893198023)) (node (lf 3514795) (lf 13288407110) (lf 3514795) (lf 3514795))) (node (node (lf 10537345173) (lf 8486529180390187106332) (lf 10537345173) (lf 10537345173)) (node (lf 132504104607889) (lf 131948912394316) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107521051) (lf 122054918258696) (lf 6107521051) (lf 6107521051)) (lf 3359031)) (node (node (lf 15944730714125) (lf 9150485879449511854132) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819284142) (lf 15301689444) (lf 12819284142) (lf 12819284142)) (node (lf 108203214755541699262988326) (lf 90170020102166) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3424633))) (node (node (node (lf 4630683653) (lf 83569997873176) (lf 4630683653) (lf 4630683653)) (node (lf 15369347237) (lf 6040420410) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852101) (lf 1130500273828397082) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121147495) (lf 11140923430) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695919) (lf 1026906483658801180) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486540) (lf 1080973869248512072) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 16845979722) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 882809985938522174) (lf 3260687) (lf 3260687))) (node (node (lf 100615582834835) (lf 100067101294636) (lf 100615582834835) (lf 100615582834835)) (node (lf 169328347742228) (lf 9150593984532266614870) (lf 169328347742228) (lf 169328347742228)) (node (lf 123710025162959) (lf 7305586270103599759372) (lf 123710025162959) (lf 123710025162959)) (lf 3162439)) (node (node (lf 2214846491) (lf 98963160776756) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595480224) (lf 1130488177992351752) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 66528037642343) (lf 891795195497594902) (lf 66528037642343) (lf 66528037642343)) (lf 12885426183))) (node (node (node (lf 1122439) (lf 10201284632) (lf 1122439) (lf 1122439)) (node (lf 12282355879) (lf 15033172026) (lf 12282355879) (lf 12282355879)) (node (lf 50033081294923) (lf 1130512368859136032) (lf 50033081294923) (lf 50033081294923)) (node (lf 206716307046488) (lf 104465013653546) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10805715081) (lf 8265042150715703230492) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 8855473093253559795784) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 1130534361507938372) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244315) (lf 107759119499332) (lf 3244315) (lf 3244315))) (node (node (lf 48930482233365) (lf 8855401020266358947884) (lf 48930482233365) (lf 48930482233365)) (node (lf 100617327796375) (lf 1117015860944044122) (lf 100617327796375) (lf 100617327796375)) (node (lf 17181712544) (lf 93467883945996) (lf 17181712544) (lf 17181712544)) (lf 3342673)) (node (node (lf 87046200935750735069642768) (lf 1035927976698921014) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235342531) (lf 1130485979237498892) (lf 15235342531) (lf 15235342531)) (node (lf 1957999) (lf 999883785980543002) (lf 1957999) (lf 1957999)) (lf 131948912394247)))) (node (node (node (node (lf 155655) (lf 810731500911099928) (lf 155655) (lf 155655)) (node (lf 2617548835) (lf 117659958689846) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 1130500273425743892) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856716849) (lf 8781559994178788212768) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 614411) (lf 8855211860285916020764) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 1035933474257207360) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167947789) (lf 1130512369261789222) (lf 5167947789) (lf 5167947789)) (node (lf 3187075) (lf 12751405118) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 1008892084881145884) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 123152416637004) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882073) (lf 138004682096744) (lf 66526426882073) (lf 66526426882073)) (lf 3260715)) (node (node (lf 85231410240267290920763402) (lf 864790088797077556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864795044384964764) (lf 8855473106447699329120) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 130307497435301) (lf 104463537258516) (lf 130307497435301) (lf 130307497435301)) (lf 3244399))) (node (node (node (lf 1597587) (lf 105563317338136) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 126456051843126) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489704943750) (lf 1130511268676403222) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056439) (lf 122056797306916) (lf 2056439) (lf 2056439))) (node (node (lf 647185) (lf 7896026204447548293148) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 1026926275271098432) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 1130534359763107882) (lf 16040714439) (lf 16040714439)) (node (lf 3227913) (lf 130855440597066) (lf 3227913) (lf 3227913))) (node (node (lf 99516339626117) (lf 8855473069064303984668) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959857203) (lf 16107044940) (lf 3959857203) (lf 3959857203)) (node (lf 745501) (lf 7305766411889671651336) (lf 745501) (lf 745501)) (lf 3162431)) (node (node (lf 1946329101) (lf 1008905279020564532) (lf 1946329101) (lf 1946329101)) (node (lf 175926223028256) (lf 1080990361923174502) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805726941383) (lf 104463671476246) (lf 135805726941383) (lf 135805726941383)) (lf 3539321))) (node (node (node (lf 11074084997) (lf 963853889181499416) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 7114162234) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 1130512368456482842) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798647) (lf 8781505954281794551846) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731789) (lf 7379562406379015110684) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 8855401035659521736776) (lf 3288719403) (lf 3288719403)) (node (lf 12470404365078690807826) (lf 2056296) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3195157) (lf 891817186803892286) (lf 3195157) (lf 3195157))) (node (node (lf 963853893275631750) (lf 11543199788) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103366241173668) (lf 8855473100950141190230) (lf 103366241173668) (lf 103366241173668)) (node (lf 123160269340878) (lf 6272586616372495335436) (lf 123160269340878) (lf 123160269340878)) (lf 3293511)) (node (node (lf 2080595991) (lf 123157382692916) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1130496974085505032) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227529) (lf 999881586957287446) (lf 62129454227529) (lf 62129454227529)) (lf 13422878792))) (node (node (node (lf 1122313) (lf 9150593950447406153752) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 15301640250) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979607107) (lf 137999447556128) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040054) (lf 11409358890) (lf 2040054) (lf 2040054))) (node (node (lf 1204243) (lf 8855337961075482624028) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 9150666034429723279432) (lf 16040452267) (lf 16040452267)) (node (lf 122609976631495) (lf 1130525565549002822) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244321) (lf 108857557385286) (lf 3244321) (lf 3244321))) (node (node (lf 10330573015638421438472) (lf 8412724198492798189612) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 855784546461073558) (lf 1117018059967332442) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7181492323) (lf 792710507210866700) (lf 7181492323) (lf 7181492323)) (lf 3277145)) (node (node (lf 87046201075363972785569808) (lf 7379562420672666271798) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 55530236715075) (lf 1130494775330652172) (lf 55530236715075) (lf 55530236715075)) (node (lf 62129856897071) (lf 96767761055776) (lf 62129856897071) (lf 62129856897071)) (lf 7379400274593406222360)))) (node (node (node (node (lf 548875) (lf 819738700165857304) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 100062672404534) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 1130514567077117972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1657386792259289136) (lf 999887085186564128) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 80999653353768227677749252) (lf 7084360458003596869660) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95669055742114) (lf 8412679173491640680512) (lf 95669055742114) (lf 95669055742114)) (node (lf 6376005711) (lf 1130525563401519142) (lf 6376005711) (lf 6376005711)) (node (lf 3252619) (lf 108864805060676) (lf 3252619) (lf 3252619))) (node (node (lf 29138736029701) (lf 1080949679992815644) (lf 29138736029701) (lf 29138736029701)) (node (lf 11879686289) (lf 1035953265466703948) (lf 11879686289) (lf 11879686289)) (node (lf 66526426767385) (lf 87970057289736) (lf 66526426767385) (lf 66526426767385)) (lf 3211569)) (node (node (lf 10470252690) (lf 12080070708) (lf 10470252690) (lf 10470252690)) (node (lf 35738356211743) (lf 9150666047623862812768) (lf 35738356211743) (lf 35738356211743)) (node (lf 1062975421309026468) (lf 9932963860) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457393))) (node (node (node (lf 872488965) (lf 8265042148516679974936) (lf 872488965) (lf 872488965)) (node (lf 11611185315) (lf 131953610063926) (lf 11611185315) (lf 11611185315)) (node (lf 57729259987013) (lf 137998776336406) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056419) (lf 96768163708966) (lf 2056419) (lf 2056419))) (node (node (lf 385055) (lf 8486322014807327686684) (lf 385055) (lf 385055)) (node (lf 130303739125901) (lf 12885770304) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418185) (lf 1130514568956166192) (lf 62127843418185) (lf 62127843418185)) (node (lf 3178765) (lf 15972810832) (lf 3178765) (lf 3178765))) (node (node (lf 6641530511650192507012) (lf 10469851164) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170915) (lf 1035945568885227606) (lf 12148170915) (lf 12148170915)) (node (lf 1567305452923486236) (lf 891787499989942280) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3408193)) (node (node (lf 88521223348365) (lf 1080962874132234292) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691323553) (lf 131956831289446) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846502) (lf 10067181590) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 8855401009271242670104) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 1080981565829988410) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745161) (lf 1130525562596212762) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712130743) (lf 891803992664358950) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473609) (lf 8265006121918684200988) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 1080973869248626760) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 1130514569895690302) (lf 14430134467) (lf 14430134467)) (node (lf 3211543) (lf 999903577189777470) (lf 3211543) (lf 3211543))) (node (node (lf 1253401) (lf 7896107278036934131756) (lf 1253401) (lf 1253401)) (node (lf 103366241058964) (lf 14362165334) (lf 103366241058964) (lf 103366241058964)) (node (lf 53332690018385) (lf 7453205258689818394636) (lf 53332690018385) (lf 53332690018385)) (lf 3162443)) (node (node (lf 6375596055) (lf 126455917625396) (lf 6375596055) (lf 6375596055)) (node (lf 5570617411) (lf 1130512367248523272) (lf 5570617411) (lf 5570617411)) (node (lf 61030076604459) (lf 720660608143589402) (lf 61030076604459) (lf 61030076604459)) (lf 1035945568885194763))) (node (node (node (lf 9740205143287027277830) (lf 9150611964845915668504) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879637129) (lf 131948912394298) (lf 11879637129) (lf 11879637129)) (node (lf 99740291233317385788735498) (lf 1130500274499485732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056381) (lf 1071950177185366058) (lf 2056381) (lf 2056381))) (node (node (lf 1812127763) (lf 1026906483658948636) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 1008923970718318668) (lf 1450033) (lf 1450033)) (node (lf 135804653068439) (lf 138002265997386) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195173) (lf 999907975907491910) (lf 3195173) (lf 3195173))) (node (node (lf 88520954912905) (lf 1026915280154820652) (lf 88520954912905) (lf 88520954912905)) (node (lf 1107989974220062870) (lf 1117019159478976602) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15369789603) (lf 9395896332) (lf 15369789603) (lf 15369789603)) (lf 3277151)) (node (node (lf 123705863938193) (lf 963870381587398710) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953832472922519257092) (lf 1130507969470382092) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13503521126143398363182) (lf 10738073632) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 8264843990133075312664)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83567984459800) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 9150593966940080570422) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 1130488178931875862) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153054011731837104) (lf 765702102512386084) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 95118293082253) (lf 8412526031313100505116) (lf 95118293082253) (lf 95118293082253)) (node (lf 11678343330) (lf 1026926274868363328) (lf 11678343330) (lf 11678343330)) (node (lf 7449731147) (lf 16845717546) (lf 7449731147) (lf 7449731147)) (node (lf 3326211) (lf 122058944790596) (lf 3326211) (lf 3326211))) (node (node (lf 10537312403) (lf 8486511165991677591580) (lf 10537312403) (lf 10537312403)) (node (lf 132503030833297) (lf 126450951569484) (lf 132503030833297) (lf 132503030833297)) (node (lf 103972048137830297584074776) (lf 108860778528776) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3391797)) (node (node (lf 1286173) (lf 7896107282434980642868) (lf 1286173) (lf 1286173)) (node (lf 105565935550638) (lf 8855473108646722584676) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029942616103) (lf 87970996813846) (lf 61029942616103) (lf 61029942616103)) (lf 3424627))) (node (node (node (lf 1409392645) (lf 83568924131352) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 105560230330426) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 1130491477735243802) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859763) (lf 111061815083046) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 85767007715356) (lf 1433745) (lf 1433745)) (node (lf 130303739076749) (lf 1008916274136842312) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901283135817486237712) (lf 138000521297968) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326221) (lf 14899019870) (lf 3326221) (lf 3326221))) (node (node (lf 84023517438318590189256710) (lf 98967589650476) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 819754100241744018) (lf 14362034262) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 105784551419033653416149022) (lf 74773770731528) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195205)) (node (node (lf 846764701413228692) (lf 8265105214304626065460) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 141300197630113) (lf 136355548954736) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870067985174806694) (lf 855766397941694486) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 100059450884103))) (node (node (node (lf 73735) (lf 1026904284635807768) (lf 73735) (lf 73735)) (node (lf 10847144912193109417990) (lf 7114276922) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 110514207752328) (lf 1130496975696117792) (lf 110514207752328) (lf 110514207752328)) (node (lf 2039929) (lf 1071947978162110502) (lf 2039929) (lf 2039929))) (node (node (lf 5436219409) (lf 105563585773596) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 8486529204579442917448) (lf 7449468967) (lf 7449468967)) (node (lf 1720468) (lf 138001460822078) (lf 1720468) (lf 1720468)) (node (lf 3326231) (lf 891820484265033796) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768329) (lf 1035922479140929580) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578646) (lf 1026943867054456922) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17181712606) (lf 90169349013516) (lf 17181712606) (lf 17181712606)) (lf 3211601)) (node (node (lf 53328528777241) (lf 136351522422836) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161584323) (lf 1130525561388253192) (lf 14161584323) (lf 14161584323)) (node (lf 16175177957) (lf 122056126218266) (lf 16175177957) (lf 16175177957)) (lf 1106010))) (node (node (node (lf 10268844169) (lf 10201415704) (lf 10268844169) (lf 10268844169)) (node (lf 96768164659336) (lf 900825483691229248) (lf 96768164659336) (lf 96768164659336)) (node (lf 13826089154) (lf 1130514568150859812) (lf 13826089154) (lf 13826089154)) (node (lf 140754267504828) (lf 122057602613296) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 12013707411) (lf 1116978477548535836) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672337) (lf 1117010363385823308) (lf 62125695672337) (lf 62125695672337)) (node (lf 1108003719927611542) (lf 16845045840) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211559) (lf 111057654448202) (lf 3211559) (lf 3211559))) (node (node (lf 84122707067016) (lf 11543593004) (lf 84122707067016) (lf 84122707067016)) (node (lf 1414164371814629402) (lf 868442) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1876069) (lf 130851279847436) (lf 1876069) (lf 1876069)) (lf 3391845)) (node (node (lf 123708011454617) (lf 1035927976699068470) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907571876035) (lf 1130525561656688652) (lf 125907571876035) (lf 125907571876035)) (node (lf 131957436235982) (lf 130852622024736) (lf 131957436235982) (lf 131957436235982)) (lf 85772107743256))))) (node (node (node (node (node (lf 155653) (lf 94568200896536) (lf 155653) (lf 155653)) (node (lf 1008911880453062800) (lf 963870381855916086) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15369543813) (lf 1130491477332590612) (lf 15369543813) (lf 15369543813)) (node (lf 1974385) (lf 8191210140623480274976) (lf 1974385) (lf 1974385))) (node (node (lf 106507) (lf 7895981168451274506268) (lf 106507) (lf 106507)) (node (lf 58827026571307) (lf 105559156686912) (lf 58827026571307) (lf 58827026571307)) (node (lf 42336231399437) (lf 1130500274633703462) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952513) (lf 108864402407486) (lf 17248952513) (lf 17248952513))) (node (node (lf 12013756563) (lf 963856089278496796) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333661712) (lf 136347495645260) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 53332287348761) (lf 138004682096728) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162411) (lf 122052770775128) (lf 3162411) (lf 3162411))) (node (node (lf 50031738724379) (lf 8855256909476329340980) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 9150612004428334268512) (lf 12685058221) (lf 12685058221)) (node (lf 1603336999258325028) (lf 82473304375316) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391851))) (node (node (node (lf 1335431) (lf 7379562404179991855128) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 125356540198966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 1130500273559961622) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811059) (lf 108862657576996) (lf 811059) (lf 811059))) (node (node (lf 94568470151309) (lf 819740897981153308) (lf 94568470151309) (lf 94568470151309)) (node (lf 26941055082509) (lf 8855446067257749012544) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 138000118513706) (lf 14966972619) (lf 14966972619)) (node (lf 3547567) (lf 130855172161606) (lf 3547567) (lf 3547567))) (node (node (lf 99516071190661) (lf 8855464061865049227292) (lf 99516071190661) (lf 99516071190661)) (node (lf 8855301943827497320592) (lf 136347495776332) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232909840411) (lf 9127657480) (lf 52232909840411) (lf 52232909840411)) (lf 3522871)) (node (node (lf 1946378253) (lf 109963242962996) (lf 1946378253) (lf 1946378253)) (node (lf 1581121) (lf 9150666049822886068324) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 91269531746326) (lf 131407143526599) (lf 131407143526599)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 1080947480969445400) (lf 4630814725) (lf 4630814725)) (node (lf 12148056197) (lf 123151745384506) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874309) (lf 16845586458) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121147479) (lf 130853024677926) (lf 8121147479) (lf 8121147479))) (node (node (lf 113261375783046) (lf 1035913683047759900) (lf 113261375783046) (lf 113261375783046)) (node (lf 8707709974640019669132) (lf 1117002666804346952) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107619411) (lf 2056272) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 891817185193279550) (lf 3293455) (lf 3293455))) (node (node (lf 118209782161559) (lf 94564040261676) (lf 118209782161559) (lf 118209782161559)) (node (lf 103915996995733) (lf 123159664394326) (lf 103915996995733) (lf 103915996995733)) (node (lf 123160269340878) (lf 675616916899020812) (lf 123160269340878) (lf 123160269340878)) (lf 3211591)) (node (node (lf 2214846487) (lf 1080962874132348980) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620231053472) (lf 1130491476527284232) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 62129454243913) (lf 891795196571336726) (lf 62129454243913) (lf 62129454243913)) (lf 109960223096904))) (node (node (node (lf 1237127) (lf 8412724187497681911832) (lf 1237127) (lf 1237127)) (node (lf 15503581351) (lf 1035953265466703930) (lf 15503581351) (lf 15503581351)) (node (lf 50032947060803) (lf 1130514567882424352) (lf 50032947060803) (lf 50032947060803)) (node (lf 17181909238) (lf 108863060230186) (lf 17181909238) (lf 17181909238))) (node (node (lf 11879456905) (lf 8412616103305648078876) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 9150620998433449492552) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 1130514570432561222) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293467) (lf 107759119564868) (lf 3293467) (lf 3293467))) (node (node (lf 48929945329673) (lf 117659287601196) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642742935) (lf 15033172058) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913040483) (lf 765688908372852748) (lf 6913040483) (lf 6913040483)) (lf 3277139)) (node (node (lf 87046201075363972919820312) (lf 100062672142390) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 14161633475) (lf 1130488178260787212) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929895) (lf 91270202834976) (lf 62129856929895) (lf 62129856929895)) (lf 6346382606463792283672)))) (node (node (node (node (lf 286727) (lf 810731501850624024) (lf 286727) (lf 286727)) (node (lf 2885984291) (lf 1008906378532306998) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 16845537300) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454063665) (lf 87967910199328) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155085) (lf 9150359765465805717532) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 105560230428736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1130514568285077542) (lf 1695823) (lf 1695823)) (node (lf 3195139) (lf 122058542137406) (lf 3195139) (lf 3195139))) (node (node (lf 29138736029715) (lf 1026906483659063324) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174686383) (lf 1080987063388209228) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769417) (lf 81372987424776) (lf 66526963769417) (lf 66526963769417)) (lf 3375405)) (node (node (lf 85232590831888008332066826) (lf 900818886352912436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 126458870415456) (lf 1564735) (lf 1564735)) (node (lf 129757741859012) (lf 9932767252) (lf 129757741859012) (lf 129757741859012)) (lf 3285391))) (node (node (node (lf 1597603) (lf 900803493458673688) (lf 1597603) (lf 1597603)) (node (lf 55528894275589) (lf 1080963973644107830) (lf 55528894275589) (lf 55528894275589)) (node (lf 1646665) (lf 1130512368188047382) (lf 1646665) (lf 1646665)) (node (lf 2023651) (lf 11006705700) (lf 2023651) (lf 2023651))) (node (node (lf 253963) (lf 819740900128636956) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 8855464081656258527296) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 16845766704) (lf 16040845519) (lf 16040845519)) (node (lf 3260681) (lf 720976) (lf 3260681) (lf 3260681))) (node (node (lf 10537312389) (lf 126454307012636) (lf 10537312389) (lf 10537312389)) (node (lf 3557187603) (lf 16643981388) (lf 3557187603) (lf 3557187603)) (node (lf 794701) (lf 855758701360300040) (lf 794701) (lf 794701)) (lf 3309887)) (node (node (lf 88521223397525) (lf 1026919677798481972) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926222913568) (lf 1117019159479009382) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726941351) (lf 111060741341206) (lf 135805726941351) (lf 135805726941351)) (lf 3187075))) (node (node (node (lf 13221568645) (lf 8265105198911463276568) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 622650) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333810761) (lf 1130514567479771162) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986667575) (lf 882796793409601574) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473613) (lf 864776895462899740) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 9150548940839411433544) (lf 3288719399) (lf 3288719399)) (node (lf 1761491) (lf 16846274670) (lf 1761491) (lf 1761491)) (node (lf 3227925) (lf 8781541996272953114686) (lf 3227925) (lf 3227925))) (node (node (lf 7896026202252887867526) (lf 7896071249239915102252) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103366241173652) (lf 126458199326806) (lf 103366241173652) (lf 103366241173652)) (node (lf 14967029966) (lf 6272613637970259607564) (lf 14967029966) (lf 14967029966)) (lf 3342663)) (node (node (lf 4228112411) (lf 8486529193584326639668) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 1130500272620437512) (lf 5033730115) (lf 5033730115)) (node (lf 66527500738633) (lf 82470352125974) (lf 66527500738633) (lf 66527500738633)) (lf 126450682920971))) (node (node (node (lf 9739988966106397196292) (lf 123155503644696) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 126450951569466) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 1130534359092019232) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2097401) (lf 130853293113386) (lf 2097401) (lf 2097401))) (node (node (lf 1543675923) (lf 109961632350236) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 131954818023496) (lf 12819226791) (lf 12819226791)) (node (lf 122609976631447) (lf 138001997692998) (lf 122609976631447) (lf 122609976631447)) (node (lf 3277089) (lf 108858631127110) (lf 3277089) (lf 3277089))) (node (node (lf 88520954929301) (lf 9150593961442522431532) (lf 88520954929301) (lf 88520954929301)) (node (lf 1107989974220161190) (lf 15301640282) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7181459523) (lf 104463000387596) (lf 7181459523) (lf 7181459523)) (lf 3342681)) (node (node (lf 106113677893785) (lf 105565330604086) (lf 106113677893785) (lf 106113677893785)) (node (lf 55530505150531) (lf 1130496974353940492) (lf 55530505150531) (lf 55530505150531)) (node (lf 61030076833839) (lf 104464342564896) (lf 61030076833839) (lf 61030076833839)) (lf 702645109854011416)))) (node (node (node (node (lf 286739) (lf 819738701105381400) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 12214550582) (lf 11476967587) (lf 11476967587)) (node (lf 118210990497987) (lf 137998642053140) (lf 118210990497987) (lf 118210990497987)) (node (lf 140753663541484) (lf 1071944679627227168) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 81000833945388945089052676) (lf 810733699934355484) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95669055742114) (lf 8855401031261475225664) (lf 95669055742114) (lf 95669055742114)) (node (lf 7449747535) (lf 137999850209318) (lf 7449747535) (lf 7449747535)) (node (lf 3260675) (lf 111063828348996) (lf 3260675) (lf 3260675))) (node (node (lf 10182728842672787832836) (lf 1116978477548650524) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16174686381) (lf 1080989262411497548) (lf 16174686381) (lf 16174686381)) (node (lf 12691900407449987498056) (lf 91268592222216) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3244337)) (node (node (lf 1278107) (lf 7896071253637961613364) (lf 1278107) (lf 1278107)) (node (lf 96111964126363120197550110) (lf 131956428636256) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 129757741613220) (lf 5903651740395191353366) (lf 129757741613220) (lf 129757741613220)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 9150485864056349065240) (lf 1409359877) (lf 1409359877)) (node (lf 12148056227) (lf 136351656640566) (lf 12148056227) (lf 12148056227)) (node (lf 40136939708425) (lf 1130525562327777302) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056403) (lf 104464745218086) (lf 2056403) (lf 2056403))) (node (node (lf 647199) (lf 8855256896282189807644) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 136352327729216) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 138000521101360) (lf 62128917192781) (lf 62128917192781)) (node (lf 3195149) (lf 14898937944) (lf 3195149) (lf 3195149))) (node (node (lf 1237015) (lf 131951865233436) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 117654858448982) (lf 12148170899) (lf 12148170899)) (node (lf 1826911) (lf 74772696924168) (lf 1826911) (lf 1826911)) (lf 3440961)) (node (node (lf 103914654638229) (lf 1116991671688069172) (lf 103914654638229) (lf 103914654638229)) (node (lf 141300197744817) (lf 136354877866086) (lf 141300197744817) (lf 141300197744817)) (node (lf 1071983720075411622) (lf 130851950936086) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 864774695634010119))) (node (node (node (lf 11074183301) (lf 9150548914451132366872) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 14362001466) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 137999044902938) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781975) (lf 91266445082662) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957257) (lf 8412580074508629049372) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 13422510152) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 138001460625470) (lf 14430134419) (lf 14430134419)) (node (lf 3227927) (lf 999903577189843006) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768341) (lf 9150485875051465343020) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 9150666042126304673878) (lf 1499191) (lf 1499191)) (node (lf 53332690018337) (lf 720652911562194956) (lf 53332690018337) (lf 53332690018337)) (lf 3195211)) (node (node (lf 6375858207) (lf 12080463924) (lf 6375858207) (lf 6375858207)) (node (lf 6644359235) (lf 1130514566271811592) (lf 6644359235) (lf 6644359235)) (node (lf 58830516477995) (lf 91269800181786) (lf 58830516477995) (lf 58830516477995)) (lf 126450683035659))) (node (node (node (lf 9731907717) (lf 125354526933016) (lf 9731907717) (lf 9731907717)) (node (lf 11879620745) (lf 868410) (lf 11879620745) (lf 11879620745)) (node (lf 13826089154) (lf 16845668388) (lf 13826089154) (lf 13826089154)) (node (lf 2105581) (lf 104465416306736) (lf 2105581) (lf 2105581))) (node (node (lf 5570224147) (lf 1035913683047907356) (lf 5570224147) (lf 5570224147)) (node (lf 35737416622125) (lf 1026938369496236108) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568553951430) (lf 1130525565817438282) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227941) (lf 8781650087062056714310) (lf 3227941) (lf 3227941))) (node (node (lf 720660063086346376) (lf 8855464070661142249516) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9076653868811560468630) (lf 15435874394) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007363) (lf 9395961868) (lf 15504007363) (lf 15504007363)) (lf 3318163)) (node (node (lf 123708011454621) (lf 100061598548022) (lf 123708011454621) (lf 123708011454621)) (node (lf 97926681079912863791333380) (lf 1130512367516958732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13503516619794991923246) (lf 10738139168) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 8412417942723020161048)))) (node (node (node (node (lf 1204357) (lf 83568923983896) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 123157516910646) (lf 12013854883) (lf 12013854883)) (node (lf 127008023060679) (lf 1130491477466808342) (lf 127008023060679) (lf 127008023060679)) (node (lf 140753663541424) (lf 765702103586127908) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 95118293049477) (lf 8486313007608072929308) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 1080969471202115648) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1130507971483648042) (lf 6375989319) (lf 6375989319)) (node (lf 3350935) (lf 13154189380) (lf 3350935) (lf 3350935))) (node (node (lf 12147925139) (lf 1008892085552283676) (lf 12147925139) (lf 12147925139)) (node (lf 12953460881) (lf 1080990361923141708) (lf 12953460881) (lf 12953460881)) (node (lf 12691900407449987383320) (lf 111059801817096) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3424565)) (node (node (lf 18143888236565) (lf 8265042163909842763828) (lf 18143888236565) (lf 18143888236565)) (node (lf 12886466742) (lf 9150621013826612281444) (lf 12886466742) (lf 12886466742)) (node (lf 57731273252903) (lf 7010483406417541988374) (lf 57731273252903) (lf 57731273252903)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 1008889885857775640) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436579) (lf 12885426234) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745223) (lf 1130493676758532122) (lf 57730333745223) (lf 57730333745223)) (node (lf 1728691) (lf 11140726822) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 963856087936090140) (lf 1695889) (lf 1695889)) (node (lf 6936768500368374268044) (lf 1026930672914759752) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901350691461298487312) (lf 1130534360165761072) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3162383) (lf 130856782774366) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546404981246148614) (lf 7896026213243641315372) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 8412724221582542372950) (lf 1482805) (lf 1482805)) (node (lf 12913153249393756454942) (lf 5903633720499123699724) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3227973)) (node (node (lf 846764701413228684) (lf 8412679166894570913844) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 869299194305052832) (lf 1130480481410842632) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 62129454243941) (lf 855766398478565398) (lf 62129454243941) (lf 62129454243941)) (lf 900825483422728199))) (node (node (node (lf 188423) (lf 83569997987864) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 131948912263226) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490503816) (lf 1130500274231050272) (lf 13490503816) (lf 13490503816)) (node (lf 1693419988264484952) (lf 96768432144426) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 9731940489) (lf 900805692481929244) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 8855464086054305038408) (lf 7449600047) (lf 7449600047)) (node (lf 14094467220) (lf 1130534361105285182) (lf 14094467220) (lf 14094467220)) (node (lf 3490073) (lf 891820485338775620) (lf 3490073) (lf 3490073))) (node (node (lf 48930482233367) (lf 1116987273641558060) (lf 48930482233367) (lf 48930482233367)) (node (lf 11437512780695877238806) (lf 1035951066443415642) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101313184) (lf 738667310608580620) (lf 15101313184) (lf 15101313184)) (lf 3244369)) (node (node (lf 53330676293661) (lf 100060658876470) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 137997836943368) (lf 15235326147) (lf 15235326147)) (node (lf 16175177901) (lf 10335617050) (lf 16175177901) (lf 16175177901)) (lf 737291))) (node (node (node (lf 110511187435657) (lf 9150666008041444212760) (lf 110511187435657) (lf 110511187435657)) (node (lf 11141415048) (lf 7896107289032050409536) (lf 11141415048) (lf 11141415048)) (node (lf 44535388921925) (lf 137999715794980) (lf 44535388921925) (lf 44535388921925)) (node (lf 17249018097) (lf 11812012080) (lf 17249018097) (lf 17249018097))) (node (node (lf 14161191059) (lf 10469605404) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 14362001484) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108007568553853078) (lf 138003608223824) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3227943) (lf 122052099637328) (lf 3227943) (lf 3227943))) (node (node (lf 87971199107208) (lf 9150666019036560490540) (lf 87971199107208) (lf 87971199107208)) (node (lf 1414162721943142426) (lf 16107044954) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731139264549) (lf 891789697939456012) (lf 57731139264549) (lf 57731139264549)) (lf 3457381)) (node (node (lf 123708011454609) (lf 100062672289846) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369543875) (lf 137998105378828) (lf 15369543875) (lf 15369543875)) (node (lf 131957436235950) (lf 7305766425083811184672) (lf 131957436235950) (lf 131957436235950)) (lf 6641602569237720039448))))) (node (node (node (node (node (lf 286725) (lf 7084360455804573614104) (lf 286725) (lf 286725)) (node (lf 1008911880453030032) (lf 8412679167994082541622) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1026930679425286276) (lf 1130494775867523092) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856913489) (lf 855771897110446112) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 221195) (lf 8412490002516081475612) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 1008911876090331200) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 16845684774) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248821441) (lf 111063425695806) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161240211) (lf 8855401011470265925660) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 737356) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882121) (lf 138003608305758) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195179) (lf 130849266532440) (lf 3195179) (lf 3195179))) (node (node (lf 50031738740763) (lf 9150404814656219037748) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 125359358771296) (lf 12685058205) (lf 12685058205)) (node (lf 1603338648727093284) (lf 87970862596116) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3441003))) (node (node (node (lf 1597575) (lf 7896071238244798824472) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 1035927976967716918) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 16845553686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 679987) (lf 11006509092) (lf 679987) (lf 679987))) (node (node (lf 94568470126724) (lf 7379517370382741323804) (lf 94568470126724) (lf 94568470126724)) (node (lf 1351106279510458380) (lf 123158187999296) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714443) (lf 1130525563669954602) (lf 16040714443) (lf 16040714443)) (node (lf 3178761) (lf 13556645962) (lf 3178761) (lf 3178761))) (node (node (lf 10268876933) (lf 125354795368476) (lf 10268876933) (lf 10268876933)) (node (lf 1466419) (lf 868428) (lf 1466419) (lf 1466419)) (node (lf 794715) (lf 130851011411976) (lf 794715) (lf 794715)) (lf 3359035)) (node (node (lf 18143888187405) (lf 963869282075770932) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 131956697071716) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526567) (lf 7305658333195195957270) (lf 131407143526567) (lf 131407143526567)) (lf 3473785))) (node (node (node (lf 9463472261) (lf 1116976278525280280) (lf 9463472261) (lf 9463472261)) (node (lf 15369412773) (lf 125351037075514) (lf 15369412773) (lf 15369412773)) (node (lf 44535120437257) (lf 1130507970409906202) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147447) (lf 7305766428382346068006) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 1080949679992553500) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488437388) (lf 13422395464) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839151171) (lf 2056280) (lf 5839151171) (lf 5839151171)) (node (lf 3326223) (lf 891817185730150462) (lf 3326223) (lf 3326223))) (node (node (lf 118209782145171) (lf 94565114003500) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517816152213) (lf 8855464093750886432854) (lf 99517816152213) (lf 99517816152213)) (node (lf 15034212566) (lf 8781325796003048243212) (lf 15034212566) (lf 15034212566)) (lf 3227975)) (node (node (lf 4228128799) (lf 12080332852) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620096835744) (lf 1130493675550572552) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 66527500755017) (lf 8781541974282720559126) (lf 66527500755017) (lf 66527500755017)) (lf 1008916274136809479))) (node (node (node (lf 1368199) (lf 8486511163792654336024) (lf 1368199) (lf 1368199)) (node (lf 15503646887) (lf 125351439925306) (lf 15503646887) (lf 15503646887)) (node (lf 58829979623499) (lf 137999447359520) (lf 58829979623499) (lf 58829979623499)) (node (lf 17181909238) (lf 11409227818) (lf 17181909238) (lf 17181909238))) (node (node (lf 11879587985) (lf 8486403079600620503068) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 126457259802696) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 138001997496390) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178785) (lf 1071964470836527172) (lf 3178785) (lf 3178785))) (node (node (lf 48930482233353) (lf 1116987273641672748) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802505322663) (lf 1035953265466703962) (lf 135802505322663) (lf 135802505322663)) (node (lf 7181475939) (lf 765688909446594572) (lf 7181475939) (lf 7181475939)) (lf 3178841)) (node (node (lf 87046201075363972919820304) (lf 1080963973643714614) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235375299) (lf 1130491476795719692) (lf 15235375299) (lf 15235375299)) (node (lf 62129856929871) (lf 747685506053357600) (lf 62129856929871) (lf 62129856929871)) (lf 6641530511643681980440)))) (node (node (node (node (lf 155659) (lf 8855247886883911794712) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 1026920777310224438) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 1130507970007253012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1657386792662138960) (lf 1071944679627030560) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 24740152582149) (lf 94568469331996) (lf 24740152582149) (lf 24740152582149)) (node (lf 90068884532267570048622602) (lf 12885524544) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 137999850012710) (lf 5436465227) (lf 5436465227)) (node (lf 3219847) (lf 12751536190) (lf 3219847) (lf 3219847))) (node (node (lf 29139004465171) (lf 1035913683048022044) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607919) (lf 1117015860944044108) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287234073) (lf 82472499068936) (lf 53332287234073) (lf 53332287234073)) (lf 3391789)) (node (node (lf 85232590957989897477251082) (lf 98962086772788) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 1080987063388291168) (lf 35738356244535) (lf 35738356244535)) (node (lf 129757741858980) (lf 9932832788) (lf 129757741858980) (lf 129757741858980)) (lf 3309935))) (node (node (node (lf 873787397950718084) (lf 7896107267041817853976) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773132750418740527108) (lf 12214681654) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453701) (lf 1130514567211335702) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023635) (lf 130852890460196) (lf 2023635) (lf 2023635))) (node (node (lf 385035) (lf 8264961085922410414108) (lf 385035) (lf 385035)) (node (lf 95119232770189) (lf 125357211287616) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978770998051014) (lf 1130507971886301232) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3293449) (lf 14898937936) (lf 3293449) (lf 3293449))) (node (node (lf 12147990677) (lf 1080949679992946716) (lf 12147990677) (lf 12147990677)) (node (lf 3959873587) (lf 1008923970718351446) (lf 3959873587) (lf 3959873587)) (node (lf 794653) (lf 891787498379329544) (lf 794653) (lf 794653)) (lf 3350935)) (node (node (lf 88521223397517) (lf 1035926877187440692) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421873) (lf 15435907174) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143297191) (lf 10066984982) (lf 131407143297191) (lf 131407143297191)) (lf 3219847))) (node (node (node (lf 10000375941) (lf 8412679151501408124952) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 117653784674362) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852041) (lf 137999044706330) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712130791) (lf 891803991590617126) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957261) (lf 7896071240443822080028) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 117661166649416) (lf 4228259887) (lf 4228259887)) (node (lf 1728707) (lf 1130511271360757822) (lf 1728707) (lf 1728707)) (node (lf 3277077) (lf 909831585313407038) (lf 3277077) (lf 3277077))) (node (node (lf 963870386017198214) (lf 864785693569187884) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 99517749035156) (lf 1080981565830152278) (lf 99517749035156) (lf 99517749035156)) (node (lf 1843297) (lf 7010483400919983849484) (lf 1843297) (lf 1843297)) (lf 3457353)) (node (node (lf 6375596059) (lf 125356405981236) (lf 6375596059) (lf 6375596059)) (node (lf 5570601027) (lf 16845438984) (lf 5570601027) (lf 5570601027)) (node (lf 66528037642313) (lf 1071939182068957206) (lf 66528037642313) (lf 66528037642313)) (lf 622603))) (node (node (node (lf 79791760533807327459983364) (lf 8486529178191163850776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879637157) (lf 1080990361923141690) (lf 11879637157) (lf 11879637157)) (node (lf 99740291179273090748661770) (lf 1130494776941264932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105595) (lf 855777394668585002) (lf 2105595) (lf 2105595))) (node (node (lf 1812111379) (lf 963856087936237596) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 136352864600136) (lf 16040452263) (lf 16040452263)) (node (lf 135804653068487) (lf 1130534361642156102) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326241) (lf 108858631192646) (lf 3326241) (lf 3326241))) (node (node (lf 84122774184073) (lf 123156845821996) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107989974220161174) (lf 126450951569498) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15504023779) (lf 107761535320076) (lf 15504023779) (lf 15504023779)) (lf 3178845)) (node (node (lf 123705863938201) (lf 900819986133090358) (lf 123705863938201) (lf 123705863938201)) (node (lf 55530505183301) (lf 1130500272888872972) (lf 55530505183301) (lf 55530505183301)) (node (lf 110620845065368920025317422) (lf 108862389141536) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 7895909108658213191704)))) (node (node (node (node (lf 548883) (lf 8855256894083166552088) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 8412724203990356328502) (lf 12013838499) (lf 12013838499)) (node (lf 127007083520195) (lf 1130525562193559572) (lf 127007083520195) (lf 127007083520195)) (node (lf 1153054011731837104) (lf 91270471270436) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 81000834017446539126980612) (lf 7896017197248293535772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11678351531) (lf 117660629778496) (lf 11678351531) (lf 11678351531)) (node (lf 5302214727) (lf 1130534359494672422) (lf 5302214727) (lf 5302214727)) (node (lf 3293443) (lf 13153992772) (lf 3293443) (lf 3293443))) (node (node (lf 10268876947) (lf 10469720092) (lf 10268876947) (lf 10268876947)) (node (lf 106114751766673) (lf 1117018059967332428) (lf 106114751766673) (lf 106114751766673)) (node (lf 12691792317210438467608) (lf 104462731952136) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3309873)) (node (node (lf 10470252690) (lf 864790090541957172) (lf 10470252690) (lf 10470252690)) (node (lf 11732417495893667069982) (lf 136354475212896) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1892455) (lf 84672461881366) (lf 1892455) (lf 1892455)) (lf 3359091))) (node (node (node (lf 2483101701) (lf 109961363914776) (lf 2483101701) (lf 2483101701)) (node (lf 15369281699) (lf 900825483422728250) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852103) (lf 137998776467478) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056371) (lf 107763280150566) (lf 2056371) (lf 2056371))) (node (node (lf 647215) (lf 9150404801462079504412) (lf 647215) (lf 647215)) (node (lf 130304007577741) (lf 963880277192048712) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192777) (lf 138000521166896) (lf 62128917192777) (lf 62128917192777)) (node (lf 3244301) (lf 852056) (lf 3244301) (lf 3244301))) (node (node (lf 47832447000599) (lf 136349911810076) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388643) (lf 1080981565830021206) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034775) (lf 74773770665992) (lf 53332690034775) (lf 53332690034775)) (lf 3522881)) (node (node (lf 103914654638221) (lf 12080218164) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197744801) (lf 16107044970) (lf 141300197744801) (lf 141300197744801)) (node (lf 1108012517094375590) (lf 7305766419586253045782) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 83568923705351))) (node (node (node (lf 13221666949) (lf 117657945423896) (lf 13221666949) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 123151745499194) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 110514274869385) (lf 1130534358689366042) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781943) (lf 999890383721447462) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288604689) (lf 8486367050803601473564) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 9150593976835685220424) (lf 7449468971) (lf 7449468971)) (node (lf 14161584277) (lf 138001460691006) (lf 14161584277) (lf 14161584277)) (node (lf 3277079) (lf 1071961172301643838) (lf 3277079) (lf 3277079))) (node (node (lf 13745439023113) (lf 1008900880974053420) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 131955757547606) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332689952801) (lf 720652913172807692) (lf 53332689952801) (lf 53332689952801)) (lf 3342667)) (node (node (lf 1318945) (lf 9150666023434607001652) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 137997836746760) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098570) (lf 10335420442) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 7114276871))) (node (node (node (lf 10268778629) (lf 8855473066865280729112) (lf 10268778629) (lf 10268778629)) (node (lf 96768164659336) (lf 16107044922) (lf 96768164659336) (lf 96768164659336)) (node (lf 1687755) (lf 1130507971080994852) (lf 1687755) (lf 1687755)) (node (lf 2105533) (lf 11811815472) (lf 2105533) (lf 2105533))) (node (node (lf 10134659219) (lf 85769021128732) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 1035945568885194828) (lf 62126769446959) (lf 62126769446959)) (node (lf 999917328870719638) (lf 138002266128458) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260709) (lf 1071965570348154950) (lf 3260709) (lf 3260709))) (node (node (lf 720660063086346376) (lf 125355869110316) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638576050203) (lf 131948912394330) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007331) (lf 122055186694156) (lf 15504007331) (lf 15504007331)) (lf 3514795)) (node (node (lf 106113677861009) (lf 1008906378532192310) (lf 106113677861009) (lf 106113677861009)) (node (lf 11953940561512800755716) (lf 1130514566540247052) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 132507192058063) (lf 122056528871456) (lf 132507192058063) (lf 132507192058063)) (lf 8486204919017992585240)))) (node (node (node (node (lf 1335429) (lf 1008889885857628184) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 8486529194683838267446) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044291) (lf 1130493676490096662) (lf 127008023044291) (lf 127008023044291)) (node (lf 140753663525040) (lf 792723700276658212) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 774704907479523460) (lf 8855247889082935050268) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055131685) (lf 12885639232) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1130512369530224682) (lf 7449731143) (lf 7449731143)) (node (lf 3449251) (lf 13288210502) (lf 3449251) (lf 3449251))) (node (node (lf 86321931657349) (lf 9150593952646429409308) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174817457) (lf 1117019159478976588) (lf 16174817457) (lf 16174817457)) (node (lf 6376087627) (lf 9127460872) (lf 6376087627) (lf 6376087627)) (lf 3473717)) (node (node (lf 18143888236557) (lf 8486403092794760036404) (lf 18143888236557) (lf 18143888236557)) (node (lf 12886466734) (lf 126459138850916) (lf 12886466734) (lf 12886466734)) (node (lf 61029808136231) (lf 7453205264187376533526) (lf 61029808136231) (lf 61029808136231)) (lf 3375481))) (node (node (node (lf 4630618117) (lf 1026904284635693080) (lf 4630618117) (lf 4630618117)) (node (lf 12148121765) (lf 1080973869248479290) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964745) (lf 1130494776270176282) (lf 48933166964745) (lf 48933166964745)) (node (lf 1126035161941164210) (lf 11140792358) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1433735) (lf 85767947239452) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 1035937872303718472) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553901350691461298454544) (lf 16845881406) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3211535) (lf 15972810856) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279848181766) (lf 8855256905078282829868) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 169328347856932) (lf 8486511197877514797142) (lf 169328347856932) (lf 169328347856932)) (node (lf 12913153249393488019486) (lf 82472767504396) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3260741)) (node (node (lf 846763051944411276) (lf 117659824472116) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620231151792) (lf 1130484879457419272) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 66527500755045) (lf 8191210135125922136086) (lf 66527500755045) (lf 66527500755045)) (lf 1008911876090232839))) (node (node (node (lf 319495) (lf 1080947480969560088) (lf 319495) (lf 319495)) (node (lf 12282290339) (lf 737338) (lf 12282290339) (lf 12282290339)) (node (lf 13490487432) (lf 16845635616) (lf 13490487432) (lf 13490487432)) (node (lf 206716307161192) (lf 792726998811541546) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10805715085) (lf 7896107269240841109532) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 9150611991234194735176) (lf 11879702699) (lf 11879702699)) (node (lf 1605780) (lf 1130512371275055172) (lf 1605780) (lf 1605780)) (node (lf 3162395) (lf 909834883848290372) (lf 3162395) (lf 3162395))) (node (node (lf 48929945346057) (lf 11543347244) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841255) (lf 123152416637018) (lf 105015642841255) (lf 105015642841255)) (node (lf 140752589668512) (lf 738667311682322444) (lf 140752589668512) (lf 140752589668512)) (lf 3260753)) (node (node (lf 53330676293657) (lf 963870381587251254) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624729795) (lf 1130534357481406472) (lf 13624729795) (lf 13624729795)) (node (lf 15906676909) (lf 855768597501820954) (lf 15906676909) (lf 15906676909)) (lf 15033491552))) (node (node (node (lf 13490069641) (lf 131951596797976) (lf 13490069641) (lf 13490069641)) (node (lf 11812520072) (lf 8412616123096857378880) (lf 11812520072) (lf 11812520072)) (node (lf 5436448843) (lf 1130525563267301412) (lf 5436448843) (lf 5436448843)) (node (lf 17249018081) (lf 130853695766576) (lf 17249018081) (lf 17249018081))) (node (node (lf 10403111059) (lf 963856088204754972) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 126450683035724) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798001593970114710) (lf 16845176912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260711) (lf 6980042832) (lf 3260711) (lf 3260711))) (node (node (lf 87971199090824) (lf 131952938975276) (lf 87971199090824) (lf 87971199090824)) (node (lf 12953559221) (lf 16643981402) (lf 12953559221) (lf 12953559221)) (node (lf 57731139018789) (lf 891789699013197836) (lf 57731139018789) (lf 57731139018789)) (lf 3539301)) (node (node (lf 864779649611399312) (lf 1080963973643862070) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 15369576645) (lf 1130534357749841932) (lf 15369576645) (lf 15369576645)) (node (lf 131957436039342) (lf 7453340377673756033056) (lf 131957436039342) (lf 131957436039342)) (lf 774702702684110872))))))
set_option maxRecDepth 524288 in
private def p33095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb443f1860b0c120bec3eb8c4d191a33d40e7805f206612847d74ff99ff21bf23ebc5d319fa417c02f90610fad417e24d8cfd0112417c34986fd20663252832c1f5078d417e36080b9039e313a3f1d05b1f520b4482f849b0ba617bc3c586930dfa1f8c649906380be40ca3f1c6710cde185c3f18b77206641862928c3ea0bf022482d8f5f1f520b446268c8d19ea017c81984a1039e1bf434986c10172417606d8cf0a0b712a481150218ce21e2431586330b763334656866f0c3640845d950598d7a1eb4359505780a6028a82ac047013d414e032867320a2020c0b8816f03754146339904f808e01240df504d8066402403882590d4e00643458743081d412e24d849f19c91a763a680b90d3a1b1a804c6f90e021a2c34c86a70e964022824c6c10171411e80082d12006310464f8ca31796127c3058b7114de061c822c0b90d7a1b0434586930d4e1d1c804d00900e1410e3ce8746a0830ba481fc2af052d40f638087750e9540ee38b82fea073017c0308c8aa06f096481ac209053540ce1078258a063138c65b502f8ce619bc31b862b06e20f1c1ce502d87a213a4209502b80520a6a814c05f04ae3eac1048c99204f0ba414d4c5d9fb23172812c1f50a91408e278854ca03b32cc7af8cb08f1333343c48fd1203a32b45f882a10ce219bc30d897f2043182c3048cfe801b022415080cd0019407e7af8ceaa03b1e247e88fad1935406e07580f30332310280ccc4b1ebe313280bc0f31fd54056036800502710c0618080b8a027174c661501181260bf435a900f8f5e1c4a7f5cfeb0171401e3ce86d49ffb13a46134ffb8daa3fe63ce86c09fd71b0c7a481388f130bb47c98ff91fd6019c66686730cde0e7c1d180c5074a0f1c1b28fd91ffe0a743c443018d8a0c0438bc6990e2d1e2624686710cde401c05480b31ff63ff417e87110d161e2480684a9094a186c80781cb186230bc30585d314e6061c5bb500f989e3134625860b0ba617bc2cc8c54a01b402c62981d31835402e0e581cf1869401e8038caca01300242075007a006123400682712001003616882fd1f4e1c44006805d00c21a2c6118c2d0e0a3d7c14690058ba630ba801c08701123102800c0db01a62f5a7ffc05101453fe61768feb00ce333433986710cde0afc1cf83a3074a0d947c983c7018a3f647fc8c9b184e32b462282d70396021c246805d1f4e034c7db8bce9ffb310c0e58c249ff731040e58c229ff332b47facff518e93fde0d98f9c9feb0a7c64d4ff38f5a1b427f8c06d1fdf02e47d1cfa30d4d3fb627481409f2719cc33780df1f253fae10d829a9fd30d541d28fd69fcf3d5c17e4fe585c63f8e188839e9fc30b3402f80b91f4e1b041d28693073a1bf41aa82569fbf3eac1d2835507393f760e581389fb70bb41b84fd9835e06527ebc2fd1eae095a7eac7ad0df13f4e3d786e09fa319cc33882c3058e0ba47e7c21505353f363d687429f971b843d786be9f930b8c1d9839e9f8f1b9c0f14f958ce619bc7ca4fc5873e03141d2848d03c202e47e1cfa30dcd3e5e31b862b00ca019c1b88f969f831a2c353806c9f7f03dc0a44fbd8dae1e3437f4fbb827201b47dcc6d10f5a1a9a365c7af0d953ede02380a29f6b1b6410782571f671a643804fb183ea15823c2c7b10f093ebe38080b90d321b127d6c2e9052d02c605980b11f57083c12b4fa981fe06627d3c2fd1f4b02e43888fa38f5a1af27d0c3d90b193e7e0cd819d033e30645ff8f9d809e027a7cdc49d09323e666778f5f19f13e5e05f83a28f2702ec1d146a18d421e4a7cac0bb01ca3e4e1e3839e9f230ffc26c4f8f848e3d727c6c4a90a993e2e178839e8e4b19c4337831f0c3d1a963528724843b087410f863e9f1305141b84f679ece1c9a7c3c32b1f0b19847c1c3411f031e8438dc7b10e351a7e3d1869f0e6a0ea27bfc33106993df6061854a9ef7042c1a04f798ca61e6a7bbcf45005d3dd609784da9ee70eac1ad87318e621c8e3d987229ee313347b7c12309b51c7638e83ab0d3e1cd27b6c32906813dae040845c9ed304dc1ad495992d614b44ac48878a5e221a3cdc6810cd11b763cd86288d471a8c36e4f678f661e7a7b2cf630c7d0c8e3d2871c861f0c8c18780c49ec700a4015857885270ba41494f6185ce0a527afc4a307be11ea7aec37f06953d6e0b68d3581ee04ca58acb151a6334c42de85c9163d34c659485bf16392c5658b8b150b862c4a697cd2f1a6a10e46984f598cfe19b2697cd331a6e10f46974f578df21eb4388472b8f5a1caa7aac3810cf53d4e05e82009a67113421b8d329ea301a4212865508453d3e03180e302e6020a7a6c009000a0004248843709ce103409d8f4b8e923d263c686d69e8f03040174f45842e086431f4f4380d2128c2114f41894a11ea79fc4ad01893cf6340866c9e77193c33544bd891e12f279cc0e302e208023b8c7ad0ee13cde07383249e6b12e4799c7431e631eb43ac44fd85ca180227bc4fd0c5e13da797c66f0ac53cb65ea852517b53cae12385949e53094411e802e9e4f0e2433d4f25870619ea791c2eb052d3c8632f85831e3f1e843bdc7b10ef53c7631e862f04ce0dc278dc6450a16198278cc67f0cd1064e08381929e2f191c3304f15899e13440174f1385f2184a788c32f071e0de2787c21b05ce09b2786c4b3096e2c3a785c40b08a9) (ReplayFast.packedGroup 6 0x2347d48be11802058460e50c18ec61cbc35d42fb81c20ad417d50b99f92310a85ac1fb0ac51e8e3d1873485cf086c173829a8d2f1dd434b4fa381723e8c03747a38f4a1e8a859c6c50171426e6238fa9185140d6613897b9f523112386c32b06810aa64bd82a9188a32fc7d486730cde40d438686370c560dba81ac6370c560dbc1d290b514e91c361df870c9f27052407b84da94770d0408584da8e1b42d451d468f80be3eac12b903518810aa6855839f12f60aa43868c43213630fc166805f20023f4400690ab074a3e5c7c983a3018a0d542538c4d189e022c06d868f05fa310438a829b0f3a082437e825692f70aa44bd4fe3a1560e7a4bdd0b321563f8c4bd50b394ea18dc319862b0ce242cc623897b062a0c4485a8bb706da09bc1338c550b1e2ebc2de8ba2a16b28bc1c78ab2a1673ea4859831112f542ce55986370c560dbc53a8cbf071e28ba4eac5b30b6e12ac2ff42a9855229d2393cf81067d1c9630285fc8e1b406c65642a98ce618dc31590b30e4e1ecc38690b5215631147d490b9212a0dc41a6839f04ce0aa4392800c8553065480d90950ce618cc3388fc904de07042c7808d13aa2e8c11582a8a16b42d465f50bf86560cfa85ec47719a542ee669849b19b942e685583a2a16f0a640148198a16742cc85acc45071a42d41c78ab316f619cc33783c1032a07d42938b90a16b3ea41c686370c560dbc51750b38ce618dc1bd832b13aa0d3484a8c44a1633fdc1e350af806600d45f98c0f215b03e40d88196a1570bc4171800ca0373ea431b862b05e6003417883a3073e406c1b84ff781be3fda5f0c15b02ae30147ec8be0a15331042e98c4c9f2b038c7ca4f2d9e5a2f0a853c4b508ce33c2852c66f0ce212b484e500185e6003417883a31f5a426c179800d05e219bc3388355073e0e9480084ab213b187c2ff5001a13e427406380cd01b640047db8bf8a14718cc31590a18b6e180a84fc2cb059a320a84ed03905fa1c543ce86fd213a3eac643509da072320c64f825b0b3a32a284dc2f3001a0bc47c583a32037099c392c7250bf93fb602e8ca7193e406c0e98feca13311dc6725097893a1264345505581ba415284ac0f90331424e849909517c206745f25095834e067c6015093980a30ec0d18be6860317f43018605091a0c02848cc65038a30ba812d0251836070c60e507f98b6070c0e28c411f52308a382c7ad0e0941ee83f907b17d9423e6508f5f193d3f86174829705360a741048fe0a11b02e4845cff91f5542263ce86fca10f308c6048bcb210b055c09c508381a603345de507f854a0a8463850758dd641c63ce86aaa0df017c83a502f8ba63232615c15b03c11a4e24d849f0d1732347af8c8a8123017405c8ffb028100363c48ccd195a024400686930d16323234cc4e109d21534649468b9ebe322c24f8c2100ba41c416886370c560dc4817839d0c120e9406182e920de320c04480b90d7a323c345860b0e220c0a349c091199a32b4168878900be182406182e920fe3d7c23d802b07920f640cc8693185a30ac611849f0b3e40cc38086990e96103c2188c328d27400c7af805f05a2326c6608c45041e127c2cf81cb04b21bf434986c1198a420606d80b8a0ff0034661507d8f661c9a83cc15f19e53f7e21f8cf28d1f083c02f828d0e0a1c1c345868f0e221bec7ef82fca0c33e0432f5025838a072c61d500f8e0e403c17f400d8122309c3c48091205e1824061862b0c6e0dc41ce800d0396074c6229025199100363c48091205e1824174862b0c6e0dc41ce83a5199a126c6568c9b001a2fc47ec8c45199a1e24048860905d2326c2e990790936022c65682d10ce219bc30d8cc501b6182c830507b853e2fa27a7c0491e9d41e63c48c86a0eb00d4036506f8396074c61f8c93204b40940ca4f839f06197a304c6370c560dc41d140918f12182404847d7991a167c672409181221e243eb906f20ea323283bc7af0d693e967d282fea0eb1e246668f5f20e7322c2cc8c94a0e3036c647506f999a02443eb859b20de3d7c67b506f999a41b62cf859b19d94186107805f16ee29cc83081870d1602e438886c106061a4c1d286fd073a41ae1aa8faaa0d330fc626859f1ebe312a3ebcfa901221e2466687d7187e166c62a5067a0a63ce23ebcccd0fae174c2918b7aa0c31af438280b9030e0a4282fcce720b633f2810c3e909b11f5e7d490030122333465682d10f12320c620805f0b3e327c7af905b0fae3284653849b039e149405c86bd0d7e1b04345868f0d261c443aa86fd2042095c1aa839d074a0c0c2f28b7aa043167c64f8f5f1942126c338866f003211cc2f2861b16f90bee028809e81233ea46668cad05a21e248108f5f20b60bec3048c83194e310465084a101161f5c02f905b194e073c04880b91f4e1b041d28693073a1bf41aa825a8123416c6538525039e022c02f809101721f5e06d8ca281230a74045805f0d7e1b0434786930dc21d5437e825b04b20d5400a80190f260634236819b012202945f6460985d20a5c14d823304f10bee810905b1f52333465682d10f120bec30485d320ba30fc3eb8c92a0bb022402f820f20660a3437d87e38f5e1c1a3ebcccd0f1232b481082fb0c12174c319862b0a4a16cc5b746098112416c7af8fa9189a323467a81cf041e128482e8fe085f7022482d8f5f1f52)) (q (ReplayFast.packedGroup 6 0xa6c14e80250412060c63c846519c931e633784a9236e15225f4c0e70ac5119635f87af0d1a1af43d686b3010e016c63c8bf5006e11920c1c08700b602e435f87af0d1a1af43d686b317d200dc63d8c8d17d60f440c14c7b80b646ba5f4c6bf0f5e1a3435e87ad0d66021c02d8c7b17d20f4401981838306024a8e8c2dd010e073402d80b90d821e743a38ca11906473c64f905b0952470461151cf8b3e462465151cd8a4246ec67c91cd091e34028e6ccab05ce325c1c69113039a021c02d80b90d7a1b043d6879d0d4e1d1c6408cef20b612a461c91c18a9a03cc1ab84e1012132061e88c81207f10fc6824c8180b6103403884e1006600dc2a68bff1902030c81f51bd8d821e7437e86bd0f5a1a9c65582e7192e0e34889805b21e60b7c10590f70536095c0a9802500520d541ab8149187146ee0e68087095a15242a791bb05ce0bbc87685ff193e471c30291bd19521d0c22087ad0eb212fc65151bb895a07348dd91c32382471c82d91bf1906329461191cb82be47261ab8fbaa38f4714672848f19cd471624b849119e1470e16782d9190947068dd84ad039a021c02d80b90d821e743a386fd237a470464f903705d643d28e0c4ad0a9a13840e6808720b646fc64191b3184546fe337867105d6427281bc05b1916327c1759036a37b12b42a684e100b6458c1e88413081a165c21f860305d632928ddc4ad23731524319862b0cde0b9430185b700d246de2b191b581ce03128d9c0f306ae0242290c521199146c610791af8b3e3eba8cdd1af010e07348cd51af81aa33f28d6c66f0ce2182c30d8a76a3373d7c6848ceb093e0b5c02d80b90d821e743a38cfd2336462c2cc8d06a357054c0a751a98b76469e2cf8a6c8dcb0b7c3724465a332024c23281838306006a2f8c60b0be2467602d843b234a179425f8537233946968cd918aa3473f2463351a186aa0e8a8cfc59d1a154676206919b879211e28ccc033012d41162cf9044a32f166467b519599e219bc2b08c650aae298a884c05b05ce0a6c6468025005a082410a82db18f602e401b86bd1f5e1eb42cb91090fad464e02d8faaa24f034c24b9126a32314842918cf4a31f0c0c7ab8faaa313123c02d83d1231146363018597091e0354043805b05aa02e435f86c10f5e1e7437087070e8e1bf4894918b19d643b48198c92a317016c8c4c43b081d461e7d586f9201246163d685970e2245cc2fe5183853a415a8c0c0d301922fba8bfc0d3093a1674893517d8eb212ea8bdcf97061d45e624980d500b610ec25f8537082145de206806f22eb13840a9814aa2e718141815171853e4002846ccfd010e123c8b88ca705a642328b8ccfd091e021c14b8fe1062232e28b7c3650b6d45b6175829b005a45ae253847aa2d3180c8b3c5971f5d458e02d8ca119e20b9c17580d522c545962538476a2c70a6c21d8c8d042a0b6463d9143817200dc8a15161a1da339a8afcd0909d230e28aec3770321456e23b904aa2b330a4617912922653e7e1738c9a99bb31b466e8f9f06ee0a740c880150515455e36380b8a2ab30d42928c2ea2a734242928f98a2a330e424d8c2ea29f453c16a82d719a243b466e514f85ce327464f90ed21d545363ce8690a28f43ac8a3514b99a233647af852519a545268478525194d451e64e82d719b944be23d912f07b2333a8a2c0b922871af43d686a700e1450621d815700dd44fe0ab813aa27b016c0ad813aa2771104665513980b600c4038513789d230ba89ac2a92152315a899c5d308e544c62928916a1d70b54875512f8d7a1eb4353805b007210d4038512d8eba1d8c3ce872f0e8e1b1c20780b907920f4416a847b19413cc62ab8f30a25741c43ae51238ba6448a894c2d506ee005c00c819108d60a42893c441208b016c82251259ebe33d2891c52314b544862748090a18b056c862504ba09633bc24b8cf8a23f1af405c511da1de0b3c64e511ba006310488cc20f1f5d406624c849d2031445e21d84bea22b0c5414b5113a2260b6c16e8c88a227325c16c8cdca03f407c67a51098d4e4422888c3770a42297a887c5d314b5443627c842a9f5f3ebc12c510b8bc60032884c425085a01c23ccc7b10f3218a2883c20f06ee0a741455105942a440e1c78a5ea1ef016c87b5101a0e21c5287fcfef00e543f606890fb80b601ca87cc4e10a9e151a87bc03700d943d62cb8602a1e732ac3a68c80a1e3016c7f850ef85aa0b2c6574a518aae13a45284fc180b63f02876c5af0c0542b6019803517d642b460350eb85ba32aa874c557097d3eee02d90150eea1c0412b8015000e3eea80ac05b0d5e1b6480a4f9b89423e6a7fccff904b53f0e05c8fc303d13f067e086bca1cf32bc1ab8c249f9f0b8c1d14c7398e63f3c64c50df85ca180a3a6c21521bd0e560e6808707291cf63ce873c8e5b1cbc3a646e5855a0a5a1cac39503161cb43ba86e4a1cb416405c4fcb86ee02e47e5818a9e6302e425f8f310d79438e64c8377195d43863d183aca1bf0aac14c50dda0ea07824eac6330c56275286cc05b0192436286dc15718194366049806f21af41c435b50d581e604e2869c2e3073d4346044828aa19f17dc33786710c2943360cc80f90381432e0b2815f1801432616f829aa18f3ea484a81748e531ec439450c580b603440e281e10272401c37550c38ce606540cc80f90382) (ReplayFast.packedGroup 6 0x60c2908549222e19bc5f491dc9e6712442ff86030c0a165c79951178812060c1478521010e016c8508ccd093e445c8f291a10e8e1e7436080b90386479c8d18c60a3cf3f2466a51a1893e10242a684e100b646841e483d108f61f5c7ef8410a3cb0b6c64751a1893e1534270805b081a104c21f859f1921445e147840903064284666849f0a421534270808700b610ec8d08475222e167c8f28c8905ae3f2405c81c318b1445e02d81830a42153427084092142333421d91a108ea127c31586330b76021c88b8a70a3cb10243eb859f08f6320c01690c89e67104479984be88eb127c20486c10f3a1d1c2068411079211d43eb51a1887610240c190a1199a127c29085490a9e1534270808700b60f4420687430e8e1eb43ce87590d8212e42338a75222f061c05c82db190d060e29084a9198233141478521095a12940c191a10f12148c66941898d821e743a386bd0f5a1d6421d805b07a24624206859f09c232142a3860b222d060e29084a51986062429084ad199a060c8f1c5d314e906268d08521094a030c14781850312148c66983a3073e3f241aa8365074a31948628c2ea34314840c184a52342330c29084ad0c5612a431985bb199a174c536859f190d46861478521095a33340c182d7094a1234061808700b6061c05c86c10f3a1d1c37e8c87041e167c8c4825d2342334a0c1c521095a0a3c0c191e305ce1e2464e51e38a4212b433786710306186c21d8ccd094a12a424680c3030218cc31585bb208e0a5c14e8465030e477e538859f235a3212232d1cf010e016c2328cb30c163e928e7c2d105b63212823c05b00d63264641859f208d060e7cf828f0a4212b466684a509521234043805b0c6618ac2dd91df23c647940c186e5193a320c7e482db239e41fc34e4183851e2fcc0c18fc903862f9a8f2c4811499478e3eb8a70a3bf14842468087030e06148ef8cf303061b9464d41838a4212b466684a5091a2fb40c18beaa3bf14842568ccd094a12346508c8d03070b6c0c14cf380660f4424080950d6e1ad43ce87af0e8e1d6c87c428f8a420a3c06380d30192035465a91c906ee33cc8ed91dd08ee477a8f0c3570ba627928efd1db071a14d431b862b19ce33c482f91d5191e01a41ba835723b227942e98d00a3b712a46734cf3851e032406a80d3196a47241bb80c719e6477423b91daa3bb019c17080c499e714842528cf2a3b710248508ce199e234042e98ce0a3932fe43728ca2a35332ac3728bfea14318cc31590a099e70a3c06a852319e1338620486330c5646a4647428f8a4246dc1474c7b8cde19c424a913b1f31292e21f843519c1118e22384b8851f31ec0e68521051e12348e2846319ca416c6178cf302be292c8768cf9092a33c2876c2ef21d9292e61782d523923232231cc7b051e0ddc231846914954766319862b05ca180c63c85b6a3af01cc83cd07503d10a3e63d82d5039a1484043805b01721b043ce86d5051e148c672905b095230bc2a680f309c241e409d51cd8a92153c1778ced214934168cb854d09c2016c8e680f30276057c6824ced85c2458487685ff0c0a12fc2288ceca3ab417c61851d380b6459a8e6ccef20b630e28d9c1cd010e46ca8b4c05b22d1465e25484ad19dd0a3e63d82d5051e148c678843b010e073402d80b90d821e743a386bd0f5a1a9c88c91972315446602d800900e1445e2a784be85231f5c88c428f8a4219bc338911705220a3c67c84ad22770bbc84e428f98f60b5404381cd00b602e4360879d0e8e1afc3d787070dc21484894828f01860bbc8e9854c852331ec16a8087039a016c05c86c10f3a1bf41488c8d2066167467b429198f60b5404381cd00b602e4360879d0e8e1afc3d787070dc21af43d6875906ee1484894829123821534270913b0819445e63d82d5010e073402d80b90d7a1eb43ac852123aa0b841478cf9095a17fc2a4860519e2153c88b428f98f60b5404381cd00b602e4360879d0e8e1afc3d787070dc21af43d687590d4e0ddc2909129239a10ec87c840d08ce12042709139051e153414e80bd095a028c5ff51d588121484319862b23aa33e425690a185ca42828eacc7b05aa021c0e6805b01721b043ce87470d7e1ebc38386e10d7a1eb43ac83770a4244a414891c1239a153417291d389c240fc206429180b610ec87c840d08ce1384148854d041e12b464b51cd80b647042a684e1081a104c21f85970c0634128e0c4ad1a0143e602d843b081a43e425c4c7b8a4231ec8dbc4a508ed31ee8e68c7b092a126c6784c7ba39a0b740e68521010e016c05c86c10f3a1d1c36a8c7b05ce32848d78c9f20b612a4611854d01e6138409d815f194946be1738ca3231216646544c7ba39a0b7404381cd00b602e4360879d0daa14848e88c7b2356148c672905b0952470461751ab80b6322c82d84a91842153407984e10276057c6484cb780b6439c65b8c2502be04fa63dc2dd010e073402d80b90d821e7437e87470d7a1eb4353840908ca32343eb825904b6082400c800706aa0d5c14d841300da30bc05f84e123551196043805b01721b043ce874707a211948d780c30a9a138463d840ca35f1af43d686a700b60a6c10a8c6f006e01c463dc43f192111961e8805b01721b043ce87470b3e104c270854d01860a6c1048fae8307021c02d80b90a420b7c3a686e5052e))) (q (q (ReplayFast.packedGroup 6 0x2ff42388ce3891a124424a848f23723e62238c1cd17fa060c043805b0cde11c42a6854909c246e488980b90d7e1b043d7879d0dc21c1c3aa87470daa337c6718d05235601a47af905b236645642b191ff23a133a616f80c499c7153427091b9010e073402d80b90d821e743a38cdf0d7e1ebc3aa86bd0f5a1d6435385490a9e33bc674844f097242640c18087223212048998bf50dca327a66fc05b087647c2238c1cd17fa060c043805b095212b4252911301721af435f86c10f5a1ebc3ce87590eaa1d1c2388c8b191a325c1e891f321f111c604381cd00b602e435f87af0eaa1c1c35e87ad0d66129425480c30306338c21d919719ca337c238846d0ba600248834ce3810e073402d80b90d7e1ebc3aa87070d7a1eb4353862b095a18cc25485bb094a03040c18ce319ca337c799d11908d9338e04381cd00b602e4360879d0e8e1afc3d786e10d7a1eb4353818319c60ddc0c88a5901d6005c00280f30b3e103403791751871338e04381cd00b602e482291bc97fb060c043805b1e66338c8fc8bfd19b2322466881cf00d23d7c66992012226333405c86bd0d7e1eb43d786a70eaa340c1e48019223210b48b3520185ca17fc301831b0b2e336c64e845105a6481a8fcc493091e407a5fec1cd19c63ccc0c1808700b62ff488980b90d861e343b9911500d247e46498a5f0a7a0ddc2ab8c8318b247fe16f91b4a3f33d7c04381cd00b602e40c191f923fe480c361878d0ee61afc3d78755039a060c0439200a3ff10b40348087039a016c1e4801922cf459c21251f9830647e49018f5f00d21b0c3c687730d7e1ebc3aa81cd0306021c8de91ff0a7a154c65282df22120c6c23684b516f94456319862b19de16ec5ba8a5f16f61f6c2f2837716fa327c16f831a97fb060c85082e50bfe180c0348f5f0c0a165c18d911517fa480c6414bfd839a060c043805b05b202e435f87af0eaa481c2288cf708da12045fe80e10189481e02d80b90d7a1eb43538071000e3eba88ac1cd010e016c0048017222a324c64a84511906481c16a80b886370a5c18d80c4a40f060c043805b0d7a1afc3d687af0d4e1d64370806f097e43a40c681530a9e31640cd920581ce080288ac019039a021c02d82d91f5d338e7998183010e016c061848d19c6336466881cf1ebe12ac6699113199a02e435e86bf0f5a1ebc35987551a06002488a8c9d23ef174c23f8470a22b1b9414b8bf3053a120404b4d03a26611b464e84810dca2fca671c48d1e66060c043805b039a47dc88980b90d7e1b0c3d7878d0eaa1dcc88a8f5f19c6340c900920386ee297a900d1ff0a7a12c458351ff99ea329c23686e509022fea681cf3300b6060c8fb848d010e073488980b9222a1b0c3c6877323fe338c227842d0d821e7437e80c10792006468184e1084e165c12c4d03839a12342a08d02a3ff07342468c930a7a154c6484ce3830619bc33891f919c62dec56a841b16ea179430a8b7c99c71afc3d787550dc2073424680bd0306021c7cc91bd08da0ddc23e8481031e338c5ff91fd833647ee02980a0a3f31af43d686a72231445606181830c6618ac67785bb14be2dec5ba83770bca327c88a8b7ca3ef073424680c3010e129c2558ce519160b6405c86bd0d7e1eb43d786b30dc21c1c3aa8cdf08da00248949107993e1b9414b8bf5053a025a66fc2d9017a021c23e848119be2fd43728053193e441c05151f3a26612045f5cc830dca2faa8f8c409081a10441e483d108f61f5c67c51e78b76468e2cf8b74a2c7167466d510b97e61b9464e50a5805611e2799c43b0812060c035845d15a930de31b862b06da053a290c05b0d7e1b043d7879d0dc21d1c0c4840c851f0a3c2ce8c9309d23082147cd0709d230da0c4c1cd0306021c00b83d103220ddc8b14183851e060c06880d301aa33548d18cb4830714840c4818323e20bb4852878883073ccc29081830a920a3c8f34189a3e6062488581890a42060c8fa4189a3e6178c0c4828f19a247dc7af90baa3e73ccc29081830a920a3c66691e7222e47c61478f3319a9479e33791e70ac53cce0c48183051e3ccc8fc8ccd092a47cc3c48caf05a247c28f9c1830a421524799866f05c247cc0c181891e6647e46668495229e47c28fcd0ed19813cce29081831e66333424a91f723ea00328fbd11323e147d62a4866f23e73f242b151f1831214840c1854d09c20a3c043805b23df334482d8c2919ae03cc0e5815f23bf02e47fd813a9e67060c290866f0ce246e479982c921393cce290828f030646e40c4911719a23ccc7af848f19a5445e337867121ff0bc484e4f3383121484147808700b6334482d8c2919ae072c0af844f21fd06260c1828f222e0624799913b0f12335289dc66f0ce244ea799c189222e0a3c799800d19a9428e20490a29e6706242048183051e428c1788cd48313445c29081830a92153c2a684e1051e021c02d8491087606241738475199a1e2464e8caf05ae182c25f87630e5e1b1c05c8187235911d61778f32831310ec24891170a42060c2a4854f0a9a1384147808700b647b466691cf23be061c05c818908e9477e31584090c6616ec8ef51ed8876124402d8f3305920bc41758c9d1912083c8f5840d07920f4423d8cd2a3d71d0c3a587ad0eea1d6438084bf04b218142cb85faa3d306040e1902518c247961b283a2a22f) (ReplayFast.packedGroup 6 0x31dc1669142a25b11c4043805b0cde19c48e180b90312165c88ac61f0bf9333e25380bd018610ec238808700b643bc05c86bd03121eb42cb87590bfa181425d86f119a632bc240847d1f4a2fcc8c18cce994b129c238808700b6326464e8521859e02e4290854189c63292238c47105c215042469099225a4584666849b222944b684c9125891a125c88ac47719e142662468491092a123c7cc90ed2131443e651920319a943566808ffd8956339a2a0c54119893fe62568cfc8a8311c417080671ff215040e691b523d1341627d854c8a83150423882e107460d941aa839f1f923fe417390d5199a33b68bd85fe8a833fe423882e100ce021c02d8541229e02e435e86c10f5a1e743ac86d519da3ff46828cd918f23342682c2e105ce019c0c190bd0a9a341423b910f06ee296c2e98c7919c9443e270805b193e13c46118ca501e6057c09d50bd99d6329c6848f5f06ee443c67a4ffda1da47346754ced810e016c7fc847105c215048a780b90d7e1ebc3aa86bd0f5a1d64173818319da3ff48924ced9ff211c4170806721da33b42ab91b518c515067fc847105ce060c043805b08761504896914701721afc3d78755222a3274666913321794456360879d0e8e1afc3d787550dc211c41738183010e016c897854d09c211dc2069115002e4572897c183010e3424653919b226633d2896c47105c20b9c23a912d19b111d621d805b0a9a1524270854f08e944b6653918d207f11dc67a45419ff211c41738183010e016c2a0914701721afc3d787551ffa32746669133225e334a7fecff908e20b8403391b50d861e343b9847105ce060c52f853d06ee155c62d45419ff211c41708067030615047fe91b518c13ff629a903e8a8311c41708ff90c06165c2ff860505ce019c8da843b010e016c7fe8541017211dc0c44ffda25a43a27fcc47105c20b9c7fc838d1f920e8c8f4835506ca3ff487c8ccd21ab021c02d8c9b05ae02e4360879d0daa309c86a815b18bd43e62558cc09ffb3fe423882e107460d941aa839f074a0e347e491e90306021c02d843b226233347fe8cc9094a43e416b80b90d7a1afc36087ad0f5e1e7437387550e8e1b548a884e10a8e153c8998c65185e056c0f4513387a244ca8a8c40d002e0f440a08c2e9ffb10240c1862b0c6a14d427f8ffd167544c62568cc91ff211c417083a306ca12b47e4838d23d20b9c0c1808700b644c48a880b914be0a245bd5151894e3fe423882e107460d941c68fc923d2016c360879d0daa45446328c2f02b603cc274813aa2a31b043ce87470d7e1ebc3aa86bd0f5a1a9c21d8ff908e20b841d18365073e02f40c1808700b60f448c4840d08da165c27484810bfa44e45f18319014544c631a862b081213fc337856118b6308c2ab84e9165d449664e8cd1199a3d7c8fb8cd2a23306440028070a22b1b043ce874705ce46f48d78ca0a2130f6423c45518aa214f2883c1cd039e336287ccf9f08e140fe33781d70aae15845b24ff988e20b9c64d8cbf0de3060c901454198c20b5462d41898d821e743a386bf0f5e1b848c4918b0312334a238c6370c5611c417183a306e215042468ff9207e428482d86f0a07f33347cd849f20bd3fe6246849123ea47e22a0ccc50a8211c48fa8ff88a8333142a0847105c63e5c7fc8c7919813fe681f8fc90cde15847fc8cc8a07f3f2462f4ff98306155c5b2454188e23f242a081c318bd15062a08ccd190e11c417183a306aa021c02d82db0b3e340a2a0c5411989340e7fc80b88a8311c47e484ad19f612ac2a08cc099f7073c0e18c688a83321c2568541199131f61698faa8a8311c425382e3073e021c2a082d319f6330c1e88c7d231133ee2cb859d0bfa0c6414b8ca898fb060c04387450f5e1d54236848119361b945f8454188760b8c1d1835500b602e435e86c10f5a1e743ac87470dfa15048c5801904b915067e482e30b2e16742fe8c6b0c0a43a2238c4710a823352349cccd21f232222a0c471030618dc3158541091a31f48dc8ce31ebe416c1ba91511a021a4c1ab8a1499c712348ad4c7d891a1bc47cd8d09093e126c89291148de312348508f5f19fa12646784541839a11c4043805b0a821bc48dc911301721b043ce87470daa31f48d091ab0a8211c437881cd010e016c8dc911301721b043ce87470daa31f48d0854d09c214d48d991d498fb1534270805b1a0a40fc8f846f1830618cc31584a9095a47048ed91e7191d15062388c8f039a021c02d84710de231f488980b90d861e343b9818319c634049018f5f081207340438cfd0a82423c16f91088a8301a40e681830a8214f467d80c505be060c315866f194a19942818b7e99f7060433980e101ce472463381bd033e44c2671c471030618cc31585bb222a468c6804c7da1420b942ff80690636323c65182d9041e45a2378c1cd08e2060c043805b0186338c88980b90d7a1eb435986a70de2297c1bb8ca323921d3414d8297006631f400f802904120a7487b822f0126054c19e8111033604cc60a4ce3839a11c4043805b094e12ac6788c8f19ce0f4416c80b90d821e743a38bfd081e10fc67d4bfd8b3a33fa238cbfd19c611c46448bfd0306021c02d8d030a9a46e42709113199a47bc87cc6330c5610248f34d038306021c25484ad094a33446668cd30b3e0f448c48d030e8a41163d7875488e3)) (q (ReplayFast.packedGroup 6 0x11ce039868b010e016c238847321de02e4360879d0dfa1af43d687110c2e3ff429e8183191e33541078fab23a60d542fd910522e51a2e0e68cd48c2f11cc23890ef00e6021c02d8c8f19aa083c0e68bfd1f5d11ce29e8073191e328c66a82d905d60a6c14b81cd04120a74239453d88e232b2180c61716f618cc3158b7d0bca16cc5ba407388e2060c31b862b00e612342488495091e47e47cc8c7b222e14f47af905b19a6323418091ba8a7b124424791f9236e3392180c375185e06461bb835713c101ce2388191001a064403984710cde19c430d8183060111ce043805b01721b043ce86fd03063e9c881825680e711c433786710322186c0398183010e016c6578cb1197a11cc0e68f5f05ba0b9c65980b9190a1b043ce86d50d161c9465c85210a791c962a684f109c232da29ec1cd010e016c16e80b90d8a1dd43c786c30f1a1dcc35f87af0eaa1af43d686a7030614f42f984b7096a3cca345c47105ce321416e81cd0306021c02d80c3053608247d7852196f617945be419180e611c40c8852121f244ea290c47108ca445c17883a306aa021c02d84ad0956322c67582cd039e3f8405c908b193d119665884ab222d064603984710306021c02d846503220b9c89d911d095a129c255910719ca334464f80b90d7e1ebc37087070eaa44a423f846c832301cc2328b77032207340e5910719a2408c614419180e611945bb8471010e016c0c88c89237e0b3464e820f23a6180c2fd80bb0c0a3e9414e82a1053e2fcc7ff8c76832311c433786710c3e021c02d807308ca0b3c05c86bf0f5e1d5437086bd0f5a1a9c5bb81830bf61c941bb85210322297400b80150966474c236868a8e4b01cc2328b770bfe0bac392845119512dde0c1808700b6030c25684ab220e322c66882d901721af436087ad0f3a1c4437e8b770b2e17f43028fa506060a74882829706aa3eac64f4b779916016c819903688cb11c4043866f0ce232bc65881cd095646fc8768c99190a470c10791d30313187c2fd407388e2060c319862b0cde19c420481890c3601cc3c48ccd0b761d0c8d18c8480e711c433786710312186c0c1807305ce11cc180c743199901ce238866f0ce2062430d83010306021c02d911300e602e40e68ccd0e8632ba039d1130cde19c430d843b0d7a1b043d6879d0d4e1d1c37e8cdf09c21534232874322be019403947438c162df2039c4e100b6325c8af807100e6001c0a9825706aa053a232c4090c5618cc2dd8c85234632f20c4c30108e219bc33890ff08e20c0489d8189039a441c2a6854909c2153c8f64189860210ec238808700b6062487780b90d7a1afc36087ad0f5e1e7435386e10e8e1bf429083771912481c7d5807100e6165c1aa800902a6180c20680bf09c204dc0a78c28831311c4232818923860b34644418988ca0c0421d808700b602e4392916d05d643d40c44725810e016c05c86c10f3a1bf435f87af0dc21af43d687110d4e060c6418c9d240e01c42cb8005000e17ec0c882570c0a0e3c181446588e232bc64c916d05d644b2180c471030619bc338846505ce0c043c4861b08e61c940e69107199a3274252860b19a6174c5bb4725830611c423282e706021e2423991470876021c02d80b90d7a1eb43ac8ccd0c1612fc29684ba8a43060c043805b223111ce8718a5e8603119406184ad0602441c8f2900a8603129c256846505ce030c21d840908e2060c02d862b0c6a11cc1cf83a3074a0d541b284ff0a420c0416586ab166a0a245274301887611c4043805b01721b043ce87470daa45443558cc9060244da355ccb909d23092290c409194e328461183d11fda13a436d872d081911ce25384ad017a030c21d84710306021c02d847321de02e435e86bf03121eb43d785970d4e1d6437085fd2272181425f84bb0a4233d466c848106ee2fec0c7819b014114862a986f119ad11ce25384ad08ca0b9c21d8471010e016c64e8ca70a423262232c43b08e2060c337867108e6186c3558465039a33345be860b195e016c64290290b3e4022232c47108e6003423884730d56119421d84710d56060c392920319111c9604392070b3e3332355d1cf1999119623880c3030210ec23986ab052e0a6c14e802d0812021c02d80b90d7a1b043d6879d0d4e1d1c23c84af08ca320467c46ab881218ac31985bb0cde19c430d9047195511ce061843b08e2016c25684730166073c8838c9319720e7c1d183a506aa1aac8c38ca68d57030c14d829704120a747eb4473895a030c238808700b632941d1835508e6324c65c82cd0172422c897447388e21aac1418473213e0b4c64244738d56030c65283a306aa0e7c1d284a708e2021c02d80b90d821e7437e8cad0602464c6464301810e016c05c86c10f3a1d1c35f87af0eaa060c1e8918908e6165c180828714bd1aae0618ca5073e0e94253843b08e2021c02d8ccf05360a5c10a829d225e31cc1668c8d18de00dc03886a70d561eb43ce87430e2a462418285970e4931ce061847100b632cc63983d1006e01c435387ad0e8640c4206512f818610ec1cf83a5199e0a5c14e805b01721b043ce86fd1f4e40a606183a306aa40a46424ccf80b6326464182cd0172481c8c286bc994b12b421d8087194a324c66c82d9240e16746834ca5894e030c21d8471010e016c6678ca5053608548968c89195e) (q (ReplayFast.packedGroup 6 0x22c61e8be5053a02e401b848120b2025a799c43b01aa1234061805b0d3a31cc6178c13011200d40ab8fa2897b18ac14784bd1f5214840608199005218cc20480c30b6232c2290c0c3033200a414d80f901d63ea403982a90c6e18ac1ba8f33094a14847ffc1d1187230bc7f6c5d31845148687580d5091a01cc154805b1fda2ff404480b90d821e7436a852100b6167c61c8c191ffb0d5c8424fed881218ac31985bb01aa123434e8c8d0aa230ba799c409033200ac23c84ae9a0f31b47ec8bfe999f102431586330b7634246498c350b3e15425feccab0b3e320a392cc83184615461ab8a2a897b035424680730552016c62b82dd097a0b9c80190a9094a1d5462980b90d7a1b0436187ad0f3a1e343ac87470ee646742a844bd80e6315c16e843b01aa12341548c3f0b3e12f485484a508e912f6039805b0dca41345f2447580e6315c61f859f081218ac31985bb05ba0354246805b0eaa12bc3f080b90d821e743a391a4851f01cc33982e506020a3c6238cd5032a066401180f9097a01cc84d8c47033203e46078157215e016c24684a7095a12ac6698cd919a20f44667428f85ca01cc339828f17fa0a3c1728d070e4a428423a806918f247e2392c2e50e4a17fa23ac2e5051e17fc301859708ea0c04039805b0c6e18ac850806918f20c6c18787550de20dd47d48c3f05b2446a683c2e50bfe1024850872586424772147c47500e618ac31a84ad0956341c1478c4f1ff23ea43928c309a0f01cc25687550956123418082e500b6329404482d501721af43d686a71fd90a3e03984ad0956129c23a862b0c6a0a3c6268cf51f5230bc392c4ff09d22cea147c28f05ce01cc2568755091a030418082e500b61c947d48199005203ac07c8cb10b2e462434e874905aa1e346538c2318121b5c66bc4e9227d32c631b862b06de09b2392c28f05ce01cc2568755091a02f418082e518820b54392869d08fa12042cb8c4917ca17f4029831501450a3e03984ad0eaa129c246830105ca0a3c6468c73189a33d416c808919610a3e03984ad0eaa12341728cd71f520664014829b051e0b54671c2d919050a3e1e8808b08760c0402d869d01721b043ce8747051e103266bc073095a1d542468301187e0b6434e8c6b8b3a315223ac30105ca01cc3398475188e33540ca8199004603e425e80732136311c0cc80f9181e055c85782a900b6123425384ad0956334c66c8cd719a111d618082e500e619cc671847517fb313c5bbc1950332008c07c84bd9e66031223ac30119c601cc3398475097a43b462581950332477407c8f32897b0c0467190a11ebe01a423a82e50bfe180c2cb8bfd05aa0224039805b23b203143aa91f901ce02e435e87ad0eb212f46468cf708a2481a25ec605060201cc1548467097a12ec2288d070aae31aa23ac2e50602338c2ff86050c06165c5fe82d5011201cc02d84090922428423a875501722ddc35e86c10f5a1e743ac874722f240fa671c073095a1d5425584a7091a2ff416a808905ca016c05c86bd0d821eb43ce86a70daa3fb46718c4f1ff23ea40cc8c3101d603e4274913f18293fb6039805b18963ea40cc8c2d01f230447ebc0351f33055c0364ce380e6016c5bb8c4d19ea3ea40cc8c2f01d603e4274913f182532c67d48199185e03ac1ab912097fb0b94039867319622ff41738ca3188242640ca819901f2338c8ee8f3381c2039c0e04ce380e631047d48c23033203e46048157006a0aa402d84a7095a12ac6398ca7194a335e2358ccf887613a40378cb7881a32067e686a698df01cc6238c6f19392ff665882e500e62ff485086030bfe01a420485970636423c6518c831952022c24782d908a231e43aa920697fb32c41728073094e12b42558c81194a31cc3aa82d917f932c606480d523912ff6045848d05ca01cc02d80b90d821e743a38b77189e3fe45fe8fa9205a30c2652c073189631bc64f4c8180e630fc6378c8298e701cc6268ca118df40ac0cc4b7780e60aa423387248eab07440ea8c351f52314a392c08b0876016c34e80b90b2e1af42fe87ad0c0a45f234ec05b01161a748c4468b99123334319862b0b7633442cf8b6e88e3325c8cf8cee80e701cc180c0d5198901ce23880730602003229ec05b231d0c06238830100e6123488b407380e61a2a0c1c6730cde060c1df86f0830718dc315836c80e714f4180848d00e611c40c186370c56335489d8377191e1c946738f5f19e212648ea905f06ae0dd44f04725860201cc89246f1a20a2a7a29ec53d0d170c040398d010936338c7af8cf08a7b0c04238853d193a1a2c8478461093246ec653468b893a47148db8ca68a7b12348df430188e20c0400683010a7a01cc23882f107461a2c16586f106aa021c6478365227630c47fe8ff901e6072c89046f18a7a1a2c165830105e20e8c1aa839f074a01cc043805b1f561c0437c87750f5a1b1438880b90606073c3028ff90bfd1a2e18082f10a7a01cc1d18355073e0e9402d8ca305ce3eb414d8c8f053a08241668fd6860301cc66a86f11f3e01cc18086f119a914868178c96860301cc1808cd488e718cc31585b2860311cc23881830cde19c42908301192d1486039868b010e016c23991130a7a11c40c1866f0ce2328c30d8d010a4202e435e87ad0e22340c7d783550412441414c829d05f9185e14c829d1f49) (ReplayFast.packedGroup 6 0x329417580eb2386016c60b854d09c206246418c21180e3234044815702761b4436b87ad0f1a1a9c36187e10171062625e828f0cde19c40c484bd182e1534270828f18aa3e8c7d48c5d033203e465282eb01d6470c02d85971f6a40cc044820f0e02474c3ba86af0db21f84617835702811f8624787e0982f0a3c25e8c551f463ea462e819901f2329417591c300b6305c64190ad1842301c649808902ae425c7f84c17851e12f462a8fa31f5231740cc802301f23294175802b23863ed46088fbb182e3cca7ddc62b0c6a443260bc20f0112016c2cb91d3206612643808c35182e1dd41ab8157202932963378671213930466168ca518213ed66048ca518453e8e8e18073188631346258c3f01a63e8c2a684f1183631440e891ca9f4701cc8df8c41041e0aa40458c4301a6016c3aa8c532032474c2fd86051f4a0a1c28f8a5e98ab12f4147913b097a102462a8fa918de0a3c62e819901f2470c85182eb0d3a3e6e6468f33985e304c652c35702ae3eea637c0730c5618d4682875498bb03440698c5d23011a761e884970116470c0cc80f901d63ea402d80b90d7a1afc36087ad0f5e1e74353868d0daa1bf434e8c6f0d3330846038699227d31be0cc80f901d63ea402d820f003600d460083571f551a760cc80f91f523024611869d1905315625e828f00e6313489d83d1092e0a3c0398c43059e034c61f90a305d631041078c5518a215242a7854d09c201cc02d843f081a47ac6274c5580e630fc04582cf0eaa314c8bf8c54897b0a3c039805b0186123425684ab06021d5425e8fa9033200a407c829b19fe31bc6728c2d1822022c01a81571fe131be14780c3097a0664014829b19fe03e47d48073095a1d546378597194933fe877911d193132967998cff194633c465a8089224d31be337867122293056180805b1812308c651803522811f861808c8f1862305434ec15720dd12f603984ad0eaa0c04255848d0186016c6218c4d189e314c62582cf01161a7421d80b90b2e1af42fe87ad0c0a1d6425f855318a10a3e03982a900b60a3c25e8c47213633340cc90af005603e460781570fc2022416b85d319a63d7c23d8cd1091a12941808cd519b210ec0e98fa28fc312f463782df193912f614784bd0fc20b9c1708b7708ee32a23f0c4bd00e61f846528f5f08f6312c0158198994b1f841479113097a01cc154805b0c6e18ac6528fa9032a06645bb8375033603ac07c82df1f3615342708cab1f6a174c6468c2f18260d5c01a8157027a1b443d686c902293ed67d48ca1184607446674cab80b630e46558c9703a20d5c7da90229f370b7c0cc80f901d63ea403982a900b61d546588ccf211e32346178c13041e0d5c0ab89e902720a1c36b89430f1a0c2437f8a330bca0972667c19901f203ac7d480730552016c045849b0ba6320c6048c2302ae0d5c09c86d70f1a1b0c05c80d10192316c7ec8bec996301cc3aa819901f203ac7d4805b1956342481180891f361b5c3c686c3199e02e2652c073189632a403482df052e0c4c06247e1851e444c25e807300b61f842a684e1194a118423d802d00560f240cc8c57187e41a424f84130e961dd438090c900e6016c8198c40994b12f43f0854d09c2102414791130c5618d46528fa909f53296204904b00e6016c62b8c3f189a32a42cf83d10e9a104c61e874b04161dd438082588fc318ac1478633081216ec88984bd00e6016c3aa8ca508c211ec01583c907b206646248c5720d210d424f840f0fc21d1c3ce86c1060202e2652c62b051e18cc20485bb222612f403982a90c6e18d48258cb120163ea45bb837509fe0b7c392808919be174c3eb8cf5194a30ba66fc19901d63ea403987551872457c64b83570122333e06880c91a0d32c61478409209601cc3aa9113097a0aa402d86370c5603546588fa903322ddc1ba80eb01f20b7c3928ccf011202e4360879d0e8e1b5466f902309d24012658c0d50812412c0398c57187e31342cf869c96ef19cc5bb4ca980e644d225ec073055212f465482e71962435465185d3205233c2658c0c301820a3c8058fa9033200a465886330c5610242d8502b9846431462d500b80e6313a654c073097a3fac3aa80c3051e444c6548c4f1f52066401480eb01f20a6c80590299ebe339a805c3011ff53fae0618073055247042528c4f19e206642e980290536328a654c62b051e18cc20485bb097a01cc31a8d01189e323c67e859f1f5230c427f8ca589d22d32392c62b0c6610242dd8bfd0e4912f606180c1051e01cc319862b097a32943aa8feb05ce43ac8058fa9033200a407c8cb119523d7c2d84ca98b2e0b9c87580730eaa035424682a900b612bc20d8ca9011202e435e86c50f5a1dd4353878f2052174c67b86070be540a606a805b18723064685803502ae11440374ca98cde19c430a8cab1952181c2288aec9fd701cc25e8ca50eaa0a3c8898fea994b030c06080730552465c63c84a5194a174c6724feb81aa1234061805b20163ea40cc802901d603e414d8ffb08c23d7c8478c8b185a3044044835702ae3faa7fdc48d00e60aa402d8ffb011202e4360879d0daa408c2e98c8d185e3ff4609502380b630e460c8ffd192d3fee24680c300b601ac6398c831846022c1ab80b91ff6421a805c0d5091a030c03982a900b6312c62b8f5f215231343a686e5052e))))) (q (q (q (ReplayFast.packedGroup 6 0x3f246768c4f1876306c315866f0c6a12b42558c5309fe15845288c4a8273001c14782ed073e019c02d86730cde14840ca8199212a03ac2f883c703e203142468139017202240458c728273001c17683a306aa016c360879d0daa1a7486d81388d3b01cc81a45f1833203ac0ca819b000e425417683a306ca0d541cf83a505ce019c02d8fc916ee430c81580bd091a02247e280b9180a00d47e0428f800e18dc315828f0be23ea462e861786e23f3a2f8c0d301a2001c03990b918750a3e00386370c560a3c16483a30a423ea41b8452180e63112147c007051e42ac157cfa90c12001a147c18900e6310c6268c3f051e123c627428f80e63134045800700b602e47f086c1195231043ce82f10dfa41ac1d14189800e01cc31b862b05c60e8c4bd8370800f01cc0038c47033200ac0c4847919a5062603980072136311c0cc80f9181e055c1478c5d215e0aa4045818919120b9c64e8cff0ba6333415790f103a6336423ac4ad22750abe246849721da33420c4c08b00e6001c84d8c47033203e46078157032a066c1478c5d215e41bc35487af0d6a06240e28c6119aa3f645f98481012906261478007195e01cc84d8c47033203e4607815718ba41bc35387ad0da21af4166808b01d6016c05c813b091a1264270854d19b1001e1478073000e062403382e719fe459415791b70ea90abe7af8073055e148462542af88ea0abc290d0a5033112f630584ba855f01cc02d8c431836400c62b80d3093e02e435e86c10d8a1eb43ce87750eb21d1c3c782af08f60f241ec8c49086a103427084e90a9a314a23ac07300b63ea4621900318ae034c24f80b90d7a1b0436287ad0f3a1dd435387590e8e1e3c157847b00560f241ec8c49007210d48bb42af80e6315c24f8c4301a619bc33884a5189e186c62985f10e8506260038f5f00e6016c0c480a9016a1d54252854d08f631bc27083c907b23ea46248c4b149600e465b807083130a3c8e180071ebe11840398189203a312c64580d31f52066407c8c1083130a3c00391c3015a3d7c31b862b0c6a06247d4819906ea00ac23d8521094a30c46478cfd09fe0d5c2748a0a8313470c056846100e6016c62b8c43187e41a424f80d3031211ec1ec8c49086a481c804801104b1062603984a508ea313a056cf5f00e6016c253916d08f600ac1ec81991892310c6258c3f188200e421a80d300e21a9c3d686f918d640ca003c073055202b400382e719523ea47ff80ad000e0b9c654819901f20a3c62e8fa921d6062402d82af185e304c650803502ae02247e080b9091a31ec67842af815a001c1738ca9033203e41478c5d1f5243ac02d808b097a0abc05c44bd80e60aa4173869900b61af43d686a7097a174c7eb8c08897b1af43d686a700b63f5c60c4007831202b414780730cde19c488984bd1f5206540cc80f9000e07440e38755184a30e46168c2f183a12a42a48fd903de186c6188be31866182c24090cb1089001e14780ad0312444c25e819901f231747d48f9b015a444c1478189097a3ea431b862b06ea185c00382af89363332003d0b70116066407c80eb18ba3ea402d80b90d7a1b043d6879d0d4e1b54811869d000e42b46108f99180d001e045805b01721b043ce86fd0d7a1eb438886b3053a01cc15482ff1f4e17948828faf04b6119c003820b06ae025c60f82af17c51a7602d8c2518163ff46424617833203e40758fa9199e32aa25ec07318ae32a46218c4d189630fc045849b097a07443aa905b183512f606980730552016c05c86bd0d821b0c3d6879d0f1a1a9c37e8773097a306c1ab8d0304ae17941048616897b034c03984bd01ee300c837816518a112f6034807300b612f487b806d187a00c401c8215005e0f5c62444bd80e6416c629806900b6054c0a4814b06aa138412b853f18a2001c2878070831302b41478073055206241738ca91f5231741488fff1952066407c8fa921d61024825805b097a1a746508c2f1826022401a815701721af43d686a71fbe01ba34ecfa9081218ac31a8d0521d6016c04580b90d7a1eb437386a700e60aa47d48699033203e40ca819b1fd6305467985d317c2341c1d381e0897b32a40cc80f901d63ea4204904b00e60aa402d84bd011602e4360879d0daa1a6434e85d322be44fc60c469d80b6302466b8ca68d333fb461c44bd80b632846178c1319ea02240ab84e923bd0a466598c990ba632f20c4c409015a0a3c03981891f520a443aa8c6f0a423faa148c28f015a444c0c4819901f203ac014862b1f5231742048635097a34140569113051e06247d48c5d033200a407580f9097a1024825805b0d5e02e4360879d0daa1a64056828f222606247d486af033203ac31b862b06ea3174204904b05221a7485b829d0d551abe31a862b081213fc31985bb011633e46178cf50fae13a43e946ab881218ac31985bb00b6337c7d3859f14e20e3c681469d9966439c61286ab01160242148c1891f5231740cc802901d603e425e84092096016c34e87251962022414844bd81860a6c7fd4189881218ac31985bb00e619bc3388c57188630fc2cf861b189e182c5d940ad851e12f489d8c55097a0a3c7d18fa9032a06640cd80f9194a0bac0c480ad03a207540e38c251802308c60e80351fb230cc5f191d521960a8422790d883130a3c25e8c551f463ea462e819901f2) (ReplayFast.packedGroup 6 0x1e7434a870b0dc6006c145818b0062023c14e819b013e2ffa157ccbf0c5602c431985bb032244d431b807306ea0ddc1578c8d185e33e43eb835713c50abe0c880b1226a18dc315807306ea0ddc157862b0c6616ec6438357185a30e434c91a6855f18ac31985bb13ca278c2e98470851f001c5e48bc123c22f7a0c8c0b1226a18dc315807306ea02bc0038bcb193a32846418c2300be03cc1ab819108120a3c254854d09c2050436b878d0dfe09d4638820b04ad0a3e8a48a14832318cc3158c9f0b762ff42918a10816318dc315807306ea001c17280b1188e31345e1806301ca04d461f8c1b06ae18ac31a8139189613fc62984e90a3e2812058c2e500e602c41478069095631e4172852103210a3e31b862b06ea32fc31a862b027213fc1bb8a5f22aa0a3c6468ce519ea0d5c27489de851f45542928c9306ae279423389dc832318dc3158375000e2f245e08bd11e5a0642058c2e50c6e18ac1ba8007179632746508c831846018c0728357016204d625580c48163308c31586350272327c27f8ca709d2149450240738cde326c039913508ca04d407280b120b612bc0b882af051d12be64d8073226a04d4058905b081212bc669914b199a174c66c8c610cde158466a855716bd12be82d8409226a12bc29d9111203d14ee1bb9122895f416c2049153240502c623280650c6e18ac31a80b102e20db47c942af81ca01940c7c30b018902c631586330b76119407280650ce6063c6698c8919a23334349859f0ba629b406281851252414405881bc831f18ac31985bb06ee063c6468ce519f2167c5384285861a03120c7c3770c5618cc2dd818f0ba629b48369072831f18ac31985bb192e33bc685859d14b229b42338a48826b02f40398c9b0cde119409a853b031e12a420c855b20cd063e232853b02e202f42578543040e0c7c661862b0c6616ec0c78c8919aa333466d906d0ba6181c5d5418f86ee478c6664135993601cc24680af2006150482d9039026a323467282af236233e209ac62b00e618cc8018c9b08ca150482d85bb207214d424680bd015e04d46448cd1050a33341e8859f0172174c360868b14da1e740c287471252103c2169052826b40e424680bd026a0ddc2f8852314b6174c63680d901721afc3d786e10e0e33740c745f199c247522a0c4af081215046698cf506ee46522a0c66f0ac2150466c852321791506292910f2406318466685570ba62d7a232c0070c6618ac5e48bd117aa2f7c1bb85d314b63cb482d85bb234e2f4a039c06505ca01cc07380c500e6001c3158635095a12ac23285411785119625584ad00e6001c31586350be211942a08bda8be3001c31586350a822f52232c4ab095a01cc64d862b0c6a11942a0c4f50a7705c40328c3688cb1494003920317a10a3e2ad820680e70b9403280af000e0a3c5e18c4f1876039406c807301890a3e1728c9b015e400c14790a10c06416c2cb8465192633d46348cfd00be083c24780d91f5d119682d82e500ca001c23285211e591196337905b0ac20b94032800708ca0ddc5e8852181ca0312232c2e500ca001c52b80c501ca2f642a98bd6851f326c05784ad00e60a14157828f18d203647fc42af99e20364632428f86ee149452f428599aa036463040b1860e028a057c0af05aa0b4c64440af99c63272039c4ab207212b42469003017201cc05780b1188a1234255903901721b043ce86fd095a06246448cd122c640ca0c4c35523221bc2058c48d095640e405c86c10f3a1bf417280b10d1e30fa058c48d095640e405c86c10f3a1bf425686370c560db47d58c89191a324c29286f0815f0b9418f80ad93aa17f2039c6c30f1a1dcc2468ca11882327c6518ca718b614942ab85410a75001e00380af015a0bb41cf83a3074a0d541b2807301623f248128285094a2dda058c073015a0a3c0034073800e02c480d80ad000e01cc3c480b105da019c0ca839f0cde19cc1d183c703e203142568365015e30940e98cb880e702c400380ad05da0e8c1b28355073e0e941738fc916ee01cc14284ad199902c600380ad05da0e8c1b282e7015e40948068ca91f9211d2056c007016202b47d48199005611ec0618608815b02b4058c0b10312001c157800c86031e343674073815e01cc154907f0ba64242157c0071f520bc43044285833203ac0ca819b1f5202bc14290c503a631a2142cc1d039230d2058c189015e02a4059800700e6016c61f8c4301623eb4174829b053a0e7c1d182091fd102c60398c4d015e02a4059800719523104178839f07460e941aa853d0162181438085ff0bfa1dd425585970e96313c8c48c4a827312b485040af800e02bc09c8285051f45943c44285800e02bc180813905da0e8c1b28355073e0e941738fc90a4206540cc85f116ee066c07584a720560b5c6664139815e04e40cc802b08f6030c1574139815e02b60c4800700e630fc62182cd015a0032057c301000e0a3c17683a306ca0e7c17386730cde04e434e8195212a066c3558789078e3f64357901b015e001c03982a9181632645f78465196a00d40ab828508764362357cc250596308a355c69d033203ac0ca819b000e0e8c1aa839f074a01cc154806b0cde3f245bb90c3218e40ac16b8289050a333440e87ff095a0c642b0881b1042429c40f469d800e0e7c03982a91952310416582891886)) (q (ReplayFast.packedGroup 6 0x2b601282e307460094171839f015a0c447d640ad851600947e48673015e06f405682a916f629d40c28932815f03947db8fe5004902b6012862b0c6e0dc47e486730c6606f4056905b027216ec66691350ba6320c62d8bed193e067c2cf890f08ce23d2056c0251f920b8c1cf866f015a30ec6298c4117ca313c2b0855709022914143831112ad02b60128fc919f60a2c0728f9705c6022c062848d015a31646348c5b17ce017c16985250ba63334255819118ce318c05c848107a21b1c236872f0ead02b601282e30c560e7c1aa8633015e0c7c05685b3199a06245be40af85c63f2467d839f0a4a324c5fd805f01964232048c7ad0dbd00960128cc2811f3eac1438fe6804b32fc0578025032a06b47ec808b030218dc3158fa906de0aa433780910ce60efc04786f108d2119c14782e719fe309c02e81d1030609c483d8c75181a2fc402080cd0161060e0488cac815f32fc01280910516022c0c086370c563ea41b782a90cde19cc1df86f108d20a3c173827119fe02bc67f8cad18be074402e80d7074e3fd47d340af81163ea460e8c2503060e9c057428f804a060431b862b1f520dbc154866f012219cc1df831a84af095c00d86970e01060e7d48c1d184a307c0e380d7074e3e9c14e829f216e308a047c08b032a06b40cd8fd91f52001c5e68bc121062ef45df82cf00ba074401d818301261ad43d786bf011e2f5a0c1c007053a0a8485b8bca815f0b9c03087c1185a060c34c4091800e02441398bce812300947d486370c560dd42328199005243240578cbf033200a486480e71fb206041548fa905220a3c048846a851f3ea4148830b063e02b44ea8cc3051e3332048c19901d6008c0c082a91f520b94062848d095a12ac3aa82af194230bc6788bf719ea33940448090855f0abc37842918522309a232c465197d0c6e18d86f088d7330c378869908ce280c1ab8c830ba6325a232c6730cde0f040128fa90c6e18ac1ba8cc30de23ea40c082a90637119c613829114050abe2338a0285230d5c6434025988a32fc01282e70ce619bc33882af06360ddc1458271057e330c232861f08ea0a4466691ad19890a4665d8291197a32d43038a7288cb0ddc6568cc90a4a251414f8c7486373e7c01242af804a09cc145c007179d04260a1810884b3107427d41918322319c0678be6832303640658bf8830712ac8764025988a32fc66180250a46060a0c5c0cd1f4d06262f28b74830f017c12c408f891e4202039c29d0063011c06e80a2804b3114039803105be0a6c012866f0ce2023c6668187081231e48a58cd50c2a336c3038b7c830f00c4141808f22161d3463b803d1912017c03990bb19a6021c88982df0536082466883d1030e30a407981cb00361a343d786bf0172033c66a4187991201cc6668cd10b3e18ac31985bb000e2f4401882832216334c16f829b0052009437286730c6e0db40a48cd502de05c424081bf212623d2047c08700e600c416f829b004a0a5c14e86e50e9a0a0c31b862b0cde19c40e6818b081231e40c3818906ea11cc30a808f19ee323467c8cf10c0e166c5d9408f8cde19c430a828b03220a3c047835716fa323c3038c94851f0a3c51785e51465064664b83571a0246a48a9848113e9061e003818717a9062601882df053600940c58c7900521b9433986370c5619bc1b6814902de05c40df83c12126062445c4187800e2f7c24d8bc900be061a0c5c1cd010e01cc01886370c6618ac2dd818b06ea06446468c2f19f21f5c2a841918dca0b7c14b829d053618ac31985bb207208241418191055e321c1ab8c3117c630b4240859f16410abe3728283051e0c6c5f582af191d0a3e1478a108637167c6738bf5055f1204501428f944e119c4fd4191810e30e468091a921e633bc079828e831718ac03986330b76412c81c803105be0a6c0148025052e0a74372874d050619cc31b818b03220394062836d029205440b781710a8606fc8498ccd055e2fac6488c8f18b21564478848119850abe6608c5f198a331c2cf85591235062e01882df03160a6a039c03105be0a6c37286370c5618d415784ad095601cc6298c4b188e313461f8c4f17ca062c2408375183613fc1ab84e913e501ce01882af095612b416f829b050618ac31a807319a633548858cd919a2062c2408525185213fc2748af0855f0b7c14d8025063617fa039c08700e600c416f829b0dca04e48e3818b055e32346178ce519e22fdc67a82d906ae03cc048c4e9019e0242157c1390c5618dc1ba9039010e1b9416f829b04120a5c14e874d051603cc157852506221bc2157ccfd19d631fc5fd828f87a200f424080cf012e006c8a686b6851745546188be309022c1a0c8c007030e2f520c5c029004a18dc315863506da13d40a84187800e2f245eb8bc7177a0b6401e8481019e02c68728096806318cc315803100e644d40e681cb220e334c6448c9d199a30a482d85d30b763344345859f030e29b2039c0b1188e07443aa8073183502c60e681cb220e30a4039d05b027100c68018073016244d40c882af197e18dc315837506ee00c46468c2f06ae27a2018c377081218dc3158375015e0a3c07280310a46296c34c85d306ae325a047c52522aa0d5c649403186ee1eec4f089e508d2149434c85d308d603cc64b8d09232e083c2a684e12366050436b86d50f1a) (ReplayFast.packedGroup 6 0x174c722479b8c9e1e6a62ec5670b061f563ea877e98b708fc15e4c59847e0d4a62bc081050131567358d79054239f2629c2a51ac531460fd83c6989f130c8104c4d8d3a1c7a625c32902220d0212cc65504b131262f986932165311e3d0871b217d31162b38582988719347b44c418d42183a352c64706b6198435287aa987f09d41e34c3d806601bc86b86dc8df3191c19783410df20d6a5fbc38117ed126e1ff87ae844719bc110c221044618fa209c49b07a2167c2094c3b811612643614c3982be04fa61bc0e1055a028a1cdc2e307660e6a61acf15180d30ce025808295c717342e48ae295bb170c2e385bf15b930c62b38f20985f3c7c32f4c2d8ace1612614c6a10f4d309e3d18f16984b133427d4c239b8a371c2cd8da68dc3124421d86e1082130860198c1f8902025260ec52508d9306e22784471b8130661eb84d8982f1c1c35b4c15a1ae024a609c0430229304617480c4981f04140cc4c0d80ba477a605c2a1041e4342604c059005d301e2ba8c058cae18fa601c49f0b32103a600c0ff02a12ffe254842897d7128c5f54bfd86620e1c1a64bfb8ca619a239ac2b701c2028a191c3230e6913f625684fc97f315942c14bf786220f1a5fac23f06952fce094834c97e303e40cb4bef8c7216325f6c4ad0c012fae1ef842497cf176c30f4be58cca18b42c747d58d7a0cfa3e6c7d50f992966042808914b11f5629487d497c709341a844ff8cb213fa5f0c65906dd2f7e26684dc97bb0ffc26f4bdb86fe091c1a94bd98d0e156a5ebc6830cf52f56341856297a7133426d4bd186fe19ea5e7c331069d2f361bf834c979707bc2ae4bc98cb205141b74bc783ea0f025e2c659028a13e25e1c6790cee18525e0c08108bd2efe342831f078d2ef6346875a97571e843304b77825a1372539c5730ae200ba3d1c7a3075507ce0f980c494db039c0ff4a5b825e0d4252cc2f9054d2946123834a9497085414a4a27811602242ec4a1186220efa2ecc5670bb127a617483a28023017c3a590431f664124008818693cb022c24d86c293c7037c06249dfa0ee1d12370cc8100e1050602e84e90dc23d2c0a049dd807210d42078c8100dd275607f819692f702f405d85fe92af04140cb42059e7a3d6410249458c7e3d14017857104a5207e07c81ad032d1dae1eb84f10ed51ffe067803f090e025a3f0c3b3040d1f5e01580fb01fa02c42d5c5a50b5618fa3e9c5790c7d1f0607b84f102950f8e1f183e10c7d1eee04482d51f951ece1c3834a8f6303bc08a43b987760ee433d47af899a13623d6c33106951e9624986c28f3b00cc223848700de1e5e86b80948e631cc41d447959fe63f1a3c7c06501891e362b285848f130b5c8244783892a1b0a3c0c0e100a20ad4051477d8ab212e23bbc3cb08191dd607b81508ee7165c212476f830e0064207476d85e23cfa3b5c4a908451da619583788ecb121c04a47638ab2078a3abc13b1e921a223aac2f10bfd0aee05d839e85730aec15c867a8ea700b420347518d863f1a3a7c119046a00ba3a3c3010d111d0e1eb80b08e8341c4038473b89560f5c21247398c521c6239bc2f10c010b061e5840e857b0b0433c82bc8e5f0b2c807828c8e4b1d6425c472181be028a387c02902020d3412943bd8386067401a83bc8e17013c05347078d8a0452380c3dd07b618fa37fc1cf0d8515860368fb90ac11bf617883a08df31c8c38c46f58cfa19b2376c0cd007a0a9437640b9809e02e2379c14b06e719641b6436b86d618c41b946f1a07a103a047c05f011d0c6e02d831a8ddb021480846e580be3eba29ec2cd0a79118e06a84628dc7124c87446e1893240b236fc1c522791b7604291988daf0b4c82e46d5889e34ca038c05b00e101b602d806c80df016c0374097810a025a146c08905190636043818c881f01842074093810a024a237c08b08dd1036030840c88270184209441180c2104212ec05f04b9096e02f825a828301740a0413b80ba04ea09ec05d027904fe02e813e88db022c2364095810a025204cc08501311b463d286dc8d9f1ec438746358f3a18d2366c79d0ed11b1e3ce86f48d8b1e7436646c38f5a447a304c7ad0c111b063d687528d7f1ce439b46bd8e721c8235ac7770ea11abe3ca87808d571e543a7469d8f2a1df2314c7b30c511a6e39787828d331cbc3b646978e5e1d8a34ac72f0e811a4e3ba878e89971e3426546918f1a1daa347c78d0dd9185e3d786168d1b1ebc39d468b8f5e1bca314c7970c5114ce3b7853289971d94265401b8d36006a344c695003518d6348801a8c2f1a3400d46098d12006a1dec0d100b60ef22f8c05f18f91586079805d1fb909b6033826c884b01a4212414f80ca053a0a8c06502a1020e0318082829b01940a6414b80ca052a213c069084d10a60348428884701a421140ad88c202b22a8c3df1e8515060338f0e800f001c5ed453b800e2f6228fc00717a912be0038bd288eb001c5e64473800e2f2a238c007178d11ae0038bc488d3001c5e04465800e2ef2215c00717b902e60d980b8878b059c0f143bda1ba01b21bac06502da3efa18dc559089e475a157c0f7029301940a44291809e0282147c0f70206136a0c8c67f031319443324183859e035c1d382fc8273011c06e80a08173037c05040b180d210aa057c3c50cee0ef2056c0250c6e18ac0568fa90c2d))) (q (q (ReplayFast.packedGroup 6 0x142c2898ac8909b20cc283884c9c0b3b4476985591c093b462aa85531c01380e7018ed10aae3b52801c52d0a4e27d27ffc2490b21216642c852910790f9e1f3847a9ffb017480b4ffb83e20f0a7dac1231f693dee32b82670ade16ca313c4c30c4e3dea620c7a70966173c6204dc78216371a7fcc5b70b663fd625584229ef73dec26e4f4382462f72506ca0d0a5227da790c5cf185132d6593853112652eae7a1834296bf3c843d0862519691f5631187d496172c2c296852716012c2e5af852916152d8e09184de923b24742978baa923b2c2c298891c961f2d8c2948527161d2d8e5b1852d16092e1632b85770c7d27065b58527170926ae4d5852913813fc654c85271fdb14b45834b1186523e1254ccb110a522d92543cfed150e14a454c4fed8a4e14b45424b5b961214a45ad4feb9e2a136276cc44d089210f476c4fe98a0e2cf2450c8a10a6226d27f3c3e9185d3f9678f865c9fc3015c2034fdf8ae608dc2c74fdd8bb6319a7ecc6550c7d3f5e7d18c2c923f3f5c47d852d123d3f5e298852f161d3f2e48c852d0a5e23ca469cfcb150e14c44694fcb8a5a14bc4664919961214c448c4fc79f822c447e2c53112413f06296852f11f926b65c388998a5a2c6244ac895135614c444c48958a5a14bc44a489b935a14c444d4fbf80b23eee02a84dc87cf176c1f3469f8d3e197a7dbc6190b6a09cc22e4c2f985e31aa7dac1ed03812eae29389108e730ca43cc8baa8b43102c2e385070cc21e9c35785a08c97192c39c4faf8652192c3144fab863e0efa7d1cc4d06853e8686f861e9f3f195c1b847278e4e3c5a142c32105093e063218f809f3708ac7ccc329067d3e5e02880a09f270bcc15f4f8d850204e41634f818b7e197a7b9c3150c3d3da622c804d08b93d8612182be8e4f0ca4393461b85e2186a684cd0909ed3d5632a85ba9cb30e0472c4f4b8b7219827a1cf810cc53cfe322864714153cce2e485cd13413cb62e485cd11d53c3e1c78c268f9733643e54f0989a600ba77ad0e10cc139ee341855a9cef099c2da4cf58ad6190c67a43e787ce3e8239cc3290e723db26f5c5cf0cb90aae13f82ab04f92b7e73b8deb0aae39ea2dcc5b90f411b5626a863e89ff2b7c36a43ad89aa051c27f432386460eb2682cd0502f90c5e18b82c69de7102c2d04e5986220b1a72bc6bd0681331e6638f169ca3093c2c94dc7844e0d0a5c0c5c71701371612185949b8302040bb4d8788ae09ea3a0c0d50e811d3e122874e8f7707343dd431b81aa0c6a387c0f70e1d31de2df8c76992f035464b43c581a20f12370c0d50dc105060e981408faf12ac3eb453d81a614f23f0c0e70fc1025e01e809699cf017c6734ae38b7e2b8a3b2c0cf0ec9361617191b49ac71a0c30f479d819e1e721dec16107791b8e06c86e288db123c2364ce5807633925f9c37f17e534de2de8bf88dbb032436e4d3382422ff2697c0bb017a0a54016847a9a1f12b417580c49a1331941ba4d078c7616da614c6131852198a682c14f0eea05fa12ec20f04b9340e32486451769340632c8657084d2e762e585c50b9e2e72572cae70bca2ba256fccb91a5d1b5665c8d370daa34ea56ec5bd0b9617245724adb95be2b7456d4c158066305267fc4eb1f1933f603180dd0ed933ee7de813e99f315dc017446d879a11f4236421b84363d8260ac0c9182a01b2083c1070331334e3418cd28bfb084c13645fb8bf6030c2fe468d8886121c01f8491079633e4649868d0e8933e62218487007e033c2828bbd87e62ef425c4cf7840231bc0ff4c778c86159463b865e99eb331432f4c8d8b3e3232679c6b70d8e08c2678c6fb030d33be08584de99db074c274813a99d70be41d64ce5834e3392673c089041e185a672c0cb0129338e31784da99c318e426e4097854a025a66fc7a70cc533760d780a08d6b0a1c78844558d6a115266dc6450cc133660348cb900d2018c68d8d21087a349266bc22b068631342c34cd585a6418a2b0c0330ac1334e2ee867a99a305740e281e8999f45c42394cc9815a147a663c7a10e363db2662c6290f3d003e3a490431e924124007813a998315bc2c74cbd8c7218b427d46b58d6a1ea22dcc71b068516d62dc862d0b6932ee0198ff0997332e4229843f1d4532e675084411d6d32de63b8662996b1c6c19f4cb38aca1602658c22b0b0d305e60b8094995f176c2c64cad8d4e3f3420649df93be02524eec3cb13b932ae39c833e9953440417f4ca780d20194612468d8d1a0fca652cd2102ba343a651c1551a1d3286650815b02c23612650cd8702ae366a64fcc9f1cae39442cc8e58993f327c779859b1de9327e2ce859f1e1132760348067193315bc2db4c978d5a1d2421d840d001201ba64ac1cb039a3dca649c3cb08621032648c9010a062462647c20b191b0b6c0c3474189721d043ae4c8b808e037404140278042009c0168c899e2a1372642cf470849320e255842498ff0bb48f24c7d817a02ec3014c7b87b211ea30ec4d307ce18fa0b6c16d02950976169825c8c33186433a861c98f343340de4c778f421dec2c04c758c861972639c4cd18e3196431f4c6f8d0e3d52636c4df099e101a635c5670b0131a61f785cd0b01319e2b7858c98cb196427a4c63866a04741a84c61805e3c5426d811b022e07fa201c5e50ad6175a1fdc3fb080600ba62fce311c76) (ReplayFast.packedGroup 6 0xc5411f828097eb0e145fa50f58b1a3f7c1fd4fff8bb6163a3d1c7a30cbd3e860888f84993b0b948da4a5b9f42185218bc339066e195c64e856f082e0fec7ff90da8137026c18b40658bb601941c382470b1e18ec52d4cbd828e32f272ec14709f643fc27c4321864209e2642c6770c3d2f0e0a383708dab436c36a494582860dc2186c27106e102fe18685f90c3101962ed8fdf00ca0e241218315198216542c782c70ae2014c05f802321dd1f262b787c58cae099c7fc47698ae20ff42c6455f850e1da21f3c38303ea31e2032c0650bb6358c2ed8fdf0bb601943e4861f0cde06d478a83e70b2a163426e863b0c5a046c4a243e78f9244a40dac5db0183101480d40658bb601947ee8cc107fa101411b87cb21dd0196800912500ca15cc11b825f066e0892032c3210bb60c7c18691250f8a415c0608683080a0ff45e1811b09ae3d1c64283e71cba06d42af802f00ca153432c84fa9cbb2f5c63c8c619f9200925e1c5db063e0c3489284db0c5e18e431e858f04de43d23e2c5950b1a09bc72e40c1a24a4004186832107fa101406084251786318408d8123010613fc3e290db225a00ba060c40507fa030486d912d01820ff420290ee9787180c5e14c61880a0ff48008321063e019c86d8c61225b15cc11b825f04493186202905703820ff463051278c721362892d125046e09242ed87cb224e163431c857109ba046c017512987fa43ba893c3fd224a1f2c11b824921dd449618683210bb616542c784050c7215cc1368f6f010609f2891c37106de098c1cf51218b5a18fa88fc38303ea070287cc659028a13ea86cc6850c3d40de32b85b6a023101487c4e5f8ae608ec2c74e5d8c7618b487a4e1f8bf20a6a55ac0bb040d28d651a8ab49c371d3414d82eb0c3111de23b80249c33196481b4d039a064362184c2c5058e0c2414d4d69824607bc0dc8d0d820e136a651cc0102f532861988c0688eb38b46bc82a31cd511ce6508d1319463432232c47508e611926b2c29f0751009e1fe8026948b359452b852914893596293852d1485314e72e8c531c31357663e8618999f333c72f8d690546387a667cccf053e0a946b24ccf9aba0a8470d447188ea00946678470a0030b7c14b4b51a1764042239cfad20020a842394765807e1d9259cc0ff02912bee59c8afb16a144761ec802ea23711e42b883d90b254466076813aa22f0c641634ccf9f5a333a88ac5d30519444e23d802487cb0f9423d511182960dc238ec71d067d0dde16a837697d706bc0d8817e872b2fac7a084f486ef0ddc1ca510f85e2180a87fc4a9084928d653c838f146931c61988c708de71bcc1b540bf9e8e00bc05f90fe9907320c30c510d8cae436c31f510b871e29d2883c03500dd2b261eb9102909b2b24426510586e2040c31f46d58cb21b5208cc58f0c7615c42b98351023200ba881c333066a00ba87cc38707fa43e286dc3372205019e03380bf21b5440e19c802ea1ff180c30c50f9825e43ca87bce890ab237b287ac39f06d943ce6318351066600ba878c65909aa0ce431f50ef9e2a00bc08d84daa1db05141b550eb82420d4a874c63d06d93c2e2598f0aa1cf0e3c41150e390c614dc42b50e181f603f431f50df817a081a86ec33906d9436e032839f06d543663218b4ca1ab07bc5ea50cb96ae141c57650c783ae158a862c4a908b9430e7f384de9957191c65550bd8c7a136285dc6550b6542e60a484faa15f159c63450ad965642ae2948b7ca15319145ab50a78c8e28ca852cc010375428e2df85c913a1270e4e28529136526c64d88529138542864e38529136d427e33f8bfa90c321842948846a13b02ec1d04b2596f214a4592509ba0ae137284cc1ef0ac5425e1eb842693af275c2e589a2a12b159c2eb509384fe30cc13c4bb18b822ec257dc46715f5424634385e117a1423e09b8db0a11b41b41a54ef38bca3bca845c97d0456275a327c64f1e31421e05e854ca10b21942858b3ca107140c288884e872b03bc1ca47d5814606f22c1c7d50b05420631c84cf1ff141fe32a863f19f315d467c502d8aee40b283dcb85005d41ce285886c99bf337c2c14fab8d0a3eaa655c22b1956130c1158329067e1c7c34e90210b0941be1f484dea0db08d4122802e882f195c1338575082e16da835c6591f1141a62698c06962f14a458b5067a18212e266fc69d19bd1ce63238738a0c70c8430c505f8cba3c7c62250318a522bca655c32919551b468188b948c9b0ca432686d0a0bb149c5be505b865241661158c5c826b01a409a50538e02101a828c4f909f612a42a4504d89d21b8280bc645202d412e05e854aa08f12b42a2503f8206053281cc2470b2140de269863e84a31b2c3a2412b825609441a8503580a606fa819c2f90c2140c62f28b8ca05f107422e502d84c216da815c20d0c6a1c2486850298ade164280fc657203d40962ed8cc0a047176c2ca501f883a16da390c1bb0e4206fa80ec04d04f530162b78c04a03709242ca50198652191c1ac50178ad617942d050159dfe38442ab8f04a023108c2da500f8c8e190c51547c999b21f163e2852d0f9140362528c7aa017140c4cd5009823613724c1c6470c8a260a802c52d13653b4609784de97df136433a8bee937f271c29b89be93573b444d5499f8b9e267a768c52d0a4e26a2564c5110a061434417484d909a)) (q (ReplayFast.packedGroup 6 0x357c14f8d66a45319d433c83bea44f14dc5ab48f18a5623c2912d22109b5488e7a9854aa44318bc31e836e978f1a1c1c18bc69b37021416582a11f4933368ce8ccc994b32946cd4fa186523e8290fc5df0b2548761fe84d8a43718bc7c850a5a14a05d290cc63b0c5a0db2730c5df04863302710c49303aa1b0a70ec06321dd0f0e1c183c295c72b8c73082a31c412b8e15282a11c391e9606c87a495bb0dfc7bf4adb95b62b8c56e8aea8a7f155c29f521787ae108a8fbc039088e47da17fc29d05fd485621d91f6826b0b9409a476f859a124421c859d1eae1d7482190890edd148625382e50a410b06248842f0581484e2208c029877072461d46fd874a1bf27dccfb9027544862d391209e6307247985199892a0b74824511581a2059c0374cfb85ae4452007c00f08190d5e1ab8cfb2331484601080828eef10bc3bb4fb99f7243ea907c6db0e5a1042906c4e90821482e06a913ea41312ac058520781ce1e3a901c48f079a11ba798c4931e6114860318520a403066c0cb51ff81120b548244c098e0230228fcc03723ef03540384f5781b6183425f425b9eae096a8fac6930ec147ce17883a28e5f182c39751f189b63dbc5f851ef924e472e2958b6c9563177418a91ca94e32ac4538838f145547b65128aaf071e29aa8f5c95112860e3c4a5472f81b61cba873d0e7103147a622b87aea1cf439c41545fd8bfa0a026cdcdf51a26057c6cd45a38aca168a615c0d118552f8686d8be0a3cf02c43a191e587c2136209fc15b027d478e42d8529107d47862488559086e12fa37bc3010ded30f60648c3ca3bf11f48b085d30eb64114237516188fa45828edc0d5089e12fc895806ea183430425d4c0d981a003c52ac0170819282e52a8a0b071e2a5a455c9f30a6222aa4f7d06d069d229e4f78531114d3bae2228eeaa3b313347ec51d784ce09fa7b3cf171ece3c428eac63d09b5474e1f487ae8abf41f42af415782ae362a683c6311a0d455e0cf81e2a16b1cb48ab4a11870228427b9c2670b6e18ec1b6478784160b64372464d8cee19e47b9433b805a00ac19d45d784ce0c5413c44c5847e42d2233c4c508ce19343c385d69caf31ac617877f0c46395a7f2c5cd0c8a295e7f28c6a9183230452b852f117d230629585271181474648b852f16c939462ef84051ca1473e16291cd81c202828e5c385047e0afa087c32d021e0d028e4c0e31865471e78f8d36a38b106427d413d81da04f2108c20b04220cfa830c64720c23e62640cc812271470e24891c19e6a44e24efc0cf227212044ef51bf83a24462894c0d5225146f62408740a37707ec5df47a38c8e1e8a8dcc5430ab546de2e18870a367327430a50e3a1c621b27c9c32b050e0df2141c38f1e220ea41418f92a35f159c8d7865ea363438401751af8f421e7c61783e9226146b61b8910518e6052a8d5c22b0b051d4e00f87528fe720f429887f2a353038c10046d58daa00ba64ec4ad19393bce2e28ef283cf155c0f350f9899a43e28d3c52911dd469688983d90049468e2668bc4a3432f4c8cfc05709b146762568754a3372f7c0a5519985b2096a874c62f21d1465e32a902d229a00ba8cac0c900e1455e0e380d922ad464e175829aa3230fbc2c04cf3807a0a946798096a31f0dfc1e34ca5994a059c0ad8db0a31b00cc049518b81e604ea8c4d0e10265461e1c181bca30b136c268814aa3070a8416582fca3030f742035101a2020bf26ccc1c71b3145fe2738516a2fb0f4424b840ea2f700cc0374d4b820605421bdc32f06f5252649c870d1291339e04480871a950b4e1698ce6a2f300b4015833b0e0122b6456852911513e9e04482cb053e3e9a8bbc2cb060545d60eb91738d0e158a8b8c6950d75194e329866a9c0b19fc2b1476381b21d8a701ce051c0534d607f814a99e3012469a47fb81c6081a0efc4a307be02c2008c011081e004c00c86e483bb0774553882b03b6236a0eec1dd1242076443641dd83be07743fd477d886e1df202fc05d00be0d72673cce719e1168e2df85a2a2db322c13b5169a00e18d42639118a2cf03dc0a64b5f82520d4a2c1cb5f0c42160a5afcb5f0cbd45961b6837104fe0e6418e878e9953034c6548070a2c7176c4855161891e12ea8afc07f08b9457602c8252a2b7042c5e951598bee16ca5f2c6510cd5199e1238667069619e433b8be48ccf18c431d86670cea163a8aac37f22a70c7c7d586190bf20e8a8a8c081205d453e123856f069619e42c7514d8aea107c2db514b825e2ff26bfcecb1d0235fc14982a11ce1115622a865ca2930dfc3d65147848e1eb286cc26704f1242e18f90d891e323c4294890aa28b135427d514380b244728a0c59f0b363a8a25ec0db097944fe02d914499271274649513d8922139c6495139892e0f4420651379c7e0d5c74543f58e7a0fd22b0c0c90ac11bc624f820b0de144d631d862d06e144ce1958628a2631c6c19586270c5144be197838f06b144b61ff8cae99c3177c670859298cf176c1ff8c66a1d7088414d4c978922325a0aac155225942d61c390eaa07b0dfc5df412b870e04aa7d8c6871f61025e06680969cbf177c72f416d81ee05b261ac02d186932560e18c9485131a1c85a408f8512023a007c05d001d104e2cf8413207a096a378c59f0de23232896c1c5223144a6223803900dd0c8e191870ca24b) (q (ReplayFast.packedGroup 6 0x3cce1c7837a86af07441ab49d79e66275a8cac38f1171463633b81889f7b18ec8914e759d1239d43058e909e5b0b6416a8e3099ab18c431b863d21d52496796892486f30dec1bc82ff1f7a33528c5c63b0c6218dc31e822105ce464c2d95183a2ae136a8bdc645167511562e78454a2af045c093802e87a7070c1e9439783aa0e5a605c2cd1815453624e920c827f071409f511781b24782882c0cd23053fee1c18ffa8b47190c2d14c2b838a30aa868c1fb02fd12f624a84bc81370e0c04d4f7788fa480a70dc45123f11dde24887769a07153c19044659fa21192678c16f19e1339e064917a99bb00cc8ca4cc582e21fea649c655229932362718c92970b196c681468b8bba1a2a3e6c08519cd1c3e26691a08b6f18ac31985fb0b6e12ac7af8755004904661c381188e07085470d46e586724412184c5dd0611168632285a088270b6c209431b82ce0c6a34dc01d0e1d1a2e1c091168bfb0cdc5c245d18bfa09fa29cc0df23f5103e06f8cdc87ab01547bb43d38196455a17fc1cb231508be150918c8023082c6468fd50d4e422438a87030d361cb437d868b0fc6167c16d849f044e09541608e990a7235d40298011085a103c208800907aa0f4c90a8d2105fe00c475b8c37053a181c2e88e67045e43443228cdb0656331229cc7cd04163234381872d2112167c16d849f019e1b9429c8eb68023082c64687030e5a167c1608e9921121c5437d868b05b6089c12a925b1d52495c2bd82ff01c249640088009053a08c217fce7904ee036c30582ff0061496e1e892588f9b167c2f18255081216d43e6525780a60f6420340118b3e323c381872d21120b6c24f82c11d32415c6ba8eb7019e495c21c8010a4b31bc421c8eb6a4af3ab429cc0a90eba181c21c84bb097e103c20884810a720f247548f411d690e5e16e83968cf70ebc1da867a85d70bac5254c4983aa312292ac12d023633e2102c2051a09494e0948bd29e4f17747935251871e49220b4c13702d1493e1c1924d863a07c41e3474388be1d0c22e524b824e100426e5249865e310a147c28f0295352e6a5877509b5491e1fc84d8a48b048c0bf5243895a17fa920c26706d5423e285908e9ec3177c1c083111ec13e063218c7707d23e043d091310f3d2eee5bf8185126d2ee67368d7b054239fa5dacbb5177617945dc4cbb810a016c0648cbaa47f195427d523d8de605225e8c68717a146ce8d9861ea1ef43dc7454fd98ade3f6291dc4fb01ee42e291ccde51b4a056c68a523785da09b2169c20f05a548d60188174a46707dc866522d865e1e628b8c03f07e645c404a4aefa43216ca0dcc1070371172e2e585c915dd433618e83c685e30bc49168f8b07064332918c4ad221d20c64188529105948be0e281e2a45b461c1cf43fb8c760ce419b83fb195d3d8e6af85791ec6007c0994ac980d22b22915c08d0542314a8a7c3e3084543d605d81fe814b037c05240ab8a2e1d9c3668fcd0dd6103405a80ab03c541ee1c78a80983b126460e4cada42a1244656501b837a013c0dd4f8980aa01440df4f1d84be41aa784c0fd1e112e762a1855c82fb051432c8267173a3c741b884fb0c6e18ec20f9051221a07ec03b817c93df04a426d863d099e13444f74ca18662328483d4f6994e6093490f4bb1870a09348794b9d8caa099c7c490ed028a18f431b863b09f213ec15d84a9083e031488682e300ee175c13b4b9b894e31ea56dcadb173a2e942e685c717352e965ce8ba50af62e745d84cbd899a133c3e24cb7a1ea3f7c53983fb20350c6634285dd0632187a62ec38521e52f162c885950c7619e41a847db86fe452402a8f7e824b0cc4092834e8abf0e240dd43218642191432186470c821f6c5b28b3b142a2dd42af8863028a099c78e8bc509f641ac1b58543083e436c03b85d702fa361413b455fa29e190c5ba8647142a191459d855f17c7107473b455f8abe2db43228b3b0c422b542e691d3196d05a633181690d461ea22ebc055009605ea2afc647142a190c7bd8b74867f0cc483543218c8a190c32386230c821f6c59d8a1516ea0c844e38be316f6175c8128fdd044e01641338e61046e45344b4802f21b6051c19f836f0e320e342af8a5e8baf271c5b6864316ea191c50a864516761f6c3208267229a175c2e68ad5083a40b42db8f69197a00ba2ebc64316ea191c50a862320b225a462e82270bad453e3218b750c8e2854133864516761f6c320851315aa107426691a1184a051c8cb4be396fa190c5ba8647142a099c3228b3b0c822f8c2db8f730c7246746324be38c862dd43238a1504ce19043228b3b229a2f8c3ed914f0c7a468486d514f8c8a2cec3218b75083a2b543238a1520d6218c2898eb697c7190c5ba8645167619042e485cf16da2b54308c41d19310c863218b750c8e2854198861106422df42e4914f16d90c86321832116e918463218b750c222df4190c5f70bf2191c50a864516761f6c320833104ce0dc48a681470f1e41b41904bc9870a2f8a308c6050c8e2854198864316ea191459d87db12f62f243088ad50c8a2cec3218b750c8e28543ed8641083a099c1b685b70eda18e427a461190c6144c3218b750c8e28542f186630f4e1a8430882f3085a099c8494bc9866205148358bc90b5e1db427b4d6b870a08fc3d64d6783f215726afc02b004204ca571cae31ad6) (ReplayFast.packedGroup 6 0x3282604c06318113c0603191429de7018c8864a7380c629ca0c7c063031d3bae0318fea9daf018c8cb4c9d80c6327265bc063196d046603181189dab018c88e4ecf80c643ba766c06322053b2603190109d8f018c8794e6f80c6436a725c06320d933a60318ce8986b018c61a4e1980c646d2608c063182136160318d8493c7018c4f141f380c607ca3a7c0630e9d1db6031876c861f018c1874e1580c63ca2062c063018900be031802e9c27018c78a4e0d844e3112299c32f1e660e3c3528c95075603cc0d0818d012214ca704c5310a562ae2478c063211920d641a88f09bd71a0c30a4c41988237aa6f3c0f7029515ae2b58ef29bbf07d48b94dd187960fca0b4c50b02d1373e7d78dbf8216130c26d4dbda3aa0d326dbc687070641921a8cc8306a134060978d009b3b04bc8ea87b283d747541a841e583d602a40f24ce399c63c626b2c5e52065356e248840c9a031ecc641c63d09b9316611f87b298a73b5c725859d1d99311e1c78d651e2130362f190328f9731646df40698bbe0ffc6e240638f9601a4031845c97e707240f14befa26e36c25dcc4e71c7d2e762748dce971331646de4adf8aca16f42c049e180ae40d24dfc12923aa2fca174c2e919a91cee60092348dab0ffc5f786648da33b5c76785d31cdd008e015802317fa1d3c3d645a989021b7214fc2e7057d01de1308077053e018c78a8c4688eb26fc4e5436f9c261564780429f853e1b5422b804d07ae425c21280bd010605bc5e9429f88ae0f5c138836f04e616a436a8541212e43fc212873b1906030c13684cd1ee213e41d1865117a605cc5ce87530272397c14f896f08ea2ee43688bb51712171c574429f815e380c56f91eb2456314c14f8d5a8dab16a402683d700c6098478a91828b53115c139804d07ae020c05e8f51084a108c2d785a904c21b544f08bd28dab00348d2436f88ae01341b7808308ae0f5c133909721fe468a1b7c3d708ae34040268063017a436c212842306de09a42d48f950da910ce2198eea80273b94777842f1dfd003e6068013001d36660438ffc9b2b12941f24cd9a41e04ea392c5570e4917ce61391f50be5333624f84108be71254168860b0be5329e2ee8d628dab386436a4c5998b213a42728ec698b33b242738ed4988f455c26e4c3b8076068c60f4c27892a182c25f4be181ce0ecc1924a3f9c2a38242cf8de690a7333401241f98a5a3f12074c1f901d12086289850710a51cbe51f85131041083e107872e9777057c7dc4b5d96ba072c0e281d11ba12d765ae81c3039a36725aecd991b29055e0ab8d1695a30e1462c4acd84363eb41b646ff810e1bfa55ec4e505fd1c9624780d918761c9246dc8db11912a1629b8ace94f3311c32e49c5938a38342a9901493c3018c02491b0938b155480a48e5957a14c4472499395b63ada490c39d1d1101b601a80d102c201b241ac4e1109a2b5c282883480233ae47148ead1d42004471f491b8cea426248ac63d099e134483687b291e3213442a8acd0a1e2d0a450c4e309ca36da3efc6310c7616ca38cc5c10aca464237cc52912290dee26c84df1782134409940d7862a035a0bec52b1389035e33b8be680cf035c033918c81af019c1c0838901ae234a07dc4cd09b243e437c91a281af0dec07d832b22b61f7c29780d711423e0a06bd15b06f603ec38c87df0a5e336414e84e101ae019c2e388f10a262874436817d171923c68ad837b01f61f7c2978f87114314ac19047df80ce0e2449080670712149c8e8471987123f0438c40d78e1a1af43d580d71e2d1c6638c806707121f7c295849b11c51f7e38c806709362b4238cc067071224641bd80fb0656456c03383890e323e0c47883208e3316fc38c8733923614ac5ae47198e32238c2958ad08e33133432a87df0f5e2f4c1fc8401083a40b427d80f7005d1be61eb90fe8db313345e990f91832455a1bdc06707120e1444a43798a5a23d207dc3891182019e8ad8067132627841c7832f03220e241c280fb11420d0438c907d17760dea07dc0671326278407d84e107120e1414e893701af191c1c7832f0df20d047c187190e361c8c83e873320320dec1d583a9059a3254079815d01ae04ec1bc86d90b8640ea4f0c3890309019e03383891171186e1cf82e30c351f9e3f3852b101924de49b88a2830b297c29588c880cf061432c8389070a0e04033870f17a6357c09990db01ee448a0c2c389070a0e0433981450cb21c3c5e987af194e3ef48788c730266061486d499387020e24466c99311a214a446649938a5614c4542418587ae43e207dc0fb030a051433b856303f2156c2a1838100ce1c3c3d790f907ae0314452d0db17c106161c483850702064433b839d0ac606540c2899313c214ac4524993932629e41948647232906160eb818511720e3c6138bbb1bbd22e650a852b117146568ad8f84830b376474588db030a2a7a7edc233048200ba46dd19511b52f8632c8fdb17c1301633b856281f703ec33b8c05234247862958a5ea3432f4c085832b0a9e14ac0c48b7f06423e12602c0fb070a24de29589c681f70e241c280fb114523b60ff856281f70e2433b8673070a232419584cd0e1e2f4c0858133068203dc07d86bd0f5646846128189126e3c5c3318f851172190c496841d180a23b42e68926a34319043288661126d46368c68389123d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc40a580f706992a767e585cd049515d631c85750f53172c26d474f8d0603145f486188b9704c488143ad9f5e136a093d19f09b5008e093802322190cf602c901c8047008c0938267083a2f8c3d485f922be031203dc26720d643b403d83ad0fbd049e01185cb067a2a740938a5d08b7099c32b874e867b0cf454e845b024e32f45a5c4db09b2357c7f04127953a099c32b8945024d116e1338cbd09b613647b4845a95df144c567482f905e17344274ac3862a329a54ec02304ce1ea47f886830a9a156a537c1f317a91ea62fb841b0b69172e1338657063e0c6486c91d7009629bc03d87a9239240f4129407b863e475c86c804b04ce195c4a285cb00f633e41cc9159018929be02582670cae105c04090650f52094a3a7c3310e9d29764d285cd139d1a8e133865706621a8c1b649d793ae2d14288885693af140c839487f8a1a17347f447a980520cdc888474f86da0aec86990928d4702fc1cf45cb84ce195c1b68f730fbe12ac2fc80c5050a01ec8eb43ad8bf20e7a011ce77004616fc2e4865b1a620a3e2948b7082d70fe401740238046099c64983ad21b5008e73b85bf0b92008c32d816b20f624aa0b5c0231cee05ac8a590a282d739dc2e480230b7e42a45a5828f10ee142c0b58a6e851f39dc2e480230b7e196c56d900501020a3c495865b0a6234c2147c1ef248905ae0b58cda82ff3224062417d8a163c6c0b5c7a10f3e1c6c8a1402382fe05ac01182670cae39dc2e4817d06620a3c1b8417f82d6401473b865b0b9605fc4f789d68b97099c32b894515de275c198812506da33e483e416b804639dc2e485cb004639dc2e490a902d6142c08885c91f0e14ac52e416b82d639dc2e483ab004505ae0b59005004639dc2e485cd02fe2b0a0b5c0231cee17240b585cb8a562cda0b5ce770b92401401185cb02d6142c1d5416b9cee172480280230b9605ac2958a9c82d7008c73b85c92152173466d87a90f561a8c35f83ab022207640b543ab8a56217a0b5cf4b1dea0eac0b5822d04560b3c65445cb84ce195c4a28aef024f32f426d84d9024e33e422dc7c507ae40da011c0231cee172480289351cee173432d874f0b95008e73b80230b922d5a011d0051cee172422d8023124a1fe478d87a10f3e1c6c43f8c05113d21fe2e487f90a1619148a188c6804739dc2e4802313b239dc2e491570a1621fa8abc6450b92336c3d0879f0e3629dc8a1cf871b7e450a805c16d09b5116e22d90051cee1724577892488b7401422d900aa28742fc2be9132a26f12b417280c4a2473f8c8894b7788022dda82ec6391ed2136a802ce770b9241745ca49c9a00a272288ec52d15f144361338c9321b71c3c20387ae96cf196c86d8b66a20704740174b698a562da283dc531162924360fe831d015d23ce486852911e505fe32b8267128a07ec20b907b010218e4319827d07aa05fa650c65704ce25140928ca0953723542958a9aa1df1fd46b3c52b10b52bbe20b82670cae02044a291d704fa3ee45778325210e359a577c65715dd3016133865706620dc487782bb03fe052c07b8c051efd2bbe17182e515dd251619c8944a1b714a458a474f870607d434383c107321d3c1e34f47966214a457a4e7796da2ff62948b188e9f0c74062841b1f621db473b445b83de099c32b8417010205fc08f8e6f21b60db2011c6571a660e1c1988bfd00461eb4133874f06e2324c0a543ad84ce324c32b901f083a2f8c319863b0aee48648ce8755075a3d1c03c827d1812116a83dc08123ae0c2c133907aa1e714b458a50ef84ce0dac32b90dd1ee610740a550db8102434c8eb508da11a407a866c52716cd42367b48bd2a0cb0cc456e906520ff03dc1b8507b8cae16cc83d9036a0fb3f8c81b83e30f8941ee20d85fea0db1b94888501f84ce407a092c245024941967259148958307f486648e9958214c4474504d989e18a281dc2270f653e063c982009d2b0dfc7d54e89958e14a456a4e59862245b472c4c518d0e07d41e14ae18d0e314251bc03102fd172e57085cb15d927ae74489eb1d1241ec51b4e8994820e3c4f8429984420a62704c531156d237670488dc9b5315947c048338a5e20ca655c5671955368e56188ea9b17133478a48e39c26136a46ec8e10a522372125c24b0a6214bc55d424b91c614b446e4239870a13741a884d1099e092c11c802e86270c1c18980c485df02ec177808304f52b0e2988ac294f736ac68b8e8d1d12362c74280352099232e465853114f535c605e81fe837f136c26881be9a7f34fc6d182a31b5135be81d8d71090211f46b74d719d2a121c6b8503b9ae63a9c2428e96837f06640df4ffd89b6137c26884cf03323ff24d1c9a31012142c4cd4ad395a614a4561462787d2189c39c50358a162ada808ccef0e193f0609784db1b3a137c2678fc0a01732f47b74ffd93c2101a4ced00b133905ee0a8817a9fd709847fc4fc584fa3f1413c4fdb84fa09e40268fc581ca020a7e0c059080d32f631c8cbc9f7b04bc48a84da831f0c740c74c8983fa158a031c0631911343e0318d0e8db3018c36c43d580c60f5248ac06312293ee60318fda9f5f018c8ab48a580c622927b4c06324a93ca603191b2850b018c14249ef80c627ba5d8c06317610fee03183fa98bb018c62e4f1780c63da2784c0631e1133e60318cf89e2b018c83f4ca180c6) (ReplayFast.packedGroup 6 0x954283851306b2241c3fc87c507fa10142b78999022e3ebc19e82611dae42ec21085ff05ca09e21accb4710e23dc45b4892484ab001c49f85cf07f617344ba80230f92227c31690a70cc21e8438d8a331292042c5e9896304aa26c44c8893884ab19843cf872306521c9c11390291fb609541ae8359026e439a316c91b1ede1da4268862c804715bc1238023198210141fe86791d8e3b342e58261044a3c8c5a88296913f0fec44f80070b9a173c1fd893f12ea15bc85389ef0f8a10141fe8999021619843d089b30e3625224ccc4db17a626824a4ccc7129226c44c8c99915ee26424d0c62f1fd6384a4b1c9a114a6258c57b8b4e92eb2e84510897514d22bdc556493f8f92377c1fd85cf127e144c3e482890ff3211429887f8913f173c003889e927f173c1fd85cd174e2f6c1fd87c913fe17342e78ba7000e24fc4ec81f50706331c393810b044e07048149057017603841d18c50927f173c1fd87c913fe0e0c0fa8007214e28b449f898513ce3e1c330810b0f4206ec3948b1293ff32dc5ed83fb0b9e1f240038289113f26cc44f89350c8e14c47d08844936727fc29888b4913f26cc298889e996f173c1fd85cd174d3226764802297b7008c5ed8f8f178b0ff419985ca8f930fec2e787c917292ec629689fe96670e0c7b8812303da21fe0e0873b03750fee1fd8ac307f6398443f4b0399160a02573cfaf17a520be15f82e704f117e65b6853716910fee41790251fe217e412385db0ed2001c03286830c2a17dc1ce83fa953b001c298852b13e92466297891893ef1c9c44a47f38a2614343f949198a6227da2fcc82f0d0a176c00386150bf20e8c77a48f3822e0cf2417c8f310fe435448c80070a0e144c4178655099a2f4c52ed0db083e48ea48cc9190b9a001c507cb0313f327e42948a0e90ff23cc48c887f000e173459948f38b9a23cc2e691ca923324644df8007063e2b9c74a491994ba24646ef887f8a1a144c2e6887f1ee2219248cca5d0a26141c48c85cd000e2ec42988901153a1fd25d8caf5107e2a7632a87af21b646ec3399178923314342e6891894bb2a7452e4b11863e191c330879f0e4631441c6901904aa1c9c5888227021609ec018911e953b2a745d8864707062c440858ffc948f291c5304bb18b9a001c5124a9d8b9a2ec454e889b051223cc3238fa11acd2ec62e68007116322c429889f896a3030c5a84b33873a47b47454b03955e2e8c4bb8a6b15ef0a1c7b34ae7874602ec1329092957317dc21085b4952b0ff476749d1817a0c924d0ca7d0b9e2a52028c05100aa07024cfc56f19320f5c7fc49039cde31cc266830f14e51f2629685271572173c581451f8a3e170c4cf451f9342171c4e84023848e147a003c023135e001a18bcaf70a522cca177caf70a62240a003c007062e173c2e1802305de0ff43e48ae685df0c5c2e785c305de2b9a59bc53110810bbe65e84d8800f0c5c2e785c3000e008c177849b0f5e10141fe8abf1cde2cdc76785731fbe19c46394b378a62239a58ecaf90a522cda483caf90a62241a589c1811f252bfe2988b1c862f008c18b89af87fe1f1626c853b099e134419e473387fe2f0218bc007062e171c5764317862e001c147c28f16390c5e00380230ade0bbc18b8cbd243a1f1218bcf7b0cae099c64c84ab0eaa0c5c1b645b1862236da177c6590ade099c7bd901f1932324c2db842121e216c419e82ef0bfd0cf61248237005d0bbe1729029067a0bba316ccc11fbe092401745b18cb2099c64c84211ef61d5487645919c260eb22b0c02518c2119229dd1270b21147e2c88bc50ae215cc2e5430d861a296a084c5cb1761001e01180070d06176c30a8109061b12b42ad41098d06176c30a8a5b0bb603047ef8e1302121da42fb830c895f14ac2988afe87f7444c1c5c38b17ad0c362b791231de50426341831f17cd001e01185db000e3f7c65b801d07fe384c80480070046176c1ff8f2b196e00747ef8e13061a050c08484dc861b001c01183fb07fe0c32234cca521c611a2186c5db0b1a408c22f862d061911a66c08d391b9615846f14379a3f603846ae40ad815a330a135c6570bf209ac2d9430f8cb23972003c02300ca092c003802300ca171c1bc8732821303dc0998055021105067cb82c2821316542c7840514e501ee29b8b8c800f008c03285db0cae3f74812856f00b2001c03d884d0ed23fe413482710a76322203dc0590ade195c3b48ff91cde09a40178e131f5e065408440078046001c7ee902500b215bc32b85db0b6201ec3b484cd08f63bcc33791a50576187c04182671991001e7ee902500b215bc32b85970bb60d5418787691ff209a41388c89005e151c88490cf234a147c075800708460d94257814108d10c3e342856f0cae176c2d8830f0c3d227644e8531135d008e0118e769247248c2988b12804716fc0118b211fd314a45ba428597aa35c41428bd50c3243d43014aa991ce14c455f4a7f9552171c53f4b818b9a2e02523c52d148d0de629783789fc300740514fb587063ed277ac31f1de93dce18f86189ed305b41b54f1ba036028c8c34ef58d0a32141df4ca797aa329c73d45b18bee10842d84d3180a6070266dc5f70b61329e0fe83b30eda1862642c6791909272e29689ca9913384c7794c358802117c02484de980b18645f4d13b22412f8e0108c3496e3)) (q (ReplayFast.packedGroup 6 0x133c098802f1c96131a130c40107f23b342d68577046a098419182248b5b10041fc85cb11c5169e67c835c8afb2bdc799838f1e1e068444292490fc9131e13082251e4616ca250c6570662099c1b68fe3235a15dc2ba446781760e8c7fd435d84c209e413e822505be01fc19243239e4640046c385b482fb048c2af416b98b234046318333080205aa05fc4a1017e05f400385c913f102fe250817d0b9202fc4d642d9a106421208cc8c30a5e298205fc119000e02fc2d781231ee208e60f786b4817f0464250817d0b92001c05f8265029e21d48478b48817f12840be85c30b9202fc5b3420b870607b485241878e4604dc621835d04160b640c386fb0c2e15b4263862882fb02fc003871d0b4e173c3d483230e3a05f405f81190b5a048c7b884df1ede417420084c30c5e384c4e482610b66178c2be82390c3e19342818567161a119c5b0457d8e4e1ce42be8899170516b632d90f30b591ea608c817d1e860c8a38ec17d0b5e3dc408c817d000e16bc0f781230d6b352c6e0464d971e14b4591461fa23a2d022e7c1190b9e0c8a2d3cbb1143105f619180bf0232001c8538fbd0942187c40b85a7130a28843088a0902fa279a30fc119017e128432d80070c3e09948558b148c3f02fc30f88450a52217a30fc007029e02fc8478b1c8bef22d4497888b11b21ad446345af823226bc19185c923dd16b65c185bf1715169e0038a210b7e28a2250c9af02310cee1c0831115c10c8e05f862c84732e0c2818b46828336ac0af8d16818308e420083f9047e3b1a05fc119017e030400385dd062a193430c8323048208cc31d8c7d232605020dfc05509bd030605f83150bba193430c80c1067608fc55881bf2316316409c433b817e046432683150c3203042fb85dd0c3e19bc18c8ac3000e20bc12082331c26128419d8be904fe3bac1fc8e1c86770cec76744a19c261284132839d0b2e3e5c09c80630406412c13f814f0b5e169c2d690e108e6439c53d463b8be63b3a031ce13094204cc01783f900c5128625084da8be70fe477544a1a48e3eba1e1c6470c86287a191c279053f150415f41bf853e09ea060c3150bba0b1c16182331c3d02fe08c87f7017e176c89683ff018218e48048a72817f1fdc05f81190c7612843418e7b17aa0f0c61a8fbd03ae3ca405186790f52001c1ce81bf1052042c2df897714d6273c55791ed065e0c8c6b682a50e39128605f863b0f521fdc2f984a0905320a44bc44a1935a12842df88288be70e1c09785f287871a0c0fa8fb1063e0f0c91886188fef046405f8fc70d061fdc5f385db1bd6296c2558f6b18fa12b418f81ff0ab91fde7e380bf10de27bc3fb828490df02fc3d48801105216fc8f74829973e2ebc65589d29003223c29589688fef329c74a47a9800e28942df8a2a8e9f27dc1bc463b98fa418a0dacbf1069902fe08c81b5017e3fc2308cf7104c917ce26f9057037d173e09783871da20d342e3c40107f23b3228fcf7102463dbc0bdc4d102f512864af852d12dd099632a841d099a099222fca8f071e293205fc0bf14de17dc20d8fb6851f134c85c42558c7a0cd485c41b582320a3c0da8fc70d0639ec5ea89ef04aa02fc61a8f2903fe35c43a7867100fe117c22e84d7159216aa1bcc91906f10fee06d85f2875b128462441b5851e0464003837f0369099691d8bd2836b40f474a8265036a3e02132c31f0d0a0204919827f04ca0fec062428f8232319c147893686f322a429688ae851f0a3c00388ad124e223c6558932851f14c44af8a9d163232ac59342559cf6136c5e9854d19fe18bc31c8cda836b0c7c5ea80bf0c3207f4400412b8caa184208cc255023206d432d8adb0f9204641478255023206d432d8adb048e32242e781190b8e1fda08cc1b5023201947e04119836a04642ed8fdf048e3ffc31c85710f51046608c8255155216fc472411984aa06d41d683790a3e176c12381191ffe18ec095451f836a09541d68fc106f10eb60038ab1047e0c542a0827886f3171c2e681b504aa001c49185db0ed203041d68ecd1f1e0de429888b31252222446b8af711890de658d889f13f50a3e12a88711b4614c42e18abe836b3a2412a85cd0b8e0a3c28f89cd036a176c3b48fdf1d9e171c44e428f8b8e173c12a8379051d1fde12a8aff12550de612a87f710522b0c2e385cd00ca0de2414c7f700ca1fdc43c90d50b8e173412a8007143e21bc28988290b8e173486a886f0a26001c5888a1e90f31fdc43c85db0ed203047ef8ece913f256c5458af7149121e62e385cd04aa0de68668b8081af177418a80d71b8a090c1bc82c68fef095443c85db113e0eb606087690b8e144c7ef8e13075a2cdc3fb489f84aa21e444f85c704aa239c47a8529121d239e2ed80c11fbe384c3b483ad04aa191c7d08b36913f171c00388b30a6227ea43cc2550b9a171c491414182820afa438c8e70b8623aa414c5c70b9a09544b88b9914ca2bdc53f48018bee03123fcc21d1f891f2609780271b3a136c2688e1484ab095474447c597a6357c86d43fb8bee186212ac5cd0b9e0fec12a8e61174d1cbe7ed90288c5b0d6447c852912250d662988b2a84ab24fc3e483fb0b9e173400382550a0e144c1ac87c50c5a1cbc4108829100221e440b82870caa13345e9870f0f5e0e3c1ce811b07fa398c65f8221005d1f161fd85cd0b9e) (ReplayFast.packedGroup 6 0xffc1a840f18506131c3a387a88037191c32f87a10e363db483080410f3e1c8c194805f0f0a159c5138c2f045203c43cc810f0a6214ac1e786890036132c34a850707e51ea63f38647017e197c3d0877b06523e0c0858bd309be0fa463590ef17ba1ea429887ef9072141c41647a98fde141c3f54747898e144c28582830c8e02fc32d865f0f421c6c3a387a9093623723d4c0691346312c46f47478c8e02fc32f87a10e361dec3a387af17a60fa40858c6b1eda226a3a3c6470cbe1e8438d87a9185e0fa426f810b1eda1fda141cfbd100a217c14140f18082197c3d087850ace289c61782290f3203c41e7874718250a0e32380bf0cbe1eac35f87a10e521c6c3bd8283101b2034294880a85070e247cc8f6d044e042c26f83e918d6478c2ef82831037206c294881c8f47191c32f879f0e460cbc1c7835b02ba1e8a42fc4c70a26191c05f88050cbe1e7c39187a10e3620ac42f89eb0f46058c0ae8f6d06b60cbc4c6485f87fe2f7426c812d0c723bac11d921e9057131c2858647017e197c3d0871b0ef620ac5e987af02160fa47b68c6b139d20ae05f882b109f269c29489b89057191c19488271e8d201641584c70a2620140348a80900b201432380bf104e2aba402c329100920be5e9882982163e0a413c65f0f42159c6178c4f0f31208e7f387ae87270e4c3a84821825a046c539464da00628321e5c3cb0c99205e2fd8eb8900b0cbc4c5460f8f5e0fa463591ee88ff003401242e1a04231aa136c2e104d9100e2f2840308fe183a2f1c5e312e51fc6467853115051fb63f685310a5620ea3f6c7f10a521fb23fbc8970a5626e23f2c7c30a6214ac57847c3a34e23fa3d4c9bd1202312c4274769940e46ac49e45959b9e3db22a0c2bf058e15048b6438b8bb60e2a084c24302110d461c28c631e2e04c41a841098bbe1da472f8595080a04223d2d1e5084d1df60678c3a8e3b036c613422f819208ba29fc4930a7d17de06c85f683cf03640f346fb85c62f8207ac0f522d11ad614e8d7e8d4b123c8ef46a3819a366a34dc04d1c39193621d8cac8c93191c7d0462983921e9229fc1c90a7d189e08391f08c2f141c7f245f789221df20f3c1c903cd15ae324856a8bc7311c533456987d615a42c045bb8a522dea2d7c52910b915f62598f128aeb198c3d0871b0ef6159c3138c6a898f02fc75b43ab87d20ea2143ce9d1d4610bc758416b95a204c418883ab05ce05aa092c513050d008e011812509430e1411f8b5e88b70b1c162830705350eae5fa823f04ee322c0418c5b017633521d4cb0b18d626b21bec4c711ed05a61838278824b008c0b480231cc204943a98e89070a08fc6318bf51fb6187c8c583d702d609cc27f416b847e2c0c62d4125804604940b4d0bd17e904961f480231cc20e1411f8d6b017e05ac1328f3f0cbe1e843bd85ae804705a4011812482d304942b783ff20710496092837d207a05a456e831f23ae099c198865706e205b455c836d0732038c3c7437d82d21a8c092416993de05a21acc63d09a2133c725834e82d304948aa8168864716b426c42a79ea608040718c0504fd0a1e283882682d305a409281871f7a09863418bd50ab635c42a641878caa13345e9826514b905a67de8fc6824b27bc09286570662099c1b8845b09420492097c14b0aea41b2092c629030e173c09290a7017e098432e87a10e520c8c153810b025e24d44d983ab017e25fc5ab8a77176e05a4197828703420df2153c2a717990c8e2e78b950a5e3dd449a4261904213641308e88830f049485380bf0cbe1e843bd862906463a244108975030e04bc48a84dd07d231ac5db4187a14e02fc32f87a10e520d642fb4125830e0ea44df83310cae099c1b68371024a2f3c869816f04ed0496198865704ce0db47f18945024a32847258cf907c23e2c2dd43a9830e0c8c1d4445b86fe452434d83310cae099c1b8837f16e2452411a87db15ba3c243ed83310cae099c1b6906519f2107c632919d1ea90ea6198865704ce0dc422d837f16e2099c32b8c9320c90696198865704ce0dc40a390691c95061e4f7864d0646165c2be8e891e7e02fc35a8187034a28bc5128a5707de280a0d2c0bf0cba1e7c39181a514ea21ec5a9832f18860e345e38cb4834b0dfc05f865d0f421ca436781a520be089c7ae82a78c6e42420d2c687169221d44bb8a6b026e0cbc14386a506fa0e345e383bf124e0bcc0d282a6830f02fc79f865d0f561afc5078187145e20644a189ed14ae417c17c83e9044e0ea46758d0103b2236a0c3c0bf0cba1eac35f879f0e461e843c286170bc6295c82f8567144e0fa41f882271a021bec41587c3147a061c54b46fb95ee33ac46481d910451ad6283851310ad15f6191864d109a15f42e784db025e3f1a2becf3f017e1974507857d145e178e55987ab0d7e1e7c39185e30c2d15f605f905f044e36742be464da4a618a632a84cd17a61c3c26c811d2476107c2108629073a46945648f148c530dfc56488f08aeb00a42ba44c9848a015c1a94187865e48b426481868afb02fc46988c1123a198c3d0879f0e521c8c2be83788c3f172c7258352851f00ac20f828e84ab107c12a461792a2252c402925112c9178e17c910b0751173e1bf863d09a2170e26788f08b5f02fc8f78c6b1969131e295853116010c8e13084d909be18bc31c863d09a2))) (q (q (ReplayFast.packedGroup 6 0x44bc34f835b192a0b2c14686d70e12159407a91328213006c555801b151a08e40d4801b151a0304078925303d6042211cc01b0182253c05f91ab1361030600d8cb501e206d40608f7102ee03c2060c0c101e207640dac01b161506a62968aa2824b255c0da401b803603c4929801b0c8e02fc32f87a10e362f4c0858f6d21410426298852911a103067b880f08037042409280f1003606a40f580c102522f7446e85070fc906a60608109003603c409487c9065d0306084801b0c8e03c406081a883d707bc090838710fd030605f8129218603020d4c647017e04a41a890c309950496078801b024a04a4126412580360e1432380f1024a02fc09481eb0182089c61841258036191c07880bf03523f2c617812920dd046651390950bb20b5c8154109803604240788119017e191c09484df07d230bc26d84c3221203041268177024a191c32f87a11ece48b42ea8efa824b47842ba8124818347bc09481ef070e3f040e081bb01821cea092c8bb15ee220a08cc01b02321f247e34119817e042400d80f10252049411c84a102322bdc443896a8473191c32f87a10ace295c1f484dd1182130c9164125817e191c084801b024a0eac0d4c0f1098a006a092ca57024a417a00dc1a90472006c078853305a626747a1889485a7143428389ba835302fc0788109003608e416983930a9e191c32f87a10e363db40859061044e0ca43d586bf02a6136c1c48bdd098633d431688dd05de141c3448ceb03520be2177cbdd11ba141c73082ee8727191c32f87a10e363db4085832f83f22f74197850d0a0e2bca197cab70a062aea169c109003603c40bb80bf0c8e197c3d0871b1eda418402083290f3e1c8c3948f6f0986291467a87991e663c44897856d01de0b4a17cc6470cbe1e7c391832900be1eac35f87a70d421e843678a5919d640cc17c8f1301b217a42f383930d3d035e73080d68473006c0788239065e14ce0bb8936865f26ac11cc01b0af6191c08480bf0cbe1eac35f87a10e5203c40a9832f0a9e05dc11c85310a5614cc5214239847223f42bac529117d0e2626d86391ffd0cbe7e3801b021202fc07881530af6066c5228239a0c2191c32f87a10e363db402083290f3e1c8c3948af7071e3ccc7b3835b01e6083411886f70229006e05f80f1071215d411c91ef017e03c41c485750472191c32f87a10ef61e7c0a9801b098e0cbc2d742398c8e048c11c84df1d120fa42838c2f169115d605f81530aea0d463238350871315f4507857d071203c48f781d9824608e40ec457d8c8e02fc32f87a10e36159c2be90a0871302fc1c489ac8b5f2244295898e8afb3db46df87388aeb132c00d8894899732442988b090a062bd21d5ca4715ee25621c4c57513550d4605f865f0f421dec1d58b62821304243f880f102120d4439980bf1196141c75b435186a20424078812909be191c1f480bf071105ee0bd84da86a304241a844c78ace41342c04351817e191c1a8810b09be0fa41c4cc2f15350d46323865f0f421c6c7b688930a56265a126c24d06a22f2401384051d99042654380f1021205de0bb82838cee4262084c0f113de02fc0788a87024608e40ec82830212141c74441098c8e048c32e87a10ef6042426f41d983de0e240e0809d18da3dba0bbc1ef1ede048c0e081bb09be300420281771c26397c0184125844e0fa468040f181e204942d78842824b0494263851301e22ba43d783e904ca126c5d78c7717450496263850b16a603c609280f1102614a440a4125824a131c28980f10996076424d88a689970494263851301e202fc0ec89f10f5e0fa4132900f185e22c20ecc50b1155049626380f10a16144c0ec8125093627c20ecc4c71f7a02fc07881d917a6042c3d783e9144a0f3e72b898883b3142c092c9f30a522812078c1d90fda0f3c0ec80f10c8e131c05f87c9024a197c3d087a70e361a84265860f17a6042c0328f6d101e1ff4405857d1011183e4188507107214a442544cb8f922f740858f6d101904963e48647100e0ca42658825105e0492265c82917b90f3e0ec87ed03b2131c7de80bf23c6006c40641d98c8e131c05f8513079e132c3d1865f0f421c6c0ec8bd30936042c7b688dd09363ef44c641d9898e03c42858513079e132c05f86470cbe1eac35f87a10e3607644a9860f1c12237a307cfbd133601947b68acb02c633aa0ecc4c701e2142c1e784cb017e191c32f87ab0d7e1e8438d8bdd07fe042c26c8f6d0c7232bc30786890f8607642988ceb15f11a264b0852b1109183e7de884e89970f3c26385130a1602fc265849b1501132e3238a7d17ba042c548865f0f421c6c7b689951f7a14ac46743cf8c8e02fc32f87a10ef620ac7de860f098e20ac7de850b0fc90a0e4ca894d20b62a4a084c3e918d62aba078c0f102120f3c1418531107e0f3c32380bf104e0cbc295881c85070f3c1418647017e1fd4413832f0fd10f3e263851301e202fc26587a30d120f3c52046898c8e02fc32f87a10ef61a2429886950f5e0fa46358b188d2b1a2426580bf098e1e8c285852b149d1a2632380bf0996197c3d0877b098e1e8c28582830c1e22f2265c4c70a2603c414184cb079e232a265c0bf0c8e0a0c263850b0996197c3d0877b0a621a243d783e918d62a22344c4c70a16191c05f8a93104e0cbc51c44cb919e208c46a43cf849a) (ReplayFast.packedGroup 6 0x3a420b5cdbd023a04c40b584d903421a54203423980360e747448861146a3a2c2848afb1d0d06865e28a5082d718f42e1415782ae2182092c12517ea18dc11f863d0c6205ac892833315a2023c10181310b96068479d86690cea150418391cd05360b120d0c333086a08f43188254824b023c09286f506a50496047839d053208d4123824506a200ac11c83ab04e202f44bd8477029204940d087df054d06864bd80bd04060d4c3358651209610a41ce833f11b627ac5388511147e06846ee42a7873a006c79d8d8b06b62fbc15343538036247a19fce8f067e3a3211cc299046a09141a8802b046a0914709808f073a080c1a98ca521ce08e42fc86510996151c87184a086a700ac0a44299811e0e7410183530696318c31e86370c620ccc30f82990472173c1d58c8b01ca02f44bd84d907ae152485c85af13d647ac66785091415173e1578ca48473439c1ce84cb09b20f5c11c90b90a8e173a2fcc01b1101173e8718ed28b5f39d417c8e8c8a67030c4e8416b8756322c07280bb02d5144653885c123d908f6015814d06b6329411e8e88894308e476944358a663f1219fc33f05f10f3e1e78024885735bc1bfc8fb0a562c12047c08f06fe36f2107c547041d104e7b480ae879f17ec00682750855083e1768eb4811f083c11a808f06fe173c08e92470c3d0eee1dd918682b734946fc815b1b650cfe19f838d0b7a17e21c6cb750a6e2d3219fcb8d0b7a2e1a176cb9716fe14dc5ac424d8a161444579420f9eba023c0d2c5c72179023e04786370cde10d41bf8f5d069a09d47a7918e82d743ac15e408f886a05ac270837f074a0934176835522922b743ed83310cb209d41388f4f015e16bc19f8371071a322c0418147228e35ac11a80bd018e23c46048293034a1cdc1f1861d15b61a7c04783cf1ce2394c77b8e810d6a083a047c4130eee10bc3a284a115d21f8c7398e5b1d06360c0478c0a8827393476f84131dcd1a7e7818e551df2104c776424da07a10d41bf8f4f0afa09341a942ed85da26fc21a827500960dfc2be869e8d9f1e4c057469f815e1e4c04142ed886a0dfc1a98f4f0d3e09e405782ed07451a7e21a837f06a6012407289bf0105055e0ab8daa8d131ebc38090da8bd346e406244c98bf6132221ac68902d60dfc2668435046a091460c8350886b05ac266868906fe3d7421a84d88993128475f443589922b221dfc5e9077e10d42238ec48bd33b0c694843b1d8115f68e4857c8bcf05e464545d39b92306c688416b9f7a05aa299c26d050112d65758ac5096a2b5a232d109004a3f443c98f96877f34ac2178d2c82d70dfc2e784db023a05ac016833311e105ae4df837f02d60eac18e80e3015e01d405d835107460dfc4df816b07560c7407183c70b9e0e4c2d784d907fa0d6c337903d06622f8c4c942fb89920f641a842a7916e14bc50d423d8a8e08e48718efc8473179c43484b3107905ae1bf816b054e08f47ae83530c6e2f4411c8bc5077e17820f5c1eb126108e611c823d847a0bec18f846504fd11ae2e98d1488cb3a5411a837f22a648da17dc23d054e1a1c0b5837f15ba1f6c198811d05f617a426b8533080e3a5418f83dd08ca18fc1b3827e847b0dfc2f48059047a05ac15385e900b20dfc11a839306a202842f083d917a200948ba8465076611aa299c3fd1c290bee17d90b0854f0dfc1538f5d06660d4c09883510a661a561eb868989fe3a22299c239054f26fc299903d063e13147a985cf0c32136c3018347054d17a62e784d88a6726fc3448f3d06b6091c56d85331a7617a484b8cb88d13008c3cd891e86b70d6c41a423d847a0ff41a8416b937e05aa2f4c8350bf6128478345338bd20d6c29945e9906a12bc2a38f0486a33b341a845e7896212dc422435b909a0d6a2f1ce3f02be36922ecd20b227e03246b9459d8bb2166c2ce8ea48bb338e42cc8e448bab35dc71582a31cd1174e71c843b1c7916be1bf8681078d15f67a78352877f0c7c140424d8d0a0dfc13a824d077e3dfc8f986188aeb032c7e1456d9c2e35841518e308a673b9469d84471dfd132e41987ea898b02ec10044af95aa2a1456c44a195ca2bb2225c4a9242d0f3e77b8ee90ba639c20ecc1d9079e11442228d18879f34942238e9c875730cc041813106a50e4e3438ac0871321f45aa897d146204dc69f435b86b6143c280885486b721ac2848b4285f30be45ca43518b960d32197c4b116510be69138b7c85df152c169c0c307450a365da8816849b05cc61f4239a17a3d720f5c52b16f107667588d1f08963a5a0daca6d17a906a65398e6f18e505de578852b11dd048682b90870ab9042625788f481e31914681852b234d030632290310641017e6038cf91de5006e02f801b13fa14a4509405f80be006c07880c111723dc40bb405f81e227bc02f801b13f1017e05f801b00be2f4c3d7810b07d20f3a02fc0c1003603c405f810900be1e843bd8c6b07d2137c09188b88213076445c40f5844e160a060c01b0c99017e32f86450ed2260a00dc0f5036a017c00d80f1196a048406040f5803626c419480bf0c8e3e0c08581b500be03c465a80c197a605da02fc05f13de03c202fc0f102a6006c0608109136202fc83086470cbe1eac35f87a10e52178c32380bf0cbe1e84394879f0e460ca47c190610082017c8d582290f72251c1c78f331e22)) (q (ReplayFast.packedGroup 6 0x8e204ec36d05760d741c180650712177c15f82c7013a0d141fe8ecf071a0c9442684cd0cb22f4c11181b3078d0e3609181ed0c4e157a1c4c38306da0aec32d837d1b6e21341838bd3080a0ff408d81a90ce219bc88d8471249a020a1bec12303da28dc7da435d80460db41a982bb047243641ac435386da0aec144835d06a50d461a885030a1a2b3a1a8c35115b10db67f8836d00ca0df4192831d070f0dfc0cc8fe107cd0e1632b826720520e144cf437f83ea0e0c78d436d9f8e0aec1b6828906fd0e1632b82671ef60c2c64c84210bfd0dfe133872e86fb0aec86c836d1b6e3fc21b6c36d0576008c1ac8b8522c60426084862c86db0a247e3435d899a19640a2905086b32f4c38784cd1abe0c3c099435383f205da1a8c50716890d3e2a38eb51d423ab4690843b095d0d363f7851320690aee7f882bb0697377c00d4349862200321a3c5bb164d0d1690f882119c10cfe07282c6866b269425989b6864b0c4473085df18de446c2fd847e8577008c15d8261017e0c9449b88b902ee191c194882e864b24dc45c85310a52191c194882f064905de0bb850711b90c96470850711fd0aee7e3801b00460c9447e852b05120aea192c5290a62245a084c8dd064a0df4084901702ed0c9629885291882243c2f2891084971fcc1254313895a2f6215dc9f51352192441d4285a18e33aa123c23d052202ec14d423592be2a3c5908d65164d089638081319e8a1f4a097cf890e41023e1f6811880eb04942ad402380ea0cfc09780230662023c32a826706da3e7c7f181470262362a097c9ef00ea023c01186570662099c1b68f9f1fc604ba0eec27103ba020a092d0c50e85008e7de812500461ebc1238075099a136c6b58313046a0892123c24704c30ffc29d4023824a133403a83310046199c0c4866f024e31cc8c087ae804701d409292530cb2023c198802304c20aec142891e857717ec5da8adb1a161a22130c4cd228e0c943398c70824b01d4329833f02620cd411a8125011e008c19a8247067e04a403a8d6b044e0d1c48f826117520aec3bd8791176a2b6c1a24347975223741f7837e866b0cfc04780750f5a19dc0948023068e247a192c2470ae215cc2e58bce85f70dfc29886f8857716146168565175905ee05c8562823b00bc78480f709f1008e0118d6b00e9008e0118075228e19e47958023048e01d45e781290046091c03a8bcf00ae451c339867706621ecc047811d14e631cc1a54037806e4852011c02302f5077615d836c82f701d4198817b0cb6023c8a582fb0cb21334929828503ba136c08e8325066a23c43d783d90e0219c4337861b00490cd6339834d0ea60c1a192c07505f613340bd808f0662136c08e86590f5e0fe418988f104be19e433b861b06d9080e7f1802483bb494c8a58007011e080c0ee8e1085f727bc0478075229605ec130914b1f8d09162a3846882f7008c03a817b044a133426d8349046a047432c800706621ebc17d83cf181108962668331011e1eb43398c7309b20f74112857882f705ec1228235066a27bc03a914b1c26136c26c831304732374289860e82f7023c03a833102f6089612f822504f105ee03a833513de2f3c09887ad0cee023c11c8313109a3f140bd826305020c94843855a869b0474098802f0e0208e2112d00121a648641124335804601d41a68007044e452c19a91ee869b01d48a5808f06622f3c3d681290cee19cc385834b0cb231cc56688010f5e1c04667857921a6097c1b6434b9f8e0d1e2ad908711d90d16400862d2066233219ac3350cba417c3d0877b17f22eba19ac62119bd0c4e1fc85ca84f70c4c13d4333962e2daa191c4db17a618bc84041b5911a14ac4b3407593de01d2053c01b146901d603a80a7070e19e404781b506450c1e3d7835a836b06d46b141a1809a020a053c0a7011e0c8c7ac8156814f029c0d08075070a0fe42e385ad0aee08d4047834f06ba172a0d0c075034219dc33641a183420d2c03a8385014e0d141a4808f026204742d3823982623baa053c3231eb2029c0d0c08f02af0e740d040a79d12029c03a8349067d029e03a83230c9e023c053910902ae0ccc0bdc6771e9e158a0abc01b146a0e7411c8bd3069e05ec19a814d02ad08e618381290471029e03a83230c9e023c1a380a719060d3a053c385070e04c400d80a708550d1e19187af00ea023c327801b146a0e141ce83870aa227bc1df834706970d6426e43478f5e053c82a801b146a0e74098808312f634bc0728e7507110cfe1ac84da864701d433b866d06450cce8ea834e8647023c03a838706a50c1e1a2867323b204c408e8cf8858b3adc6fc815d1b65030e06183a0854f166c2cc8e468533298c553838f143909b605d80bd0c0101d67de807484ab0b94192423f871a2e32009c0131db208fc77184371db9004e00984331dc210e476d423f888610c4776423da39e0afa0f5c28104da09f20d2cf0d096901d603a81291b7905060a08e8a82d716f443e41259c260c8a03ac075024a08d4122816b069a17cc2e5416b8c7a0d1c26d412580ea06941a54075824a05ac2be83ab0aba02f4047909d00ea02ec11e8235048e09c41a88e1309b20bec1eb83dd047e158c3418e050aba292c74485ff0a9a006c0f58f55146a2e94368423d8696318c31e863109b22b2485c854c834317ec00d8a35176a) (q (ReplayFast.packedGroup 6 0x47ba0dfc25f00da06fc1178fc6837f06fc1118c7f04820e0c68681ba84830e940ca83bc844706fc1b3835f04be01b4111828100aa384c31f863b1ec5088e0df83b100da091412f84db020e384c4f084de837f02bc0df90e920160daa0dfc06d04820e041319229015e06fc12281b304460b0a122cf530e8506fe0df9224848306fc910825f078e0a02117c12d0c7507f6078891e837f02bc066c16d230901b6036917300da06fc0fe83b3212601b40fe80cd1e9e020c02684de819b01b40df81f50766097c14080cd04820bf20dfc06d0d0e158c036890d037e3d3c041801d029648920dfc06d0d0e28440df83b9063e17820dfc687142206fc1b582770296076e014801d04a506fe12f80cd8502094c8ae81be8197123421486011d46127c75f406d9ef20d6c0368383019603341918992819b0e641c1819b074a1a1418f8bbf249e39e406280cd1a42322c8e48d751c521a2c3768fad0596399a066c48d1cf21a1430283a5019a399c7938fac819b034c02d819b06aa022429e82cb22ee38fc389871118fe41dc3618db1045e072c6ba81af1bb1032e1ae8fab132501b67bc835b074a0d540368c8b1aea03341cc91a91bea032c12285970cae099c1a98e3f03b60a741888e79059a096a0edc3a506aa0a54733825d21121c548828e7904ea38a475b82a3000e076a122c35b2352264c18f82aa819b0d6c6458d7506ba264c302831f1cf20334122406d9ef20d6c0368993063e0a4c155c39512150a4e1ad8f5308520d3a122ce79074a0d5474580af059e13147a9922306063ad4388872b072e180c75c406d8cae099c1a9835d00da399c155829280db099c71f8d21074a0d542f890891faa1c5435384331bea01b46c783891bce2fc4099804f048910ce902820101be39e48828d74877b151c23990e31a4637dc6ed83bd1b2110ae87c84151f5d0eae32c83aa85cf177c1218f6105ce3962210c5911c2648721f3c68717f60bea1dfc3bf01f50f3e2b78f7b04ce40dc25583cf061617fa1e7c2670ade195c7bd85b70dca40dc25590d9067a0f5c2c6875524510f1e129915d1f750e1632b8384877f13342fe86d8875b18f419b8339024e136c31d813287570ce45e143a19abe109a0edc96d1006076c44643958cea19e41e3439396ee0d4c31d438f825a278426e43878d0e493c1c3438d8c7218f4836432f824e18ea191ccbd0cae0d4c1338323065e13641c49111005e0f5c683438b84ce195c00e80790802444413e863d1f750e2619c80f707110cbe00e81270c7a44420d2c1a517260cbc575423d844208f21c4c2671f3d0e167cf80f722210df619b8f1c86db134c017416984c605a21aec2670cae490486e814a85fb384c5a5425b84b60bf21a9c029066e097c8884345804602fc1a243478d0a3c9a1a2c345136e280c5268647235e2c9a1a2c52d068a272c5318a1d0c8e46bc5c843459bbe03d2192d1c718e90c86765859f1c910c3e2b285a0830b0c4462b40f5804602fc07a8185136d07e63a9915c830b14c405f88a301eb03d4078c0f1013a47ba084c10908b503c607888fd0a562c1a078c02301e10466196811881e324dc18780070a5a14a40c280f1196a0c8461740f187d207e419587af01e220a426f430f8036047608e8fc6857b099c144c08104f9061e18f86191cf6358c9189228823b0a2404e91ef030e001c8a4830f06220af408e90d9170a24dc32f87a10f3e32d40c2877b0656131a08ec6870cb21ebc3878bd307f204cc01480f7023a22942a1817e861f061c00383472356200215ec68707020c44508839305020c4409c8083057a007c8134187861e02740c391ef0b9218b20c3c289068a02741a381871e7e0c921a3c023126d0d16011809d201e24dc192c65f0f421e7c3bd91ef117232d419484c6861f02fc5618f73063e05f44008f2315c50c3690d86d4858f3d7c63084a91e5e152215dc2dd07590a1606c8f3084c30f343524255a11a184211ac1cb1b31080e29a89c483730fe434d417d814a45ca0bbcc4d196103a685a840c80fb01f4074409d81ae398415d80d7013a409486c82671ef609f4072825481af3fc413082bb01ae05dc0be809d017e080c1a283e903722e1432f87a10f4e1e1435586af0d4242b41638235050a0c9211acb5315d22ebc7858b2683730ff420284cd0cb20e5418781b8840705dc04e80bf04062e1432f87a10f4e1e1435090ad068e08d4142c4031fd1080e15d80d7013a1ebc5e9870f2212046c0dcc3fd040606a20bec1ef1ee2048c7b784d109be06e4090819902f9091e08f8d3082ef176c341830d0c290426027824681af3f1c04e80d70576008c05f8353170a197c3d586bf050a035c084802305760d4c05f8177170a197c3d386af06ba14c486588dd121215ac496435d91d214c4283890486a7126c18341099f8e027406b80bf0cc61eac35f8109050b0ffc26c8639243e164c33a88010c5a0a14466432595fa2c842b58ac68213008c15d8307170a042406bc0d7004602747ff8fc70c660e2a183c0fb06b10b1e163850b0a0e20da163caef10ad0a6e1c181ed078d0276130809c84470b9c66a829b00521bca095c2670255027604e831106da088c32d8ddf05760df4426830717a6101408d823914e619c42c7422386da088c1a9824a847310141fe81a8844702741b682bb00460a2418f838506b2) (ReplayFast.packedGroup 6 0x9d4569817509fa165c0f281e11d0a3a7c71c8e25038e123c06c878683cb33f4178417584b605d20f0c4a9178e15220bace9f1d46181c7524011823e01ac185831f07a2490c008840902ea09cc13a859d1c5a390c3788ebe82eb349c2cc8d2480230c7c185811f24861024035815303360e948be87490e961a3c7d981e502ea1564690855904e609d400841759a3e3acc13982751c7a323c713411f80d609141888d1d006300c47da406b848a07b40a9819b074a093c87d86ad0d1e082c0f2806b1d4e1564754406b82a607b412790fb0d5a1a3c1d2819b041607942a781e10386071c35490770d4e3f547e6811f062201ac89c84e10a8d01ae2a7806b04d605d41aa854b09523a141b28fad1c7217c4732426b89e23a7c035819b184215646be8beb1bc1082e0f682451be2082c13584ad031d09ae0f68dfa841707b4127820b1bde096e254818e8417054c87d86a71f9a07b41e892131bf105d63ba820a823f01ac0f68311063a05d408f825b01a2032406a80a31aa9096e0f6806b02ea09140a9819b063a43ec35386a91f9a41dc12d826b04ee06c40c7876d04da12a46f88293184237ca149cd5107a2484c6ab427784d6096c0a990fb0d5241dc353824503da066c188830b05260bc415182ab052e09da155cdd31842352214bc26d00b6072c4f282d7052e37a46108d4c854707b46f8429383da01ac0ba811f06220c74051426b82a643ec356868f03360e940f08c2b0386365c0a990fb0d5a1a3c0cd83a51856096c35490770d4e3f340f6806b02ea091418e81b1031e1db42548dad04d6351c6a183d124263512135c033012a12046d7425b82a643ec356868f0d5241dc3538fcd00d607b40ba824503360e945e38549095212b412d8b5d036209ac61581c71a8236e46108dba84d709b413581d11b3e09de6d08c211a7909ae6ff8dfd07a2484c703425b978e07b42a484ad095212340a990fb0d5a1a3c35490770d4e1b047e6806b02ea016c122819b074a078412d81b104da09ac6ff8dfd1c02353c4f283d122fa1204137c5ed08dd09b67058d590066307c707426b80b60b7465d89e51aa5096e18e81ed07060f040358175023e0c4412d425d8c0e12ea12dc0a30775093e06880d51be50916252818e84832f4c567423584464182117c2430139088e113809c8437138c2748dcc841f093c11d802e840f393c2728da683fb01840458497209107060df8657037e099c82e85b3206e12ac1358a6f1fe106fe1a2801a837708540118252830f08ac0c3418b84561e320c3c023130d05f620e86552475056e27684f31e8904be27784eb1e8904762438f350581041e247847d08c501ce06d80731f49035e360846c81a73fcc7e684e9093a295467640cb857204ba03cc26d040d01d645087ca80db10a421380bd2421018e6af81331cde41fa020c3391ec9009e0208027047e3e44020916300c601040368007079e035c03a91c922ea37e203ac02700da001c020806305ce0f3c06b8e4306aa09fc692874d1cd617c47ea86a7070e05f46bc8cdd00ea137c1d0828680eb162c8ba83b91bf1018e03680071ef201d2013c041004e26bc138827304ce035c0318db707cd009e02089af00823de4036800700ea0b9c1c380411ef2099c036800700ea0b9c10d802704c6035c13780790196176c6428bd680f3349402d8e6b074a0d5473e8de717e2034c1658db31bba072c11a818b1fee056a03ac35b1d6d01b6020806305ce0e1c1f380639ef20d6c1074027808226bc133825f0082009c03680d6804f010403182e7070e010403182e70436099c01384271ef201d418f826f02fa17ec5da8d271d7e38bc7528d7b1cda1104151895480eb010412f828100db092447140639ef20d6c10780071d6d010602086870a9e01b47bc842d1bbe0eb40318075047e0e140938187026603dc1b583990ac605fc1d9855b062612a403c8bb5000e390c73e8eb122820fea03cce7f1c8a3afc752876f1d6501d60208ddf1ef201d4138811d05f501d6020806d04ce1a1c03a406389b6137c31784d108020d4c031404180da010403c8107082e099c73783850369041e0368041036a041c188831f04e606ec1b585e10cf506ee69a816d19e200c48c341078376041c03680411ef208fc13c8227036a042c1c986410a8e2c3c003865f04823aea0c5ce7d0f9a31540c58d788377041c03680411ef201fc13c8227036a104c6f391350732031403c81331ea643841ca86411216151c48f80070cbe088c75d410780da010403c825f04c609c40dd863b00fe03147bc8f53072a041c1c08f8c820f41547d680f1020d06ee12f80790c7646a405741b580f2238c12f8055847e136a020c06d0082195c13391d706a60c4413e838b04a5010602081bf063e0c4411f84db00aa0ed47e385e11e49015618e831106d634d40b680f700aa0e0c09687d480ab3de448f813300aa0472020c041037e09bc12f831100da086c117831d06223de47ce811d020f151c17685d5036901060df826f063a0c447bc8041075e0ecc08381fc808306fc188821b04de0c7c0368f79085a063c2468040820f06ec0e08107213501061798547161e001c7478d251d7639ac7168d9303aa438c17c808905aa01049058165185106fe0df827e848316e423a42239e3e088a11fc62f0719088e11f82f9044634dc16c4223864a))))) (q (q (q (ReplayFast.packedGroup 6 0x138415580c701d234542f1807d000a379436d90070ab21a64375851b19a2001c37e40099c7e01c400180e91a2a00240b385e302ca37941b083751b1103a600186310c7a013407484fb07ae39bc3c940e980060d843c9400980e213841558e3d1a2a01f46f28559001236942788e39192e1a4428b400980fa379415580051e921ab487e400580fa37940e284e1055638f4063813f0dbe0d54002839d074a002203ec4e100060aac05e80bb13c6358467386a71fe601f46d282ff1baa255c0f8839e80fb000c1b08101029207dc84e407189c20aac71e80bd017638d40388d6100fa37940718e191a2a38cc1678e3f01d207340e88dd51b4a13c471c80ff19ce1a9c7e68d5b22720f24105cf411c7503fe0b2881f1b1103a668a8033010a0aac063913e80fb38d40eb80ff1a2a039402680af1c7e03fc68a80e51c660e9c16781c700e2358404284e100060aac71e855900fa054c0b1815d1b12369427882af1c7239bc03083c901d101f604285750f7e1ef403e87b481ff071c0388d61010a13841558e3d018e016c0198e3f0ab2059c00491150d4e1ab47f986c30d1e0e441e983c5187237540cd89d51b4901c671e80dd01c2037c68a8e331bca0e9c0e3831b1c7d00262ac816720f24452001c00300e23582001c0091a2a38fc0018e3d041638dc07f81530bc605943468d890f8238e207fc19f017a02ec07f8de51c3238cc0048d15055609aa105c19f017a02ec07f8de51c3238cc0048d150556082c135c2d51879082e0cf80bd000602ec07f8de51c32002468a8e3f1c7a321c0a985e302ca36246f380f709e613c4276870107aa09bc71c419f891238f207fc0091a2a00cc71f8003055638f488a86a920ee03fc71b82f9041503fe0048d151c7e00cc15591150d5241dc71e84870eca339414b400981ba038c6b08de50012066c0d3819f04d63622004c0dd1ac238f40048e37090e38fc0718de50ab2039471982ab018e1d9435d869701fe1302004c0091c7203947198003055638f405e8c8707ae115c87f842309d6390c2d5860d0c322b4a004c0dd1ac238fc0018e3d05b238dc00482f989020972004ce3d0922038c6f280dd1ac238fc15585f70eba1d6c821907719ca36241738009081a0bc627082ed89ce36940b78de685cf03746b080e30416379216cc0e31bca03746b082ab1c7a121c01f85f70eba1cf46e842858a5e12e2137ce331c2e00dc86b809684bb403471d420b818e339414b809483cb138489c411d892a0972001ce3d1c82000c03fc5531c7d000e72080031c7201c46b0807f1bca038c08e82d91c7504760718d15006638f424982ab0e8238f405e848705d901fe04280611c7a124c15580c7039201fc1429049023a34540728e3301ff1834721407f81fe38f424982ab03ca34540728e33059638c403f875d0eb6410c8229077041638ec1e88481227230742748dd51f523692105ce3d0416025c70b82152325082e243916b07b238da0f2ce3d09260aac063811d0eba078624484b8823b00cc155907103c103fe0308e3d09260aac0638e4501fe38cc07380e51bca345408e8e3b07a2120425c87250eba1d6c173904504dd047672280ff1c66039468a80e71bca01841558e3d04160474371875d0eb241c43b88ce70a7e054c91c816109c2079208ece3d09260aac06380bd0bd60474176cc7b1c6d0b9e155904320e233348a68ce709c236940a9816103c9082e68a80331bca021471e82ab0c521a9c0f040ff810a018471e84930556031c05e8c8705a2182c38e82850eba1d6c3ac8de520e241dc3618e210dfe038c01b81d31c6a375468a82d91b4a00cc6738e3b01fe082c0a98487029238dc1b483e51e8a3c02166c4e31c7d01c607080dd04fd00de68a80371c2d000e7208071000506568388cdc80e307b471e8493055601c43ae875b20e2411483b81951c66038407380e51ac2379468a803303c3445471f4195855638f464382cf05a20b2c71a8e451c620b346b08481012e385c10a81951c6e016466e8d1501c60b9c0f08de4832b11b43b28525033606546ea42e7817a0f5c22b802f084a3d442d290e0859b38c471e80dd1a2a390c70d90411c2d01c61558e3d018e12e42408d6101c20b9c71940039c7a390424980711ac2037407080df1c6601fc68a8de51c7a0aac063824300b61d743ac90710c52000c037407f85560b9c71e40719c7a390424982ab018e02140388da500ba074c16640719c7a390424982ab018e02f405d807f1bca038c9038d151c6600cc03886b105d71a5c173cf571c850b6668a80331c7a124c15591bc85ab0a7415282a11c2e292c718407f9c8207240428e3d09260aac063807f059b1b0c3ac84b9058312040f6407f83ae0aac02d8d1500fe15743e342ab9c7a38fc151c44d1c850a5e1368d888527069c3ca815484ef114c721426d8336067c135cbf11ba9096e0cb8dd4849f30f404b829d0542385c122c2eb1c61090e0b38e3e8417480404a41ed9ebe38ea0f2cde71b1107866728d8882eb379468a923902c20abc6c4411f9cde0dca044c24308b501d65b98529163d01b603a8b8880d710b40369097084e00ac0a685d2806302243c4401180220c44018401184b613fc008806b03da0c2c18f8d131be602045698df90c0e490c6fd401180d6004408f825b1a35047e008811f011607b418f808104e6) (ReplayFast.packedGroup 6 0x37c05c8d888033361413f40038006369404b80191c6e35840048de5017638fc2f181591a2a36247a78e43085a115c042839b1c69021671c84e701320174067808503a2031c7208c9d1c8a16748cc90431999031e71c80cf010a154c06385211c7612048e040c79c8a167430382ba817700246f28fc906d5000e001815300123794643814f047e402a001c0191c6e054c00080bb02920abc00e8d89000638fc0b28d1508ae020a001cd610012379405d80970132033c71c8061001237940a982af1b1200ec59c8dd5034605240758029073638d40e687bb1c620b7c00140bb89c2025c00c8e371ac200246f281530cb20eac05d8d890076031c0cd8e43000e03a46c287e1032203fc71c80e5087240b44ef80751c76129c2ce40ff8322150c72184ab083238fc7228e7b089a181c57540e99ac2006471b80970176031c0cd8d8900760eac2708153247a0cdc07283d7023e38fc02681651a29039672180011c7210e44ef8e3b1daa013468a86e10b3a038617284a70f1d037e06f8d14818f36241d58355001237940a9800103fe0e941d98e35247a065c19b8dd503460ddc8648e308177006471b8057012e35840048de5190e390c00380b7005a0f6c1ee83d907ae31c471d8e391eb6120421c8be50c762b1205bc0571f92047a04bce33003238dc6b080091bca054c0008c87004609fc0268e3f1c86424c13c860d08ae38e40308491012e36940ac8d8909ae02dc099802901f20ffc6ea83c703961a8c71882b119ed02de0048de5003238dc71f81591b12115c71c849100c2390c3068d61035a37540e586a31c6208540dc4097803238dc000815321260ffc0048de5003238dc13f800102a6424c22b8e39092238cc721860d04f2013404b8d61019e02dc10081ff0a9e0e947ab87610e2e45dc1828e31053a06ea05bcc8702a600246f280191c6e008c13f8001212609e40578bd3029600a40dc40b5819e430404a40af88ae01340b68f5b09ae34240ad81b8812f054c000842d212501c62278e3e80330064031c4451c8500666b0801900c63454243803f0012379404c91f70e821aa483b852f0ec9018e00c8d151c6635840ca84870d6e1d7436e8097097a0a741508e17048a391200ccd61090e00fc031804b1c2e390c2bf80711c66025c67986b700320fd2038c487007e00246f2809900e2121c06780091bca054c35b875d0eca12e40cd854f2351018e0048de51c86054c000808300c602646b082751c2e15fc243803f00e2121c06786b70eba0a143b24099892a124c7228c9d1c8101c639e83f680c7390c0118d61090e0fa40678e330c1a018c25d875b20ee1d940cd837a80c7124424781ed1c71002600480b4807b121c8b84009801236240b18e3e8013090c68a81530002321c02480f70046020c0998009007a05240a586530f5e0fe4721800704aa047c03a876d0b3900f66438153048634540008049010603dc00481d71c8200f426b8e3d1c8615742ab806318ca0aba031c14d0ca6001c5cb403d82a61ebc6f3400988ae001626c87af047e40fa001c085052a464c14e8e4501260b748724001800618c40048de50002358406e8d15007a066c002815302c205d46c48331009e018a002c0011ac2037468a805b01c238cc0028e41001237940e48e3d0aae124c00182ab018e43f435386ad0d621a3c34b8c0f03d21b8c6ea82f70dfd00f60008d6101c238cc0028e410012379471e855709260aac01e82eb0ddd00f60008d6100e2038471980dd000a39040048de5039238f42ab8003018e079c0f183a702a638d41b081748003001472080091bca38f42ab84930556031c042819f09721d6c3ac875f20ee1a3c05781e7012a000401e80330c52385c68a82751c660bd404c40af815e3624004826d1bc902be71e80051c8200246f2855709260aac063803b034e02bc71b80b720ce025205bce3d017a12040724009800602f405d89e301ce35847198009016e1adc05d80bd13c635840718d151c7a1ffc2d48e3701cb31ec71d40b7816e362405d80bd13c635840718d15055641c467380df82ca38fa05bc0051c82207c6ea81cf000602ec05e89e31ac202140718d150066039c7198e3d000a390424982ab0bb20b3c1658e3505d238c2057c48720ce1d92038ce3d000a390406f8de50aae03740638da5247248bc375907101d10016002908680130a7415282a11c2e38c410b8294800b000c71e84e1001238dc03880af1a2a44a435386ad1f9a3fcc34787771c7213c471f8da5000a0bfc71a8dd5237e07440828d89016e207c6f240b78ab248041e240af80e2002471b84e1055638f406380dd01c602bc6b08de51c7213c471f8da50ab207141498d89016e1adc3668516816f38f4136876480e301c40718de5015e38e427880b59c7e05746d240af801238dc06e8d61007e38f424384e10eee1d1483b82e680e313840048e371c7a34540388e3900720f2a038c4f10bc500262708e3d001202dc05a84911c7213c471f8da500e20dac0578d150bc603fa057ce35055603940718457015e27aa07fce43055638f406380bd0176345407f8de513c638646b08e33006618345dd8ca901e60a741508dd5216e38c207fcd151c7a156407486a70d5a3fcc34786df05fe0f1407592011ba903a668a807d855643f2038ce3d0012124471c84f11b4a38fc24a8e451c86)) (q (ReplayFast.packedGroup 6 0x453a01ccde5006638dc71f8005014a153c0018001007e00e2027c0331c6e00140008e3d01be024468a804f018d02460248173004604ca043c033000a064c26c403980724452042c0331c6e38fc00280a50a9e000c21884d901fa02146d284e722fe1d9c7f982ff04b50216052803309b203f43d78e371c7e10c4002854f000600040b689d51bca37540a5816f1a2a00e4068806f007f1ab434783d3018d00ce71e803f1c7238fc21b8491000a02942a78001006600ac1ec8e3b23f635840678481009e12e468a875d0122410c0f240339c72021c0488d151c7e10dc01980851ac1024671c8e3f086e1244052854f00060bb428b87671c863f3489c84111c762e6c2ce408789ae38e471f8437014a153c00184e10a2e1d9c7e691391c763d04684855c807f015c71f8005014a153c001800107ae00fc68a8457010605bc6d280b91c7a0a8c28b87671fe62fc404b403f9c7a00cc6b0803f0582013a03ec6071c85013e0018e3f089e339c35886970d5a1a3c354907701920014052854f097212547228197049e375471983d30132379201fc0050002031c07b8da501f237540e5808700ba0f5c71f80030002321c01f842d08ae345471e80c919ce1a9c7f98abd05fe390427084a90fae031472282c90f0500fe07b8da501f237540e580eb1c7e02942a78003017204ec8038f490dd61ab41e98de51e9e345413b8ce68067000414880059c7e02940028d61000600cc71b8e3d036637940d88dd50386153c0cd80d903c61bac83891291a2a1bbc34b9043088600fc71c82f10eed00fe01f8f5f097211f471d403f891e07b2019c0051ac206cc6f281b11baa070c0cd80a50a9e000c71e80d903c61bac8388033007e345423590fc807f38f40198e39092200146b081b31bca06c46ea81c3014a153c001819b01b2078c37586cd1c7e10dc07f8da502de379c2708516806700146b0804f000200cc0488d14806700146b081b31bca06c46ea81c3014a153c001819b1c7a03640f186eb20e201f2007c0c90006339c07486ad1c821a3c5f94005801e001471b819b014a34542a78e3d1c8600cc064800308a2040467384810d6238ec34b8c7b173612347228607097d003e0028e37033602940018c871c7e00fc71e80951bca06b47a78dd5085a115c7218e39092202bc6d284e7039603cc0078f4d19b20b244ef859d019607ca057c0231e9e0dd40b680af07f202dc13c40959c7a02940028e37007e000471f8057011a066c2a78003190e075c2b18e050cee1a0c0de80f9012a38e421b849101fe36940b78de7055e08e47218ed7000e02cc03a40ff838a48bc27380ff0dcd025602b809188ae048c0414005800a00fe0678e3c800b38fc1f4819b190e00fc6d280911a2a05bc002409180061e7471e403f807e066c052854f000604142738e39012206b46f2922f0dd241dc09780948123375407981cb007e066c24580950d6602440c68f5f0a4638ea082c03f033604743a486b9020a025471c812f890a07b208ec19b014a153c0018f490d1e0bfc9178dd5035a3792082d13d1c79040667380c90f2d03fe7e68ff3081a005c09d40e981b2000c67386a920ee308412e40df8002121c063c2911ac102e627084e5084612a472040a59c7a38fc05282a31d1102160018ce70d621a5c04284e309ce39046d2816d1bca17dc240820a810b000c67386ad0d22021428b8e3b0aa602a67a08e40814b10b471f8e3d00060004052812301520a446b08f6b082a3ebc05c86910d5a339c8f48d14817313840018c870a2e14642a980f1025e3902054c0a51ed602945e080a50246390c2168e3d000600041fc91fb08ae358468a80cf19ce1ac434b80a903be482471d8e4509020472054c42d1a2a000c67386b10d2e033c71f841b0a8a3904249855303c1029605480c707fe135c721842d1c7e38f400184e117ca029405c8e3908ba008c67884f7247e037c074825c817300048fd8d610006107416080de814b2f9406383ff1c8638fc71e8003014a117481780df1ebe38ec2408d61017237942ac886510ce16fc43540a582362f9427080c707f20ffc02b8e43085a38fc71e800308ae3b5c71c80df01d238ec23d8e43094e02fc0528bb51c8903a6001913909021d246b086910172145c072c5591bc9037e41f88470b7e2102063ce3f1c7a000c71b84591ebe38ec23e883d0aa6390425487af0a8902ce05991b710e502ce2df816a8153000c2a390e31c81029672186f50b6a167405f8074810b10fc042409785fe3752042cc8119cd000e0018e3c806f008c013814e801303f426c4003812e000c0048de5014a054c00080970012379406f81ff018e02a40598687074a321c0018139010a38e414e8cf705720adc7199101006d031e04b8003001237940528c870002054c0048de50006025c06f81391a2a035434383a5010a38e42488061057233dc70b82b3056e031a06fc097001237940a980010401025e00180091bca06cc6c4809701bd032e2538e3a818f38cc7d38e30812f000c0048de50366362404b8da502b238fa05dc735077101ce7218de51c7212440308e33035e375404381b70366183405d83b71c6a07341678072817709e464380ca812f000c0048de503662f4c0018153191600246f281b3190e06d40a74085800600246f28153010a322c22b80b909bd021600180091bca) (ReplayFast.packedGroup 6 0x37540e5800b01b638cc15682b51c7e38c470b84e71e9a08343ab400b839600146c480ed1c7200246f280311c76002c36990071fa607f40c682c90a4a39044f184ad1c8a0b4416b8e33055a38c2005c1cb000a362471c800317724462004c003000200240e48e3d007603642ab8d61007238dc8fd819b03c61bac0218009039238f42ab800301b200ec6b080391c6e00048fd819b03c61bac80380530146002c0eb80051b120f5c203855f1f5236940aa84e11cc2425a021ce3d1c72010c023c4371c7d010e0188e3b07a2410c71e80471ab500e601d8d61001238f42ab80311c7612640e4800308fa00cc68a806301b212e43af868f0072078a005c0091c7a155c06c80311c7612640028d89085a002c71b8043079a11f45de400b809e38e4216803b1ac2002471e8557039200146c4800108ae38fc68a91fd0015013e216803b1ac2002471e81c9006238ec001800107a2013c71b8e3f09c6356c3a4868f23fa1d8a027c0311c760f440048e3d0aae036424c847d09721d7402390431ab5011e1668008801700d488a9075078900260188e3b0012123c71e40099c7e39040eb800904ee345471e803b00fa3582004c0911c8a013c71a81c71c7e39040188e3b011600146c480010012345401a80d10016016a004c0911c8a013c71a8e410002024c00480470017343c79640099c82075c0188e3b000a017400580611b4a38e471e803b1ac2023471b847d0011024e06c8e3c808f39040488e45095a013c71a81c71c7e00c471d808b000242cc38b803b1ac2011c049819b013e0a7406282e5030638ca049c1c7006238ec04586c30dce000c3b18e3c8123024401d8d6080b7016c04940919c7e39040eb809104ee345403e8e3c8123013c71a82dd038e38fc0188e3b011600146c480911a2a016c01a80d101273fbc88a4091810e38dc0278e3505ba38fc72081d7000a023471c80611c7a071c0188e3b0116000c00080d90ab247f43a8408d88ae1dac2f34009806238ec1e680051b12010c00183f30e7e0c0408a819b033a0022043c00520dd021600284de809f38fc72080311c7600146c48003000238f401d85591ac21db4722804f1a2a00d4019844f222a476c71b86a70c16014c3828e33014630dc3c0829d1c62385c1068cfa809f38fc71e80011c8200ec6b0876d1c8a075c03e80d90ab2013c71c80311c760f4472186071806410c3ae9116809f00043b68e45006238ec254804f018a304416482e31c6238cc38e860b0ec209843498e370bde0f5c22b877280fb38fc002842d088610dc6458e371c721dac0bc404f8062000467e8c1118bd00ee0028d89034e003a01bc0010c1a181c71991371c89006671e8d1501aa016c00080191c6a074413f809919d247fc71840319ebe00ec6b08031008e0004050807d1c8238fc71c84e3000a362401b8dd501de000c0cd804f1c6e021471e85531c862e6c2ce85b510a22f2c59f403180fa390423080311c7901f66ca8071800a136a01bc03b1ac2000401b819b032e007405040379c7a38fc01b8e41094a31ec71b80051b12000c7d48da501da304c3648fcd227a01f201bce3d0076358471f84610006154c0468091035e37940e4807101b2078c37586cd010e00dc23d4091807635842308e3d027200c2046c03b1ac2118471e80390063345406a803080e3155400183c907b20f7c71b8e390862138c055403d800a00040b88083003a01348cd403b800a36240d5800e806338fc71d80051b12345401a80031c7a113c03786a70d5a3f34348803718f600c201bc5531c76000c2518e3909c6145a018ce37191a01f200bcc8100dd00563a988e2801f005c13f80171a2a38f40388017012a0a7468a803d002a01640028d89012203b46d2800b01d600dc71e80cf0076000c000810119ce12048388e3b07b23b547a082151c8238c4249800f1bca038437d8e451c6a07540184017802a00146c4809101da36940778dd501d600dc71e8e43000609d4719860d002e2b4c2268e3e802f020469a814917ca001c43e4015811a385c00a829d0ada0a948008e32802b390c13e8e17000a362404880ef1baa03b46d28015002e00f401b8e3d019e00ec00180930d6e410c36386cd0462025c7ed8e3f089a2b4c2e4817101ca147204bc42d08ae020471c8d3509c2356a04acd1500063052048ce3d091238f406780051b1200ec0018c16810f10dc0438e38807b38f471b80631c7a38dc00180051b121d9435b86c5019e304c00b803c806f38f406780051b1200ec0018e3f006e38dc2218765007a1adc00b8706806f38fc3028e3d000a362401d80371c76120424782a3016900de7af8e3f0c0a38f406780051b1200ec71c8437092202d42408e3b07b202446f28085006e365426d40379c7a38e42488e3f086e18140018c871c82154c8ed84bf1a2a1d640698da51cf600da048c491000a362401d8437016a120471d80cf0006156488b875f0d1e078c0e480a8801f00146c481a70aae003a043c42d0aa202160028bd2806f05c401b8cc480fb3d7c71c404f991a0944609404980fa476a01fc001097e3d5c3038e33026a391201cc19b027100ce894912b020d00264ea8dd4800b00140198008800b00cc71b8e3f000a11247214005810a38e40198005014a321c0438dd5009e00e468a8049004604cc3d784d90c5e18f42ae84a90102))) (q (q (ReplayFast.packedGroup 6 0x47c86982be803b0074099401f803e08f2026cadb050d011e3d7870f066e0ce4023802f07f20f5c87c8c8b0cb2133427d836304fe0ad47ed40478cb213343878337067200bc1eb84fb06c6011c1fc804d0ca6324c56d899300823a8c21b8eb0809b0cdc03385df0111011e19b80670612177418a87030585010656d84c88077322c19f8082803b01340a38659228a013c22b801d0052011c02083390076098c8b24041828e196402684d5003a00a402382590cb226bc26a802b22460102027c04d028e19648a2845709aa096402783ff0cb20ce426a802b051604c2027c0f10ca6247a026c04d00460e241ac404d805200ac7d74047883245141b684fa808b1954147401582ee3e6a007c4ff212e0762005c04f008e02fc0058529008a15ec0df804d16c607bc1418f6f024634cc1f482471c2631dc00a8afd0c8a30bc0078b1b0b0609a41138288809b01140058529008e01342858afc809b02fc42188390c8a197c61787a107d21c6c26f8ed102162044386881a808b002c2948047009e01141a68b6303de35a41418f6f0246091c7098015013a08ec0904045801614a402380bf008a02743e48f4317ba089c085804d06861af43d5865f0c8a2bf2026c05d134d01165fe800b809e011c1a5805b009e011c05f8d030cbe1e843bd879f00a60154263800b188a0c9c81d865f0f421dec622804507d21e7c26385670f0a013428589b915e21f448d58060809b1dec622804507d2159c3c2804d101a1edc41d8061a2620cb4241808e80ab2cd4285885c80a715ec05f8d030cbe1e843bd8b631ad2048c1f48053002a31dc617858700aa2dba02dc04f008e016c5b181ef1ad23dbc26784d116da0274107812080b7016c598850b10b50176285880c80b7027411b8249152a3baa023c05b017e1f94322865f0f421dec0238cb480b71f9428388dd135e47ba02ac2270579013e7e38351009e015442c850b165e14a412640559e862d8c58580c107d2002c5ad404f8a5a149c2818af0809b3114011822b10190126003865e808f00b462240439f46062a018c67f006100fe02581dc807b2f94102403b8d0e05fa01cc66f077d00de11190be806b13341974033899a02745e984d9022e0022018c6810531005e00b8940805b089c078402197aa176c3418f291cf5006600d82fa802f061c511400f9362002e05f8c2e80130ff419e4005805a0084129400384060dbc80a4001800600146c480311c7600246f280011a2a00d4005842d010e38dc71e80d500de1aa4365800f0902358429c819b00a6103c3d88dd4801f000c0008d15001610b40028d89006a38f406a806f0d621a5c0188e3b091e390c71f84b90976154c01b8e408017002c007800517bd002e005801708460f840384017801e38dc0008d15001600c471d8003095238f47208447225200cc56786a70a6e035a007c0051b12000468a80350016000c1eb800f09c2108c7fa8e3d091a12a47228e411c7e154c024400f9c7a390c0028d890002345401a800b006238ec001848f01aa114403786b10d2e003c6d2876b007e01fc720400f8006000468a8e4308a200146c4803501aa01bc3538ff320e2002c0048de52232074c72084a90031000671e8e3f1c86113471f800b010a115c1eb80091bca0004026808302e2369405c80050481002e0188e3b007238e400591390e921a44007854f0006145c71f400b80123794005842d007a11aa007c017001237940cd800f1ac206bc0db8e3d0016321c01d80d501b63454719904f0176331201dc0311c7600e471c91390e5a1ac400b80091bca066c0078d61036e06bc71e800b000a36240018001220e34548278cc501460c4403940178072002c71c80091bca00c471d80051b12000c71e803b1e723454235803501aa005a01dce3d007200246f2800b1c7200c471d854f007604e46b080cf0902470c216803c807738f40188e3b1c72125c68a846b008d00e671e8e391c7e002c0048de50076013c79c8d15087e00146c4803509c6390427080311c76000c01c80d51c6e01bc354907700aa30046ea877d0085015671c8e3f001600246f2803b009e3ce468a843f000600146c4803501aa01bc354907709c6390427080391c6e00041008143008600c471d80051b121df412d404f9c7238fc01d84e10012379400580311c76125c643854f1c7a10dc0238d1502e2053c11f8070808f00246f280311c7600146c48003006a0354019806f1c6e1ac434b84b90902010e29c8d608077010c68a819b09c200246f2800b1c7238fc21f84e31c8200ec00e814b03de38e40078d611c7a014c01c8e36807738e471f84e31c82010c68a84e1001237940058005190e00ec71c8e3f087e01c40058103000a362401a819b001237940188e3b1c720f44030808b0006003c6b081af1baa38f407780d5007201bc71b86a707b61824104802e807707bc01d404389c200246f2800b000a321c0b8803b80aa053a005ce391b4a2ee471c80311c763694005803b2272011c71e403b800a362407680311c760f4424b800300021d143a490451e9211bc09e8ced237e0d547208e350eda27a462f4039806238ec24b80032252035435386b113ba1b0434b8f7722c217948238e448017369471e80051b1203b40188e3b1c720f4403080091bca022c0018001090211f46b08e3700a614e482b840f0336) (ReplayFast.packedGroup 6 0x126c01680350a522b1a01ac0070cc6144c295852911fa3dc44244033800e002c331402b80163ada010cff100562dfc0108ad5061a2db401189c7005a28543278b751e32338c317810b09b23db41f4871f0d3a2b7c0c58b7d158625a2016c053005700fc015802d01ea2db2016c02115aa0ffc6778223017e418450a802115aa0d0c35e87ab0cbe190c8bd812b16e900ae05f802115aa00ac5b6802d1a06197c3d0871b013a371c5ee402d80562db40108ad51e86027424d89d7044e45ec026402b805625a405f91aa805702fc016802115aa160c00e917b0cbe1e843c2877b0f3e08b414e87d9160e2dec0058a57098e0fb4241832b0231008601080331d6d00860108b7f0dea2df42e28040804302fc01986630f421dec023804f16fa00844b4831500562dd41338e6116f609e47068b6c8043013c5be8023138e10b48d58b6d00ca00848e8402b806a011c1aa8023138e00cc33187a70d5e1e8438d802b0fb2015448b810f007608bc59d8b6d08160c3c01c85a305b60fc41f5821104ad01560278b7d0066198c3d0877b085a01945b68719160d013e01986630f4e1a843d0878516f6013c5ba8403160d013e02380330cc61e9c350804f153e01545b68e611ef630344b440558066198c3d08b7b0ef642bc58340478046271c32d8a15008e41841118b6c809f00ac01980bf0046271c33187a10e36013c113809d16da08ac4b4833b1fe1013e0118055138d013653c8a5e805b08bc5b6402b809a008c4e3802b16fe218c0198d03009e245c088802d1e95013e0158b7f004600cc68186610f421c6c4e3804f16da02741138055a17e297a027c0350046271c431804f021a044c0158b7f0066340c33087a10ef61f642e68b070b061c641f790af0ad208a45ba863503821e2c5be84b318823c8422a82d1093e17d2027c02b16fe008c0198d030cc21e843bd89c71e963e141138625013a2db46348b0680570134027864f213e2cec5ba840b10c600cc50a81370055013e0c8804d9fda2d92019c04f00662dfc5f28f59167614045b24033809a2db4283803316750136026804f90c6144c287850916fe2d940c88b3a809b013c023804f142a3cec37a8b7516fa16f4026404f809e014e3298b7e809f141c59d837d0db101361aa80470046271c79d8b750aca013465983e909b2137c261810b0c9501365ba87790efe1af42ca4047837e2dfa01cca1500722dfc2e691ab12d2003459d861716f500e62168bfb213e19f401c8b6516fa2cec25b85011d59010679d8b74807f008c4e340358f9e14a43ee402b829e01ac6e14019803e003400c401f899a136c26684d900ce00747b8801f071e009434a84cd00ce007c1c7811b005e136400e8e5f0ea500967a7808301ba06f200fcbd30236066200ec00d003e0994012800d17ca0074015834505f500965f2800d003a00ac1a28025161d00ae0158be50f5e0ffc4e087af07fe00341e180bf00560fa402b865e80571ebc1ff91ef004b377c00ecbe50f5e0ffc006801d00360cca00ec067003a00946698be5001a1ebc2a7842d09c2006c1468bb50bf601d428a87670d9a3f343ae91091d5644e475284571d7e3acc69385bd01aa123c25f402597ca2c3c006801a803f1ebc01283f9099a492c00f812918b9007e7b88fc7004a3dc4015803517a63dc401284cd24963d6c00e8067003e19d42b1402b9ee200ac012801d099a00d48e284fb043a017201ac0f10ca20bea015c3f915cd00965e983f9022e3ee200ec00d0f5e4424012839d003a3dc40c29109004a3f3c232401d801a1ebc8848025073a0b4c26684db02fa443c1a4400d899a003401d802b0f5e016426d8023046600d400e402b80760034029804f008e1964266802b00aa00fc0268131044a0f8c1a38040809b19bc5fb91c9051500fe0068053099a3efc32c8047007600fc7a2802b044a3baa020c04d008101560158023060d00fe01f828a8057014c266804700b6003401d84cd1f7e015402f802b051609c476b405f8c66196402f911322de309202fc0bd18660a2a02ac4cd083e1364266800d1f7e014c203403b80a643e401d80fb083e436a01dd1a321f212a40a2800d00a6011c32c84cd04b21054098866f058e444c26d854902f63f42006c00d0f5e00ec5e9837d085500ee00680530ea61b62006c03b00aa1ebc1fc84cd16ee2f4c08d802f04be003202ec45704f5003601d80550f5e13345bb83f9001a047c0b4839e80ab2f4c26684d9024e0152006cbd3001a00ec023805d00a631cc8a48f63006a087c1888278801b01748a4803b0cb21334338866f09b613640939109003a009404d8399018a17a420c905109ea0d9491880ad0019017601d805d0c66407a02ec03b099a09640a38047024e017a02bc7a10ef60ea201dcbd300a6011c32c84cd007619c46398057043a01742bc87010f5d015e02b805d8076014c26680470ce2016e60390da80af014c023803b0ce231cc0118f63025a3f1201dc06700a6011c32c87af00ae00ec145905280ab008c00e401f803e0422029c0690e1e011c26680531fb231cc2b8890280a7126c3198e51099a13648848e61004a03ec1458f950105013e0238659099a013c0a2818906e219bc10e86d8809f1964027866f0cc9013e02386590f5e1c046398bd3099a049c0338023003a046c79e8189005e19d410c8221043e)) (q (ReplayFast.packedGroup 6 0x204002827c8023008c01f801102a100c600f80010012008c01881db02a2008c004800d005218bc2eb82530426005413f4031801a00a43178281002b05cc26d400d806e0064018801f0096012401e85d08013007c0178035003226bc00a801700660024030800c80673a140398e8a805b00bc0168045009a00cc64f400d801a280a029c00123cd0036006845e8037003400d4031801a2ad2004c031001101460068078809f003414c404d801a282a025c6f5001101260068f36808f00348f64045801a29c2021c00d21cd00fe0068cc4807b00343fd403b801a437a01bcf59001100d63368008805f00341ce402b801a2a82014c66b0011009e0068aa4804b0034299401d80123cec00080810a3e1d0c05e803c802f0024329800d003a005c8738920803f194c004401d801200745f280811e763dac3298743024a077c05e80211a0a00f401381ad19450076756801d1d3e01bc758401d802a006679d8008802f002400c8d1f02a62f9400b80cd1b5e057c75640178032347c00b8df28033002400c8df302a63ab40ae81631b5e3634000865322cd00660048f59001a054c3fd401782ce3ab200ac001212e1e92008c02903b607aa006cf3d0011002e6da8ebd09ca3ae2004c0430041001e03d831680032f9402c8009003a2f94000802b001a3dc4022802480032f940178001001200743d7802303f100060118be5003a3ac400580010022015a000cbe500d22f9400c8bd323a62f943d780090016017c7588007003a042c00a8001007d0056036803b00b638a2005cbe500d2005c0088be50046002400b83191d62001c00e800d002a2f9418c8009000e00340298051009e0ca482c800a802b018400a8046802f00345f280090046017c7588007003a029c1ce8e23006a007c00b803717a61a0c2b182af1e9e050201bc063002b019c03089ab002a012a01ac009003a1f12017c01f00b10096004801d21b500265e987af006a046c0048be500b22f9400e8065005e015c7b8805f004a36bc756815f02ba347c7a78df2805f0044096811b0f5e0ff45f2801d1ee20194017800d099a0e740ab80a70caa32fc3fc4025801a0abc7b88034803b126c012801c806b2f9402c401d97ca0074011800700ba13343d784db07d2042c01b803500910096266800d17a645440be400d8ca60094006812d00b10036012800d080a2f7a012c4cd09b6009408d8058804b00340268069004604cc02a87af07fa06a43378673033205ec63c802508f21582034cf7100b1013624d800d8046194c5e987af001a0fa4003810b00d20134031406980163f5c01b403f8096335c4d5402780d63a9a008c0111e7a36dc02c40119e7a2f6418f830b063a01640348bc703020e8c34380110b6236dc0c784a50a86009c31582a910a6404c01f40438a52010a035ceaf0a4a375a015c05d0056001a000ceb1000234940358eb680033ac47ac805f0342038c0008eb70aba0b1403984f11d45000675880011d4601cc75b4001a12e485c2258ebb017a165c25583d71d623adc2ae806b1a4a068403b817102a607ec00087df1f3e36cc06184e506ae3a3a03ec42f1d1101d621c8e8880e710dc7444071889a3a22037c43d1d1101b625b8e8880d7113c74440698b620dfa01ec653007900ce019806b00d2308a035c599043500ce0198c2309ca3bc2034c20709ca166c777406787de3a22009c45900263a22007c00f1d11018e027822b00a101862588e88800f001c199405f800e218200bc007002d0176003807480b7001c8454059800e0bea02bc007034901560038b0e80a7001c5004051800e2572027c0071369012e003896c8093001c4c04047800e286a021c007165900de00389da80571704744400b964a001e01080470056002c00387a10e3614a40218037149900ae01580478042011c5fe402b893602fc0154047809a03d40df80470b92001c3d0877b009218f4193833100960b844d8404b800e1e8438d8a3a80932c9c00387a10ef6011c2e48c45044e1ecc4db80470b92001c3d0877b18d60fa452680070f421c6c8084047949a010c07a8b2b038236a45904043804626da020c731188500fe31b8acd193500d6115804280370e740168a0b053229c429b8c9e8017011c01f8237007e011c005804b0842011c005827518664724367801a8017013c0208047044e008c005824b0e9d002e0248047009e02fc665801b0d0e00fc124804100463a242c4800b17a6156c8c484ef09fd002e02380410046089c0058034809f010402780bf008e089c0118e891a4a3ac44d5844f0e4e0de2027c01b007e011c02483fd11e64342024c1d91d11010601f822f00362ccc7448023017e006c0208049101a144c33187a70d420cd430982f31b6e26aa024c03f017e08d47448047003602fc113804f02160124326404f9756144c40c4049870607d40288687223e028c3c08466808301040118047017e089c4e190a70cbe1e8438d90bf0092279a026c529004101260208023138602fc11a803e808f027401f40418036458c01fc01b068a39da01dc50f1d1100e62218e88804f008c0134035926e1c9c45c401180220a6a019c4e3173900b6036831718a60a9c190400780661ebc1f48bd30216003400380490c46188401a802d12ee16043bf86bd004600341a0893a805b001c01a802d004642848d58bfc806b) (q (ReplayFast.packedGroup 4 0x21b40078007005616f40134007800a007c006801d000e008c0258009006e000c005886d001e26ac0088a17167a2e0c194860d0081004602585bd1729003e0a782c48017007c003800b000a00bc701400b803e003400e814f0096006401b800f05de001c0028e8b1bda43dc7478dab1d22057430388688007001c006804b006e007c00e80191766053c00182ef001e3a3c3038e908007012c00c800d17660c5c00185fb0015000e00f801d006e001400c804b0006181c162400390ee219c3038002800f00dc00280190042151c0088b8d000e3ad42ac8df6802300dc2a3801f000a0024008804f008e16f400140118042003400f801d006e012c2a38b570086013c29b85051d69003e7be8bec801b00640069097001e01c40398ea2801f006400690971d4201d475b400d800a00640068e991bea01f47508bff1d6a15742ab8a98801b001400c803900e63a4c2148bff0aba01cc74984a91d36154c54c4005806e003401d800100320014007842901c606840094005803200dc0008035001a00ec2a28021003e053c02580510cea19dc00287430022014c00d401184e209cc14f400d803e000400c800d003a003a006c0290c5e0052002c0050032012c2fd4005801a007c00080370012006402580230062009407391dd0a8a004401684290162) (ReplayFast.packedGroup 0 0xb8001003e0014004804b001a00dc00e80030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33095 : (runProg 6 (evenMask 217) (s33095,get4 s33095 0) p33095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h69 h79 h84 h92 h93 h102 h104 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s33095 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4781,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z806 u79 79),(R Z5462 u102 102),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u106 Z1753 106),Z6104,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2876 u127 127),(R Z7456 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4903 u63 63) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R Z5597 u63 63) u127 127),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z1928,Z6400,Z1928,Z1928⟩,⟨(R u126 Z3303 126),(R Z7716 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z427 65),Z5023,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1206,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1206,Z1206⟩,⟨Z2247,(R Z6688 u104 104),Z2247,Z2247⟩,⟨Z3505,(R (R Z7846 u104 104) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z599,(R (R Z5312 u63 63) u127 127),Z599,Z599⟩,⟨(R u126 Z1541 126),Z5838,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7031 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4823 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z5496,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1808,Z6184,Z1808,Z1808⟩,⟨(R u57 Z2939 57),(R Z7520 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z4950,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1079,Z5632,Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z6472,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3335,(R (R (R Z7750 u28 28) u92 92) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z478,(R (R Z5041 u63 63) u127 127),Z478,Z478⟩,⟨(R u84 Z1227 84),(R (R (R Z5746 u63 63) u102 102) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 Z2299 46),(R (R (R Z6844 u28 28) u92 92) u108 108),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3570⟩,⟨⟨(R u46 Z656 46),Z5360,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5857 u117 117),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2634,(R Z7197 u104 104),Z2634,Z2634⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4854 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1828,Z6248,Z1828,Z1828⟩,⟨Z3018,(R (R Z7594 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),(R Z4972 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1125,(R (R Z5659 u102 102) u117 117),Z1125,Z1125⟩,⟨Z2056,(R (R Z6544 u28 28) u92 92),Z2056,Z2056⟩,⟨Z3385,Z7769,Z3385,Z3385⟩⟩,⟨⟨Z519,Z5220,Z519,Z519⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5799,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2427 u63 63),Z6908,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3641⟩,⟨⟨(R Z704 u110 110),(R Z5390 u109 109),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1655 u92 92),Z5964,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2669,(R Z7268 u108 108),Z2669,Z2669⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4881 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),(R Z5566 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1871,Z6316,Z1871,Z1871⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7641 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4994 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R (R Z5697 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,(R Z6616 u108 108),Z2189,Z2189⟩,⟨Z3443,(R (R Z7808 u104 104) u108 108),Z3443,Z3443⟩⟩,⟨⟨Z557,(R Z5277 u109 109),Z557,Z557⟩,⟨Z1379,(R Z5820 u109 109),Z1379,Z1379⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z6961 u28 28) u92 92),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3694⟩,⟨⟨Z779,(R (R Z5423 u93 93) u109 109),Z779,Z779⟩,⟨(R u65 Z1700 65),Z6032,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z7379 u108 108),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4787,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,Z5478,Z811,Z811⟩,⟨Z1765,Z6124,Z1765,Z1765⟩,⟨Z2885,(R Z7472 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4932,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,(R Z5602 u102 102),Z1038,Z1038⟩,⟨(R u46 Z1939 46),Z6416,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z3317,(R (R (R Z7736 u28 28) u92 92) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z436,(R (R Z5028 u63 63) u127 127),Z436,Z436⟩,⟨Z1212,(R Z5732 u102 102),Z1212,Z1212⟩,⟨Z2251,Z6708,Z2251,Z2251⟩,⟨Z3521,(R Z7852 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z618,(R (R Z5326 u63 63) u127 127),Z618,Z618⟩,⟨(R u126 Z1546 126),(R Z5843 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2596,(R (R Z7097 u28 28) u92 92),Z2596,Z2596⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z5500,Z873,Z873⟩,⟨Z1816,Z6200,Z1816,Z1816⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7527 u28 28) u92 92) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4955 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5638,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R Z6488 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3352,(R (R (R Z7755 u28 28) u92 92) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u106 Z482 106),(R Z5047 u117 117),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u57 Z1239 57),(R Z5750 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6848,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3591⟩,⟨⟨(R u46 Z665 46),(R (R Z5365 u102 102) u109 109),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5862 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2655,(R (R Z7228 u28 28) u92 92),Z2655,Z2655⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4858 u63 63) u102 102) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z906 84),(R (R Z5537 u93 93) u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1832,Z6264,Z1832,Z1832⟩,⟨(R u57 Z3032 57),(R Z7603 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,Z5673,Z1129,Z1129⟩,⟨(R u57 Z2099 57),(R (R Z6560 u28 28) u92 92),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3412,Z7779,Z3412,Z3412⟩⟩,⟨⟨(R Z540 u79 79),(R Z5232 u93 93),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1331,(R (R Z5806 u63 63) u127 127),Z1331,Z1331⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6917,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3647⟩,⟨⟨(R u7 Z714 7),Z5400,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z5980,Z1659,Z1659⟩,⟨Z2677,(R (R Z7283 u104 104) u108 108),Z2677,Z2677⟩,Z4486⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4886,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,(R Z5574 u93 93),Z958,Z958⟩,⟨Z1885,Z6340,Z1885,Z1885⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R Z7649 u28 28) u92 92),(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4998 u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1169 71),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,(R Z6640 u108 108),Z2207,Z2207⟩,⟨Z3470,(R Z7821 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z5291 u63 63) u109 109) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1386,(R Z5825 u109 109),Z1386,Z1386⟩,⟨(R u57 Z2515 57),(R Z6988 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3727⟩,⟨⟨Z783,(R (R (R Z5430 u63 63) u93 93) u127 127),Z783,Z783⟩,⟨Z1712,Z6048,Z1712,Z1712⟩,⟨Z2829,(R Z7429 u104 104),Z2829,Z2829⟩,(R Z4737 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4798 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),(R Z5483 u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1790,Z6144,Z1790,Z1790⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7484 u108 108) u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z267,(R Z4938 u93 93),Z267,Z267⟩,⟨Z1049,(R Z5617 u109 109),Z1049,Z1049⟩,⟨(R u7 Z1984 7),(R Z6436 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3321,(R (R Z7740 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z452,(R (R Z5032 u109 109) u117 117),Z452,Z452⟩,⟨(R u84 Z1219 84),(R (R (R Z5737 u63 63) u102 102) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2261,(R Z6760 u108 108),Z2261,Z2261⟩,Z3545⟩,⟨⟨Z625,(R Z5337 u93 93),Z625,Z625⟩,⟨Z1558,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1558,Z1558⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z7134 u28 28) u92 92),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3827⟩⟩,⟨⟨⟨Z35,(R Z4841 u109 109),Z35,Z35⟩,⟨(R Z887 u20 20),Z5506,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1820,(R Z6216 u104 104),Z1820,Z1820⟩,⟨(R u121 Z2957 121),(R (R Z7568 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4960,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1109,(R (R Z5646 u63 63) u127 127),Z1109,Z1109⟩,⟨Z2041,Z6508,Z2041,Z2041⟩,⟨Z3359,(R (R (R (R Z7761 u28 28) u92 92) u104 104) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u106 Z486 106),(R Z5052 u117 117),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u121 Z1265 121),(R Z5790 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6865 u108 108),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3614⟩,⟨⟨Z683,(R (R Z5369 u102 102) u117 117),Z683,Z683⟩,⟨Z1635,Z5866,Z1635,Z1635⟩,⟨(R Z2660 u116 116),(R (R (R Z7253 u28 28) u92 92) u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4871,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z910,(R Z5552 u93 93),Z910,Z910⟩,⟨Z1837,(R Z6280 u108 108),Z1837,Z1837⟩,⟨(R u121 Z3047 121),Z7615,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4983 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R Z5680 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6576,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3422,(R (R Z7787 u104 104) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z5246 u63 63) u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1339 u122 122),(R Z5812 u117 117),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u46 Z2456 46),Z6939,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3658⟩,⟨⟨(R u7 Z722 7),Z5409,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z5996,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2691 u20 20),Z7298,(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R Z4589 u109 109)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4891,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z999 84),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1895,Z6356,Z1895,Z1895⟩,⟨(R u126 Z3197 126),(R Z7671 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z5005 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1175 71),(R (R Z5717 u102 102) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2233,(R Z6656 u104 104),Z2233,Z2233⟩,⟨Z3488,(R Z7829 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z577,Z5298,Z577,Z577⟩,⟨(R Z1391 u92 92),(R Z5829 u109 109),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 Z2541 121),(R (R Z6995 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3750⟩,⟨⟨Z798,(R (R Z5453 u63 63) u127 127),Z798,Z798⟩,⟨Z1728,(R (R Z6064 u28 28) u92 92),Z1728,Z1728⟩,⟨(R Z2849 u63 63),(R (R Z7447 u28 28) u92 92),(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z4743 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4812 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z5491,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1796,Z6168,Z1796,Z1796⟩,⟨(R (R Z2927 u104 104) u116 116),(R (R Z7502 u28 28) u92 92),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z271,Z4945,Z271,Z271⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5625 u109 109),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z6452,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3326,(R (R (R Z7744 u28 28) u92 92) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z472,Z5036,Z472,Z472⟩,⟨Z1223,(R (R (R Z5742 u63 63) u102 102) u127 127),Z1223,Z1223⟩,⟨(R Z2266 u42 42),(R (R Z6840 u28 28) u92 92),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3563⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),Z5349,(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1584,(R Z5853 u117 117),Z1584,Z1584⟩,⟨Z2619,Z7179,Z2619,Z2619⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4850 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z895,(R Z5512 u93 93),Z895,Z895⟩,⟨Z1824,Z6232,Z1824,Z1824⟩,⟨(R u121 Z2961 121),(R (R Z7590 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4965 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1119,(R (R Z5655 u102 102) u109 109),Z1119,Z1119⟩,⟨Z2052,Z6524,Z2052,Z2052⟩,⟨Z3376,(R (R (R Z7765 u28 28) u92 92) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z514,Z5205,Z514,Z514⟩,⟨(R u121 Z1277 121),(R Z5794 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2408,(R Z6878 u108 108),Z2408,Z2408⟩,Z3620⟩,⟨⟨(R Z700 u110 110),(R Z5382 u109 109),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1646,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1646,Z1646⟩,⟨(R Z2664 u116 116),Z7259,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4876 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),(R (R Z5561 u93 93) u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z6300,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z3060 121),Z7631,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4988,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6592,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3428,(R Z7798 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z550,(R Z5262 u102 102),Z550,Z550⟩,⟨(R Z1363 u28 28),(R (R Z5816 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2472,Z6945,Z2472,Z2472⟩,Z3689⟩,⟨⟨Z770,(R (R Z5416 u63 63) u127 127),Z770,Z770⟩,⟨(R u65 Z1692 65),(R Z6016 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R (R Z7358 u28 28) u92 92) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R (R Z4645 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4898 u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R Z5586 u63 63) u93 93) u127 127),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117),Z6376,(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117),(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3208 126),(R (R (R Z7693 u28 28) u92 92) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5009 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1197,(R Z5722 u102 102),Z1197,Z1197⟩,⟨(R Z2238 u108 108),Z6672,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3498,(R (R Z7835 u104 104) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R (R Z5306 u63 63) u127 127),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5833 u109 109) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2556 u117 117),(R (R (R Z6999 u28 28) u92 92) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3775⟩,⟨⟨Z802,(R Z5458 u102 102),Z802,Z802⟩,⟨(R u106 Z1740 106),(R Z6084 u104 104),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2858,(R (R (R Z7451 u28 28) u92 92) u116 116),Z2858,Z2858⟩,Z4748⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4782,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z807 u79 79),(R (R (R Z5463 u63 63) u102 102) u127 127),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1754,Z6108,Z1754,Z1754⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7457 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z189,(R Z4926 u102 102),Z189,Z189⟩,⟨Z1023,(R Z5599 u102 102),Z1023,Z1023⟩,⟨(R u46 Z1929 46),Z6404,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u126 Z3304 126),(R Z7732 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z428 65),Z5024,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1207 u20 20),(R (R Z5729 u102 102) u109 109),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2248,(R Z6692 u108 108),Z2248,Z2248⟩,⟨Z3506,(R (R Z7848 u104 104) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z606,Z5318,Z606,Z606⟩,⟨(R u126 Z1542 126),Z5840,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7036 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4825 u63 63) u93 93) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z5497,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1813,Z6188,Z1813,Z1813⟩,⟨(R u57 Z2941 57),(R (R Z7522 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z4951 u63 63) u127 127),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1082,(R Z5634 u117 117),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z6476 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3337,(R (R (R Z7752 u28 28) u92 92) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u106 Z479 106),Z5042,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1228,(R (R Z5747 u102 102) u117 117),Z1228,Z1228⟩,⟨(R u46 Z2304 46),(R (R Z6845 u28 28) u92 92),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3572⟩,⟨⟨Z657,Z5361,Z657,Z657⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2637,(R (R Z7205 u28 28) u92 92),Z2637,Z2637⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4855 u102 102) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z903 84),(R (R (R Z5534 u93 93) u102 102) u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1829,Z6252,Z1829,Z1829⟩,⟨(R u57 Z3020 57),(R (R (R Z7595 u28 28) u92 92) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4973 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1126,(R Z5660 u102 102),Z1126,Z1126⟩,⟨Z2083,(R (R Z6548 u28 28) u92 92),Z2083,Z2083⟩,⟨Z3386,(R Z7771 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z522,(R (R Z5221 u63 63) u127 127),Z522,Z522⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5800,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2432,Z6910,Z2432,Z2432⟩,Z3642⟩,⟨⟨(R u7 Z707 7),(R (R Z5393 u109 109) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1656,Z5968,Z1656,Z1656⟩,⟨Z2671,(R Z7274 u108 108),Z2671,Z2671⟩,(R (R Z4465 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4882 u63 63) u109 109) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z948 84),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1873,Z6324,Z1873,Z1873⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7643 u28 28) u92 92),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4995,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),Z5699,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,Z6628,Z2194,Z2194⟩,⟨Z3445,(R (R Z7810 u104 104) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z559,Z5282,Z559,Z559⟩,⟨Z1381,(R Z5821 u109 109),Z1381,Z1381⟩,⟨(R (R (R Z2506 u104 104) u108 108) u110 110),(R (R Z6972 u28 28) u92 92),(R (R (R Z2506 u104 104) u108 108) u110 110),(R (R (R Z2506 u104 104) u108 108) u110 110)⟩,Z3696⟩,⟨⟨Z780,(R Z5426 u93 93),Z780,Z780⟩,⟨(R u65 Z1701 65),Z6036,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2825,(R Z7392 u108 108),Z2825,Z2825⟩,(R Z4709 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4788 u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),(R (R Z5480 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,Z6128,Z1773,Z1773⟩,⟨Z2888,Z7478,Z2888,Z2888⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4934,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z5603 u102 102),Z1044,Z1044⟩,⟨(R u46 Z1942 46),Z6424,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z3318,(R (R (R Z7737 u28 28) u92 92) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z440,(R Z5029 u109 109),Z440,Z440⟩,⟨(R u84 Z1213 84),(R (R Z5734 u102 102) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2252,(R Z6712 u116 116),Z2252,Z2252⟩,Z3522⟩,⟨⟨Z620,(R Z5327 u93 93),Z620,Z620⟩,⟨(R Z1547 u93 93),Z5844,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2605,(R (R Z7128 u28 28) u92 92),Z2605,Z2605⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4837 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R (R Z5502 u63 63) u127 127),Z882,Z882⟩,⟨Z1817,Z6204,Z1817,Z1817⟩,⟨(R u121 Z2954 121),(R (R Z7528 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4957,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,(R Z5639 u117 117),Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6492,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3353,(R (R Z7758 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z483,Z5048,Z483,Z483⟩,⟨(R u57 Z1242 57),(R (R (R Z5751 u63 63) u102 102) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6849,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3606⟩,⟨⟨(R u46 Z670 46),(R Z5366 u102 102),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5863 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2656,(R (R Z7248 u28 28) u92 92),Z2656,Z2656⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4868 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,(R (R (R Z5538 u93 93) u102 102) u117 117),Z907,Z907⟩,⟨Z1834,Z6268,Z1834,Z1834⟩,⟨(R u57 Z3033 57),Z7604,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4979,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),Z5677,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2105 u42 42),(R (R (R Z6564 u28 28) u92 92) u116 116),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3413,(R Z7780 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z5234 u63 63) u93 93) u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1336 u92 92) u122 122),Z5808,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6920,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3649⟩,⟨⟨(R u7 Z716 7),(R (R Z5402 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z5984,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2678,(R Z7287 u108 108),Z2678,Z2678⟩,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,Z4887,Z141,Z141⟩,⟨Z961,(R (R (R Z5576 u63 63) u93 93) u127 127),Z961,Z961⟩,⟨Z1888,(R Z6344 u116 116),Z1888,Z1888⟩,⟨(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122),(R (R (R Z7650 u28 28) u92 92) u116 116),(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122),(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z387,Z4999,Z387,Z387⟩,⟨(R u71 Z1171 71),Z5705,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2226,Z6644,Z2226,Z2226⟩,⟨Z3471,(R (R Z7823 u104 104) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R Z572 u28 28),Z5292,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1388 u92 92),(R Z5826 u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u57 Z2518 57),(R Z6990 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3729⟩,⟨⟨Z784,Z5431,Z784,Z784⟩,⟨Z1715,Z6052,Z1715,Z1715⟩,⟨Z2832,(R (R Z7434 u28 28) u92 92),Z2832,Z2832⟩,Z4739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4802 u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R Z5484 u109 109) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,Z6148,Z1791,Z1791⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7486 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z268,Z4939,Z268,Z268⟩,⟨(R (R Z1070 u69 69) u93 93),Z5619,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u7 Z1986 7),Z6440,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3322,(R (R Z7741 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z454,(R Z5033 u109 109),Z454,Z454⟩,⟨(R u84 Z1220 84),(R Z5738 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2262,(R (R Z6783 u28 28) u92 92),Z2262,Z2262⟩,Z3546⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z5339 u63 63) u93 93) u127 127),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1559,Z5850,Z1559,Z1559⟩,⟨(R Z2611 u122 122),(R (R (R Z7135 u28 28) u92 92) u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4842,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),(R (R Z5507 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1821,(R Z6220 u108 108),Z1821,Z1821⟩,⟨(R u121 Z2958 121),(R (R Z7578 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4961,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1112,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1112,Z1112⟩,⟨Z2042,Z6512,Z2042,Z2042⟩,⟨Z3372,(R (R (R Z7762 u28 28) u92 92) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z487,(R (R (R Z5053 u63 63) u117 117) u127 127),Z487,Z487⟩,⟨(R u121 Z1270 121),(R Z5791 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z6867 u116 116),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3615⟩,⟨⟨Z689,(R Z5370 u102 102),Z689,Z689⟩,⟨Z1640,(R (R Z5867 u63 63) u127 127),Z1640,Z1640⟩,⟨(R Z2661 u116 116),(R (R (R Z7255 u28 28) u92 92) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z915,(R Z5556 u93 93),Z915,Z915⟩,⟨Z1838,Z6284,Z1838,Z1838⟩,⟨(R u121 Z3048 121),(R Z7616 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4984,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R Z5684 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z6580,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3424,(R Z7788 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z546,Z5249,Z546,Z546⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R (R Z5813 u63 63) u117 117) u127 127),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2459,Z6940,Z2459,Z2459⟩,Z3661⟩,⟨⟨(R u7 Z723 7),(R (R Z5411 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1674 1),Z6004,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2735,(R Z7302 u104 104),Z2735,Z2735⟩,Z4603⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4892,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1002 84),(R (R Z5581 u93 93) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1897,Z6360,Z1897,Z1897⟩,⟨(R u126 Z3199 126),(R Z7687 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5006 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R Z5718 u102 102),Z1182,Z1182⟩,⟨Z2234,(R Z6660 u108 108),Z2234,Z2234⟩,⟨Z3489,(R Z7830 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z583,(R Z5299 u117 117),Z583,Z583⟩,⟨(R Z1392 u92 92),(R Z5830 u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u121 Z2542 121),(R (R (R Z6996 u28 28) u92 92) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3754⟩,⟨⟨Z799,(R Z5455 u102 102),Z799,Z799⟩,⟨(R Z1734 u42 42),Z6068,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2850 u63 63),(R (R (R Z7448 u28 28) u92 92) u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4744⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4815 u93 93) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z5492,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,Z6172,Z1797,Z1797⟩,⟨(R Z2928 u104 104),(R Z7508 u108 108),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z287,Z4946,Z287,Z287⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z5626 u109 109),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R (R Z6456 u28 28) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3327,(R (R Z7745 u28 28) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u106 Z473 106),Z5037,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1224,(R (R Z5743 u102 102) u117 117),Z1224,Z1224⟩,⟨Z2267,(R (R Z6841 u28 28) u92 92),Z2267,Z2267⟩,Z3564⟩,⟨⟨Z652,Z5354,Z652,Z652⟩,⟨(R (R Z1600 u79 79) u93 93),Z5854,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2620,(R (R Z7192 u28 28) u92 92),Z2620,Z2620⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4851 u102 102) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,(R (R Z5517 u93 93) u117 117),Z897,Z897⟩,⟨Z1825,Z6236,Z1825,Z1825⟩,⟨(R u121 Z2962 121),(R (R Z7591 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4968 u93 93) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1121,(R Z5656 u102 102),Z1121,Z1121⟩,⟨Z2053,(R Z6528 u116 116),Z2053,Z2053⟩,⟨Z3380,(R (R (R Z7766 u28 28) u92 92) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z515,(R (R Z5207 u63 63) u127 127),Z515,Z515⟩,⟨(R Z1282 u93 93),(R (R (R Z5795 u63 63) u109 109) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2423,(R (R Z6879 u108 108) u116 116),Z2423,Z2423⟩,Z3633⟩,⟨⟨(R Z701 u110 110),Z5383,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1652,(R (R Z5872 u63 63) u127 127),Z1652,Z1652⟩,⟨Z2665,(R Z7260 u104 104),Z2665,Z2665⟩,(R Z4313 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4877 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6304,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z3071,(R Z7632 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4990 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),Z5693,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z6596 u116 116),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3430,(R Z7799 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z551,(R Z5263 u102 102),Z551,Z551⟩,⟨(R Z1364 u28 28),(R Z5817 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R Z6949 u28 28) u92 92),(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,Z3690⟩,⟨⟨Z771,(R (R Z5417 u63 63) u127 127),Z771,Z771⟩,⟨(R u65 Z1694 65),Z6020,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2809 126),(R (R Z7359 u28 28) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5587 u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6380,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z7694 u28 28) u92 92),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5010 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1198,(R Z5723 u102 102),Z1198,Z1198⟩,⟨(R Z2239 u108 108),(R (R Z6676 u104 104) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3500,(R (R Z7838 u108 108) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2560,(R (R Z7000 u28 28) u92 92),Z2560,Z2560⟩,Z3776⟩,⟨⟨Z803,(R Z5459 u102 102),Z803,Z803⟩,⟨Z1741,Z6092,Z1741,Z1741⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z7452 u28 28) u92 92),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R Z4750 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4783 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z808 u79 79),(R Z5473 u109 109),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u106 Z1758 106),Z6112,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2878,Z7458,Z2878,Z2878⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4928,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1027,(R (R Z5600 u102 102) u109 109),Z1027,Z1027⟩,⟨Z1931,Z6408,Z1931,Z1931⟩,⟨(R u126 Z3305 126),(R (R Z7734 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5025 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1208 u20 20),(R (R Z5730 u102 102) u109 109),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2249,(R Z6700 u108 108),Z2249,Z2249⟩,⟨Z3517,(R (R Z7849 u108 108) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z609,Z5324,Z609,Z609⟩,⟨(R u126 Z1544 126),Z5841,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7043 u28 28) u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4826,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,(R (R Z5498 u63 63) u127 127),Z859,Z859⟩,⟨Z1814,Z6192,Z1814,Z1814⟩,⟨(R u57 Z2946 57),(R (R Z7524 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z4952 u93 93),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1088,Z5635,Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R Z6480 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3339,(R (R Z7753 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z480,Z5044,Z480,Z480⟩,⟨Z1232,(R (R Z5748 u102 102) u117 117),Z1232,Z1232⟩,⟨Z2310,(R (R (R Z6846 u28 28) u92 92) u116 116),Z2310,Z2310⟩,Z3579⟩,⟨⟨(R u46 Z661 46),(R (R Z5362 u63 63) u127 127),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1606,Z5860,Z1606,Z1606⟩,⟨Z2651,(R (R Z7217 u28 28) u92 92),Z2651,Z2651⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4856 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),(R (R Z5535 u93 93) u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1830,(R (R Z6256 u28 28) u92 92),Z1830,Z1830⟩,⟨(R u57 Z3021 57),(R (R Z7596 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z4974 u93 93),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1127,(R Z5661 u102 102),Z1127,Z1127⟩,⟨(R u57 Z2095 57),(R (R (R Z6552 u28 28) u92 92) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,(R Z7777 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z529,(R (R Z5227 u93 93) u109 109),Z529,Z529⟩,⟨Z1320,(R (R Z5801 u63 63) u127 127),Z1320,Z1320⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z6915 u116 116),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3644⟩,⟨⟨(R u7 Z710 7),(R Z5394 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1657 u92 92),Z5972,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2672,(R Z7276 u116 116),Z2672,Z2672⟩,(R Z4470 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4883,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z950 84),(R Z5572 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1876,Z6328,Z1876,Z1876⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z7645 u28 28) u92 92),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z4996,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),Z5700,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,Z6632,Z2196,Z2196⟩,⟨Z3447,(R (R Z7813 u108 108) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z561,(R (R Z5284 u63 63) u127 127),Z561,Z561⟩,⟨Z1384,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1384,Z1384⟩,⟨(R u57 Z2509 57),(R Z6978 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3703⟩,⟨⟨Z781,(R (R Z5427 u93 93) u117 117),Z781,Z781⟩,⟨(R u65 Z1703 65),Z6040,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2826,(R (R Z7413 u28 28) u92 92),Z2826,Z2826⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4791 u109 109),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z817 1),(R Z5481 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,(R (R Z6132 u28 28) u92 92),Z1787,Z1787⟩,⟨Z2897,(R (R Z7481 u104 104) u116 116),Z2897,Z2897⟩⟩,⟨⟨Z247,Z4935,Z247,Z247⟩,⟨Z1046,(R (R Z5604 u102 102) u117 117),Z1046,Z1046⟩,⟨Z1977,Z6428,Z1977,Z1977⟩,⟨Z3319,(R (R Z7738 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z443,(R Z5030 u109 109),Z443,Z443⟩,⟨(R u84 Z1215 84),(R Z5735 u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2259,(R (R Z6738 u28 28) u92 92),Z2259,Z2259⟩,Z3527⟩,⟨⟨Z621,(R Z5328 u93 93),Z621,Z621⟩,⟨Z1553,(R (R Z5846 u63 63) u127 127),Z1553,Z1553⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R (R Z7132 u28 28) u92 92) u104 104),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4838 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,(R Z5503 u117 117),Z884,Z884⟩,⟨Z1818,Z6208,Z1818,Z1818⟩,⟨(R u121 Z2955 121),(R (R (R Z7529 u28 28) u92 92) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4958 u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,Z5640,Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R (R Z6496 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3355,(R (R (R (R Z7759 u28 28) u92 92) u104 104) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z5050 u63 63) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u57 Z1245 57),(R (R (R Z5752 u63 63) u102 102) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6851 u104 104),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3611⟩,⟨⟨Z679,(R Z5367 u102 102),Z679,Z679⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5864 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2657,(R (R Z7251 u28 28) u92 92),Z2657,Z2657⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4869,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,(R (R (R (R Z5541 u63 63) u93 93) u102 102) u127 127),Z908,Z908⟩,⟨Z1835,Z6272,Z1835,Z1835⟩,⟨(R u57 Z3034 57),(R Z7610 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4980 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z5678,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6568 u28 28) u92 92),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3415,Z7781,Z3415,Z3415⟩⟩,⟨⟨Z543,Z5238,Z543,Z543⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R Z5810 u63 63) u127 127),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6934,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3651⟩,⟨⟨(R u7 Z719 7),Z5403,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5988,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2680,(R (R Z7288 u108 108) u116 116),Z2680,Z2680⟩,(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4888 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z969,(R (R Z5577 u93 93) u117 117),Z969,Z969⟩,⟨Z1893,Z6348,Z1893,Z1893⟩,⟨(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122),(R (R Z7651 u28 28) u92 92),(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122),(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5001 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R (R Z5706 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2228,(R Z6648 u116 116),Z2228,Z2228⟩,⟨Z3472,(R (R Z7825 u104 104) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z573,Z5296,Z573,Z573⟩,⟨(R Z1389 u92 92),(R (R (R Z5827 u63 63) u109 109) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u57 Z2524 57),(R (R Z6992 u28 28) u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3732⟩,⟨⟨Z796,(R (R Z5442 u63 63) u127 127),Z796,Z796⟩,⟨Z1718,Z6056,Z1718,Z1718⟩,⟨Z2838,(R (R Z7444 u28 28) u92 92),Z2838,Z2838⟩,(R Z4740 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4805 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1793,(R Z6152 u104 104),Z1793,Z1793⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7488 u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z269,(R Z4941 u102 102),Z269,Z269⟩,⟨(R (R Z1072 u69 69) u117 117),Z5622,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u7 Z1987 7),(R Z6444 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3323,(R (R Z7742 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R Z462 u42 42),(R Z5034 u109 109),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1221 84),(R Z5740 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2263 u42 42),(R (R Z6808 u28 28) u92 92),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3547⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),Z5343,(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1574,(R (R Z5851 u63 63) u127 127),Z1574,Z1574⟩,⟨(R (R Z2612 u116 116) u122 122),Z7173,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4847,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),(R (R Z5508 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1822,Z6224,Z1822,Z1822⟩,⟨(R u121 Z2959 121),(R (R Z7588 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4963,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,(R (R Z5652 u63 63) u127 127),Z1114,Z1114⟩,⟨Z2044,(R Z6516 u104 104),Z2044,Z2044⟩,⟨Z3373,(R (R (R Z7763 u28 28) u92 92) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z493,(R (R Z5055 u63 63) u127 127),Z493,Z493⟩,⟨(R u121 Z1271 121),(R (R Z5792 u109 109) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2401,(R (R Z6874 u104 104) u108 108),Z2401,Z2401⟩,Z3616⟩,⟨⟨Z690,(R Z5371 u102 102),Z690,Z690⟩,⟨Z1641,(R (R Z5868 u63 63) u127 127),Z1641,Z1641⟩,⟨(R Z2662 u116 116),(R (R Z7256 u28 28) u92 92),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3997⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,(R (R (R Z5558 u63 63) u93 93) u127 127),Z917,Z917⟩,⟨Z1839,(R Z6288 u116 116),Z1839,Z1839⟩,⟨(R u121 Z3058 121),(R (R Z7625 u104 104) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4985,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),(R Z6584 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3425,(R Z7791 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z547,Z5256,Z547,Z547⟩,⟨Z1341,Z5814,Z1341,Z1341⟩,⟨Z2461,(R Z6941 u104 104),Z2461,Z2461⟩,Z3663⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1675 1),Z6008,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2738,(R (R Z7322 u28 28) u92 92),Z2738,Z2738⟩,(R Z4631 u109 109)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4893 u63 63) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1008 84),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1918 u102 102) u109 109) u117 117),(R (R Z6364 u28 28) u92 92),(R (R (R Z1918 u102 102) u109 109) u117 117),(R (R (R Z1918 u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3201 126),(R (R Z7688 u28 28) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z5007 u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1184,(R Z5719 u102 102),Z1184,Z1184⟩,⟨(R Z2236 u108 108),Z6664,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3491,Z7831,Z3491,Z3491⟩⟩,⟨⟨(R Z593 u92 92),Z5300,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1393,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1393,Z1393⟩,⟨(R u121 Z2547 121),(R (R (R Z6997 u28 28) u92 92) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩,⟨⟨Z800,(R (R Z5456 u102 102) u109 109),Z800,Z800⟩,⟨Z1735,Z6076,Z1735,Z1735⟩,⟨(R Z2851 u63 63),(R (R (R Z7449 u28 28) u92 92) u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4818 u93 93) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R (R Z5493 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1799,Z6176,Z1799,Z1799⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7510 u116 116),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z290,Z4947,Z290,Z290⟩,⟨Z1076,(R Z5629 u109 109),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z6460,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3328,(R (R (R Z7746 u28 28) u92 92) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u106 Z476 106),(R Z5038 u117 117),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u84 Z1225 84),(R Z5744 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2268 u42 42),(R (R Z6842 u28 28) u92 92),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3566⟩,⟨⟨Z653,Z5356,Z653,Z653⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5855,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2623,Z7193,Z2623,Z2623⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4852 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z899,(R (R (R Z5520 u63 63) u93 93) u127 127),Z899,Z899⟩,⟨Z1826,Z6240,Z1826,Z1826⟩,⟨(R u121 Z2963 121),(R (R (R Z7592 u28 28) u92 92) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4970 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1123,(R Z5657 u102 102),Z1123,Z1123⟩,⟨Z2054,Z6532,Z2054,Z2054⟩,⟨Z3382,(R (R Z7767 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z517,Z5213,Z517,Z517⟩,⟨Z1288,Z5796,Z1288,Z1288⟩,⟨(R Z2425 u63 63),Z6902,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3635⟩,⟨⟨(R Z702 u110 110),Z5384,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1653 u92 92),Z5956,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2667,(R Z7261 u108 108),Z2667,Z2667⟩,Z4421⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4879 u109 109) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R (R Z5563 u93 93) u109 109),Z943,Z943⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6308,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7633 u28 28) u92 92),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4991 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z5695,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6600,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3437,(R Z7801 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z553,(R Z5266 u102 102),Z553,Z553⟩,⟨(R Z1365 u28 28),(R Z5818 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),(R Z6955 u108 108),(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,Z3691⟩,⟨⟨Z774,(R (R Z5420 u93 93) u102 102),Z774,Z774⟩,⟨(R u65 Z1695 65),(R Z6024 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2813 126),(R (R (R Z7360 u28 28) u92 92) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R (R Z4647 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨Z185,Z4901,Z185,Z185⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5589,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z1925,(R Z6384 u104 104),Z1925,Z1925⟩,⟨(R u126 Z3301 126),(R (R (R Z7695 u28 28) u92 92) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5011 u63 63) u102 102) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),(R (R (R Z5724 u63 63) u102 102) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2240 u108 108),(R Z6680 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3501,(R (R Z7843 u104 104) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z5310,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2564,(R Z7018 u108 108),Z2564,Z2564⟩,Z3780⟩,⟨⟨Z804,(R (R Z5460 u102 102) u117 117),Z804,Z804⟩,⟨(R u106 Z1746 106),(R Z6096 u116 116),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7454,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4768⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4786,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z809 u79 79),Z5475,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R Z1761 u102 102),Z6120,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2884,(R Z7459 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4931,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,(R Z5601 u102 102),Z1032,Z1032⟩,⟨Z1937,(R (R Z6412 u28 28) u92 92),Z1937,Z1937⟩,⟨(R u126 Z3306 126),(R (R Z7735 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z431 65),Z5026,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1209 84),(R (R (R (R Z5731 u63 63) u102 102) u109 109) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2250,(R Z6704 u116 116),Z2250,Z2250⟩,⟨Z3519,(R (R Z7851 u108 108) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z615,Z5325,Z615,Z615⟩,⟨(R u126 Z1545 126),(R (R Z5842 u63 63) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7072 u28 28) u92 92),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,(R Z5499 u117 117),Z864,Z864⟩,⟨Z1815,(R (R Z6196 u28 28) u92 92),Z1815,Z1815⟩,⟨(R u57 Z2947 57),(R (R (R Z7526 u28 28) u92 92) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4954,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5637 u63 63) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z6484,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3351,(R (R (R Z7754 u28 28) u92 92) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u106 Z481 106),(R (R Z5046 u63 63) u127 127),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1235,(R (R (R (R Z5749 u63 63) u102 102) u117 117) u127 127),Z1235,Z1235⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z6847 u28 28) u92 92),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3589⟩,⟨⟨Z663,(R Z5364 u102 102),Z663,Z663⟩,⟨Z1614,(R (R Z5861 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2652,Z7220,Z2652,Z2652⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4857 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z905 84),(R (R Z5536 u93 93) u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1831,Z6260,Z1831,Z1831⟩,⟨(R u57 Z3022 57),Z7598,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z334,(R Z4976 u93 93),Z334,Z334⟩,⟨Z1128,(R (R (R Z5662 u63 63) u102 102) u127 127),Z1128,Z1128⟩,⟨(R u57 Z2097 57),(R (R (R Z6556 u28 28) u92 92) u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3390,(R Z7778 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z535,(R (R Z5231 u93 93) u117 117),Z535,Z535⟩,⟨Z1322,Z5804,Z1322,Z1322⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6916,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3645⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1658 u92 92),Z5976,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2674,Z7277,Z2674,Z2674⟩,Z4485⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4884,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z952 84),(R (R Z5573 u93 93) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1879,(R Z6332 u104 104),Z1879,Z1879⟩,⟨(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z7648 u28 28) u92 92) u108 108),(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z3119 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),Z4997,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R (R Z5701 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,(R Z6636 u104 104),Z2198,Z2198⟩,⟨Z3469,(R Z7817 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z564,(R Z5290 u109 109),Z564,Z564⟩,⟨Z1385,(R Z5823 u109 109),Z1385,Z1385⟩,⟨(R u57 Z2512 57),(R Z6980 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3725⟩,⟨⟨Z782,(R Z5428 u93 93),Z782,Z782⟩,⟨(R u65 Z1704 65),Z6044,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2828,(R Z7421 u116 116),Z2828,Z2828⟩,Z4735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4796,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R Z5482 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,Z6136,Z1788,Z1788⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7482 u104 104),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z259,(R (R Z4936 u63 63) u127 127),Z259,Z259⟩,⟨Z1047,(R (R (R Z5607 u63 63) u102 102) u127 127),Z1047,Z1047⟩,⟨(R u7 Z1981 7),(R Z6432 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3320,(R (R (R Z7739 u28 28) u92 92) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z446,(R Z5031 u109 109),Z446,Z446⟩,⟨Z1217,(R Z5736 u102 102),Z1217,Z1217⟩,⟨Z2260,(R (R Z6754 u28 28) u92 92),Z2260,Z2260⟩,Z3528⟩,⟨⟨Z623,(R (R Z5332 u93 93) u109 109),Z623,Z623⟩,⟨Z1554,(R Z5847 u117 117),Z1554,Z1554⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R (R Z7133 u28 28) u92 92) u108 108),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3824⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4840,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z885 u20 20),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1819,Z6212,Z1819,Z1819⟩,⟨(R u121 Z2956 121),(R (R Z7530 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4959,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1108,(R (R Z5642 u63 63) u127 127),Z1108,Z1108⟩,⟨(R Z2024 u104 104),Z6500,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3357,(R (R (R Z7760 u28 28) u92 92) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u106 Z485 106),(R Z5051 u117 117),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u57 Z1248 57),(R Z5789 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6864 u104 104),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3613⟩,⟨⟨Z680,(R Z5368 u102 102),Z680,Z680⟩,⟨Z1634,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1634,Z1634⟩,⟨Z2658,(R (R (R Z7252 u28 28) u92 92) u104 104),Z2658,Z2658⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4870,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,(R (R Z5551 u93 93) u109 109),Z909,Z909⟩,⟨Z1836,(R Z6276 u104 104),Z1836,Z1836⟩,⟨(R u121 Z3046 121),(R Z7614 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4982,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),(R (R Z5679 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6572,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3417,(R Z7785 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z544 u79 79),(R Z5243 u117 117),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5811 u117 117),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2454,Z6937,Z2454,Z2454⟩,Z3656⟩,⟨⟨(R u7 Z720 7),(R (R Z5407 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1668 1),(R (R Z5992 u28 28) u92 92),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2683,(R Z7289 u108 108),Z2683,Z2683⟩,(R (R (R Z4551 u63 63) u102 102) u127 127)⟩⟩,⟨⟨⟨Z163,Z4889,Z163,Z163⟩,⟨(R u84 Z997 84),(R Z5578 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1894,Z6352,Z1894,Z1894⟩,⟨(R u126 Z3195 126),(R Z7658 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5003 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R (R Z5707 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2232,Z6652,Z2232,Z2232⟩,⟨Z3475,(R (R Z7828 u108 108) u116 116),Z3475,Z3475⟩⟩,⟨⟨Z574,(R (R Z5297 u63 63) u127 127),Z574,Z574⟩,⟨(R Z1390 u92 92),(R (R Z5828 u109 109) u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u121 Z2535 121),(R (R Z6993 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3742⟩,⟨⟨Z797,(R Z5443 u102 102),Z797,Z797⟩,⟨Z1724,Z6060,Z1724,Z1724⟩,⟨Z2848,(R (R Z7446 u28 28) u92 92),Z2848,Z2848⟩,Z4742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4810,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z5488,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1794,Z6160,Z1794,Z1794⟩,⟨(R Z2926 u116 116),(R (R Z7491 u28 28) u92 92),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z270,Z4943,Z270,Z270⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z5624 u63 63) u127 127),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1990 7),Z6448,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3325,(R (R (R Z7743 u28 28) u92 92) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u106 Z470 106),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1222,(R Z5741 u102 102),Z1222,Z1222⟩,⟨(R Z2264 u42 42),(R (R Z6839 u28 28) u92 92),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3550⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5344 u109 109),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R Z1578 u63 63),(R (R Z5852 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2613,(R (R Z7178 u28 28) u92 92),Z2613,Z2613⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4848 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),(R Z5509 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1823,(R Z6228 u116 116),Z1823,Z1823⟩,⟨(R u121 Z2960 121),(R (R Z7589 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4964,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1118,(R Z5654 u102 102),Z1118,Z1118⟩,⟨Z2047,(R Z6520 u108 108),Z2047,Z2047⟩,⟨Z3375,(R (R (R (R Z7764 u28 28) u92 92) u108 108) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z503,(R (R Z5056 u63 63) u127 127),Z503,Z503⟩,⟨(R u121 Z1276 121),(R Z5793 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2402,(R (R Z6876 u104 104) u116 116),Z2402,Z2402⟩,Z3619⟩,⟨⟨Z692,(R (R (R Z5372 u63 63) u102 102) u127 127),Z692,Z692⟩,⟨Z1642,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1642,Z1642⟩,⟨(R Z2663 u116 116),Z7258,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4017 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4875 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R (R Z5559 u93 93) u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1848,Z6292,Z1848,Z1848⟩,⟨(R u121 Z3059 121),(R Z7630 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4986,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),Z5691,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u106 Z2171 106),(R Z6588 u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3427,(R Z7796 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z548,(R Z5261 u102 102),Z548,Z548⟩,⟨Z1358,(R (R Z5815 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2463,(R Z6944 u116 116),Z2463,Z2463⟩,Z3670⟩,⟨⟨Z758,Z5415,Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z6012 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R (R Z7357 u28 28) u92 92) u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4633 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4895,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R (R Z5585 u63 63) u93 93) u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117),Z6368,(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3203 126),(R (R (R Z7692 u28 28) u92 92) u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5008 u102 102) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1191,(R Z5720 u102 102),Z1191,Z1191⟩,⟨(R Z2237 u108 108),(R Z6668 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3493,(R Z7832 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z5302 u63 63) u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1461,(R (R Z5832 u109 109) u117 117),Z1461,Z1461⟩,⟨(R u121 Z2548 121),(R (R Z6998 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763⟩,⟨⟨Z801,(R Z5457 u102 102),Z801,Z801⟩,⟨(R Z1738 u42 42),Z6080,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2857,(R (R Z7450 u28 28) u92 92),Z2857,Z2857⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4819 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z5494,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1805,Z6180,Z1805,Z1805⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7518 u108 108),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R Z294 u69 69),Z4949,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1077,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z6468,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3333,(R (R (R Z7749 u28 28) u92 92) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z477,Z5040,Z477,Z477⟩,⟨(R u84 Z1226 84),(R Z5745 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 Z2297 46),(R (R (R Z6843 u28 28) u92 92) u104 104),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3568⟩,⟨⟨Z654,Z5358,Z654,Z654⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5856 u63 63) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2632,Z7196,Z2632,Z2632⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4853 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),(R Z5529 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1827,Z6244,Z1827,Z1827⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R (R Z7593 u28 28) u92 92) u108 108),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4971 u93 93) u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1124,(R Z5658 u102 102),Z1124,Z1124⟩,⟨Z2055,(R (R Z6536 u28 28) u92 92),Z2055,Z2055⟩,⟨Z3384,(R (R (R Z7768 u28 28) u92 92) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z518,Z5219,Z518,Z518⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5797,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2426 u63 63),(R (R Z6907 u28 28) u92 92),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3637⟩,⟨⟨(R Z703 u110 110),(R (R Z5389 u63 63) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1654 u92 92),Z5960,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2668,Z7262,Z2668,Z2668⟩,Z4441⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4880 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z945 84),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R Z6312 u28 28) u92 92),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7639 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4993,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),Z5696,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6604,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3441,(R Z7806 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z555,(R (R (R Z5267 u63 63) u102 102) u127 127),Z555,Z555⟩,⟨Z1378,(R (R Z5819 u109 109) u117 117),Z1378,Z1378⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6957 u116 116),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3692⟩,⟨⟨Z777,(R Z5422 u93 93),Z777,Z777⟩,⟨(R u65 Z1698 65),Z6028,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2816 126),(R Z7366 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4902 u63 63) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5592,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u46 Z1926 46),Z6392,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 Z3302 126),(R (R Z7696 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5021 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),(R (R Z5727 u102 102) u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2241,(R (R Z6684 u104 104) u116 116),Z2241,Z2241⟩,⟨Z3503,(R (R (R Z7844 u104 104) u108 108) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R (R Z5311 u63 63) u127 127),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R u126 Z1539 126),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2576,(R Z7020 u116 116),Z2576,Z2576⟩,Z3783⟩,⟨⟨(R Z805 u79 79),(R Z5461 u102 102),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u106 Z1752 106),Z6100,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7455,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4770 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33095 ok33095)
