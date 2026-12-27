import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s11141 : Store4 := (node (node (node (node (node (lf 1204357) (lf 1974473) (lf 81373255860236) (lf 1204357)) (node (lf 12953329817) (lf 140754603131118) (lf 12953329817) (lf 12953329817)) (node (lf 12953559227) (lf 3219847) (lf 12953559227) (lf 12953559227)) (node (lf 1712209) (lf 9150422830154240180278) (lf 1712209) (lf 1712209))) (node (node (lf 1695919) (lf 8523735143) (lf 1695919) (lf 1695919)) (node (lf 129754989961356) (lf 3547567) (lf 129754989961356) (lf 129754989961356)) (node (lf 105015911309487) (lf 2031736) (lf 105015911309487) (lf 105015911309487)) (node (lf 66526426882121) (lf 9150666024534118629430) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 14429905049) (lf 1666396739890462770) (lf 14429905049) (lf 14429905049)) (node (lf 12550824083) (lf 3391803) (lf 12550824083) (lf 12550824083)) (node (lf 13624713411) (lf 9372062965723380514840) (lf 13624713411) (lf 13624713411)) (node (lf 17181638864) (lf 126456722931776) (lf 17181638864) (lf 17181638864))) (node (node (lf 2214813717) (lf 17114783975) (lf 2214813717) (lf 2214813717)) (node (lf 1581237) (lf 3391851) (lf 1581237) (lf 1581237)) (node (lf 14564335817) (lf 9372062976718496792620) (lf 14564335817) (lf 14564335817)) (node (lf 1612353545167495266) (lf 136353804124246) (lf 1612353545167495266) (lf 1612353545167495266)))) (node (node (node (lf 1597587) (lf 199018987405354) (lf 8781623037976501747732) (lf 1597587)) (node (lf 6778429485) (lf 17249067257) (lf 6778429485) (lf 6778429485)) (node (lf 12685058221) (lf 3408255) (lf 12685058221) (lf 12685058221)) (node (lf 1712273) (lf 109963377180726) (lf 1712273) (lf 1712273))) (node (node (lf 1220755) (lf 140203773452495) (lf 1220755) (lf 1220755)) (node (lf 7583834157) (lf 3490073) (lf 7583834157) (lf 7583834157)) (node (lf 140200551866527) (lf 98966247473176) (lf 140200551866527) (lf 140200551866527)) (node (lf 14564384969) (lf 109963645616186) (lf 14564384969) (lf 14564384969))) (node (node (lf 117659959230610) (lf 1728691) (lf 117659959230610) (lf 117659959230610)) (node (lf 12685058197) (lf 3375425) (lf 12685058197) (lf 12685058197)) (node (lf 1613893) (lf 102266124582956) (lf 1613893) (lf 1613893)) (node (lf 140751985574048) (lf 9371972915721065496640) (lf 140751985574048) (lf 140751985574048))) (node (node (lf 1279039888104259596) (lf 2039929) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 2040001) (lf 3457393) (lf 2040001) (lf 2040001)) (node (lf 1663171) (lf 8855274923874838855732) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 136354743648356) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 17985536013) (lf 16175177901) (lf 17985536013) (lf 17985536013)) (node (lf 163831125213227) (lf 17249018097) (lf 163831125213227) (lf 163831125213227)) (node (lf 69823350956091) (lf 1409068) (lf 69823350956091) (lf 69823350956091)) (node (lf 14430134467) (lf 126456051843126) (lf 14430134467) (lf 14430134467))) (node (node (lf 1269907) (lf 1080995317645164718) (lf 1269907) (lf 1269907)) (node (lf 3959873587) (lf 3211569) (lf 3959873587) (lf 3959873587)) (node (lf 9371810785588751548590) (lf 109961363914776) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 16711884953) (lf 131953878499386) (lf 16711884953) (lf 16711884953))) (node (node (lf 153937533730841) (lf 8121147479) (lf 153937533730841) (lf 153937533730841)) (node (lf 1396180759832092722) (lf 3547567) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 15369543813) (lf 117659287601196) (lf 15369543813) (lf 15369543813)) (node (lf 15369789635) (lf 125357748158536) (lf 15369789635) (lf 15369789635))) (node (node (lf 1302683) (lf 25233924184) (lf 1302683) (lf 1302683)) (node (lf 34638576050203) (lf 3252619) (lf 34638576050203) (lf 34638576050203)) (node (lf 129756332376204) (lf 117659824472116) (lf 129756332376204) (lf 129756332376204)) (node (lf 1892581) (lf 139653412798566) (lf 1892581) (lf 1892581)))) (node (node (node (lf 1433745) (lf 1957999) (lf 1433745) (lf 1433745)) (node (lf 102266259726498) (lf 2105537) (lf 102266259726498) (lf 102266259726498)) (node (lf 140200686117051) (lf 1638472) (lf 140200686117051) (lf 140200686117051)) (node (lf 1540295949653041234) (lf 8855401025763917086774) (lf 1540295949653041234) (lf 1540295949653041234))) (node (node (lf 3556974613) (lf 17248952529) (lf 3556974613) (lf 3556974613)) (node (lf 12550856883) (lf 3359031) (lf 12550856883) (lf 12550856883)) (node (lf 1581121) (lf 131951596797976) (lf 1581121) (lf 1581121)) (node (lf 1654938) (lf 9372062984415078187066) (lf 1654938) (lf 1654938))) (node (node (lf 102815008776339) (lf 7986798679) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953510041) (lf 3391845) (lf 12953510041) (lf 12953510041)) (node (lf 117661570236610) (lf 136350985551916) (lf 117661570236610) (lf 117661570236610)) (node (lf 1876069) (lf 139651399532616) (lf 1876069) (lf 1876069))) (node (node (lf 4362346521) (lf 17181802684) (lf 4362346521) (lf 4362346521)) (node (lf 105015911276699) (lf 3449251) (lf 105015911276699) (lf 105015911276699)) (node (lf 1712335) (lf 136351522422836) (lf 1712335) (lf 1712335)) (node (lf 1974501) (lf 9150666049822886068324) (lf 1974501) (lf 1974501))))) (node (node (node (node (lf 1335429) (lf 2040009) (lf 104463537258516) (lf 1335429)) (node (lf 12953329809) (lf 1153061708850118846) (lf 12953329809) (lf 12953329809)) (node (lf 12685107381) (lf 3416479) (lf 12685107381) (lf 12685107381)) (node (lf 1712335) (lf 105565330604086) (lf 1712335) (lf 1712335))) (node (node (lf 113261375897744) (lf 140203907735783) (lf 113261375897744) (lf 113261375897744)) (node (lf 12819226795) (lf 3383707) (lf 12819226795) (lf 12819226795)) (node (lf 105015911309471) (lf 2080894) (lf 105015911309471) (lf 105015911309471)) (node (lf 48934106505241) (lf 9372062982216054931510) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 14429905043) (lf 2023651) (lf 14429905043) (lf 14429905043)) (node (lf 169328347856916) (lf 3440955) (lf 169328347856916) (lf 169328347856916)) (node (lf 1663171) (lf 98967589650476) (lf 1663171) (lf 1663171)) (node (lf 14497218720) (lf 131954281152576) (lf 14497218720) (lf 14497218720))) (node (node (lf 270363) (lf 17114783959) (lf 270363) (lf 270363)) (node (lf 1482905) (lf 3441003) (lf 1482905) (lf 1482905)) (node (lf 1663051) (lf 100067638165556) (lf 1663051) (lf 1663051)) (node (lf 1612353545167495266) (lf 139652339056726) (lf 1612353545167495266) (lf 1612353545167495266)))) (node (node (node (lf 1597603) (lf 199018987208746) (lf 7674701306558673305632) (lf 1597603)) (node (lf 19596607532) (lf 17249067249) (lf 19596607532) (lf 19596607532)) (node (lf 864795044787683500) (lf 3441023) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 16174948497) (lf 9371846809433940754486) (lf 16174948497) (lf 16174948497))) (node (node (lf 10403094675) (lf 140203773452463) (lf 10403094675) (lf 10403094675)) (node (lf 20401618988) (lf 3391773) (lf 20401618988) (lf 20401618988)) (node (lf 140200551833775) (lf 100065759117336) (lf 140200551833775) (lf 140200551833775)) (node (lf 16711885015) (lf 117660227125306) (lf 16711885015) (lf 16711885015))) (node (node (lf 117659959279768) (lf 135255098540210) (lf 117659959279768) (lf 117659959279768)) (node (lf 103366241173652) (lf 3408193) (lf 103366241173652) (lf 103366241173652)) (node (lf 21743861829) (lf 8855274919476792344620) (lf 21743861829) (lf 21743861829)) (node (lf 6913040483) (lf 9150666030031676768320) (lf 6913040483) (lf 6913040483))) (node (node (lf 10805829787) (lf 206716307161176) (lf 10805829787) (lf 10805829787)) (node (lf 2039961) (lf 3482023) (lf 2039961) (lf 2039961)) (node (lf 14027415749) (lf 105565196386356) (lf 14027415749) (lf 14027415749)) (node (lf 1958119) (lf 139653278580836) (lf 1958119) (lf 1958119)))) (node (node (node (lf 11610988677) (lf 1941733) (lf 11610988677) (lf 11610988677)) (node (lf 102816082665643) (lf 2105593) (lf 102816082665643) (lf 102816082665643)) (node (lf 69823350956087) (lf 1490998) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728707) (lf 131953610063926) (lf 1728707) (lf 1728707))) (node (node (lf 1466515) (lf 7584211025) (lf 1466515) (lf 1466515)) (node (lf 12550840499) (lf 3391797) (lf 12550840499) (lf 12550840499)) (node (lf 9371810785588751548574) (lf 117657945423896) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1117012018962432152) (lf 136351925076026) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 1319065) (lf 8121147447) (lf 1319065) (lf 1319065)) (node (lf 170432221601842) (lf 3227973) (lf 170432221601842) (lf 170432221601842)) (node (lf 1026930679425286276) (lf 125355869110316) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369789603) (lf 126457259802696) (lf 15369789603) (lf 15369789603))) (node (node (lf 12819095707) (lf 2040025) (lf 12819095707) (lf 12819095707)) (node (lf 1414164371814629418) (lf 3375481) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 129755929673868) (lf 125356405981236) (lf 129755929673868) (lf 129755929673868)) (node (lf 1974503) (lf 136355548954736) (lf 1974503) (lf 1974503)))) (node (node (node (lf 1695889) (lf 7584211047) (lf 1695889) (lf 1695889)) (node (lf 368683) (lf 3449251) (lf 368683) (lf 368683)) (node (lf 140200686117047) (lf 1753174) (lf 140200686117047) (lf 140200686117047)) (node (lf 14564384979) (lf 9150611981338590085174) (lf 14564384979) (lf 14564384979))) (node (node (lf 83572884127876) (lf 1153054011731837136) (lf 83572884127876) (lf 83572884127876)) (node (lf 12282388643) (lf 3424567) (lf 12282388643) (lf 12282388643)) (node (lf 175926223028256) (lf 136349643374616) (lf 175926223028256) (lf 175926223028256)) (node (lf 14094516378) (lf 109964048269376) (lf 14094516378) (lf 14094516378))) (node (node (lf 12550660251) (lf 7986798647) (lf 12550660251) (lf 12550660251)) (node (lf 1499289) (lf 3359079) (lf 1499289) (lf 1499289)) (node (lf 126458200129730) (lf 139649520484396) (lf 126458200129730) (lf 126458200129730)) (node (lf 6778806341) (lf 125358687682646) (lf 6778806341) (lf 6778806341))) (node (node (lf 10805829785) (lf 2089087) (lf 10805829785) (lf 10805829785)) (node (lf 855787295844221098) (lf 3473785) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16040730831) (lf 139650057355316) (lf 16040730831) (lf 16040730831)) (node (lf 2040037) (lf 9150666050922397696102) (lf 2040037) (lf 2040037))))) (node (node (node (node (lf 1597573) (lf 1117024664420122824) (lf 118760007204926) (lf 1597573)) (node (lf 864779649745617040) (lf 140754603131070) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12685107373) (lf 3359103) (lf 12685107373) (lf 12685107373)) (node (lf 1712329) (lf 7896071254737473241142) (lf 1712329) (lf 1712329))) (node (node (lf 10805715085) (lf 140203907735759) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 3244301) (lf 16040452267) (lf 16040452267)) (node (lf 140200551866551) (lf 139654620758136) (lf 140200551866551) (lf 140200551866551)) (node (lf 66526426882073) (lf 105565599039546) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 100066162573458) (lf 2023635) (lf 100066162573458) (lf 100066162573458)) (node (lf 12685058227) (lf 3473723) (lf 12685058227) (lf 12685058227)) (node (lf 1728707) (lf 8855247897879028072492) (lf 1728707) (lf 1728707)) (node (lf 17181638816) (lf 136352327729216) (lf 17181638816) (lf 17181638816))) (node (node (lf 221205) (lf 17114783927) (lf 221205) (lf 221205)) (node (lf 2039989) (lf 3457387) (lf 2039989) (lf 2039989)) (node (lf 2703435) (lf 8855256909476329340980) (lf 2703435) (lf 2703435)) (node (lf 16040911075) (lf 126459138850916) (lf 16040911075) (lf 16040911075)))) (node (node (node (lf 106663500726404) (lf 199018181902378) (lf 8781505950983259668512) (lf 106663500726404)) (node (lf 1400875) (lf 2105599) (lf 1400875) (lf 1400875)) (node (lf 1564735) (lf 3473791) (lf 1564735) (lf 1564735)) (node (lf 1728595) (lf 117659958689846) (lf 1728595) (lf 1728595))) (node (node (lf 12013707411) (lf 1144046262788341966) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 3227941) (lf 3691421747) (lf 3691421747)) (node (lf 140200551833759) (lf 102264782405656) (lf 140200551833759) (lf 140200551833759)) (node (lf 14564384921) (lf 125356808634426) (lf 14564384921) (lf 14564384921))) (node (node (lf 117659959279762) (lf 8523817079) (lf 117659959279762) (lf 117659959279762)) (node (lf 1499191) (lf 3440961) (lf 1499191) (lf 1499191)) (node (lf 15369543875) (lf 105564659515436) (lf 15369543875) (lf 15369543875)) (node (lf 827491) (lf 9372062987713613070400) (lf 827491) (lf 827491))) (node (node (lf 1319071) (lf 25233924214) (lf 1319071) (lf 1319071)) (node (lf 1116998272919437464) (lf 3391859) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 15906513099) (lf 8486367063997741006900) (lf 15906513099) (lf 15906513099)) (node (lf 2023655) (lf 131956831289446) (lf 2023655) (lf 2023655)))) (node (node (node (lf 94567664820356) (lf 15906676909) (lf 94567664820356) (lf 94567664820356)) (node (lf 102815948431523) (lf 2105585) (lf 102815948431523) (lf 102815948431523)) (node (lf 69823216705591) (lf 1523770) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728659) (lf 136351656640566) (lf 1728659) (lf 1728659))) (node (node (lf 12013756563) (lf 202317723713616) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 3424565) (lf 12148170915) (lf 12148170915)) (node (lf 9371810785588751483038) (lf 125354526933016) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1720522) (lf 139650460008506) (lf 1720522) (lf 1720522))) (node (node (lf 14563942553) (lf 8523800679) (lf 14563942553) (lf 14563942553)) (node (lf 1499317) (lf 3244363) (lf 1499317) (lf 1499317)) (node (lf 15503909065) (lf 126455380754476) (lf 15503909065) (lf 15503909065)) (node (lf 15504007363) (lf 131954818023496) (lf 15504007363) (lf 15504007363))) (node (node (lf 1564831) (lf 2105581) (lf 1564831) (lf 1564831)) (node (lf 1414164371814629402) (lf 3408249) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 129756332327052) (lf 126455917625396) (lf 129756332327052) (lf 129756332327052)) (node (lf 2040039) (lf 139654083887216) (lf 2040039) (lf 2040039)))) (node (node (node (lf 1433759) (lf 8523751535) (lf 1433759) (lf 1433759)) (node (lf 368653) (lf 3482023) (lf 368653) (lf 368653)) (node (lf 140200686117039) (lf 1867876) (lf 140200686117039) (lf 140200686117039)) (node (lf 16577667287) (lf 9371972910223507357750) (lf 16577667287) (lf 16577667287))) (node (node (lf 98966248267922) (lf 811059) (lf 98966248267922) (lf 98966248267922)) (node (lf 12282388627) (lf 3522871) (lf 12282388627) (lf 12282388627)) (node (lf 12953559201) (lf 139648178307096) (lf 12953559201) (lf 12953559201)) (node (lf 17248755921) (lf 117660629778496) (lf 17248755921) (lf 17248755921))) (node (node (lf 12550627475) (lf 7986667575) (lf 12550627475) (lf 12550627475)) (node (lf 2039991) (lf 3424615) (lf 2039991) (lf 2039991)) (node (lf 126458200178888) (lf 8486529189186280128556) (lf 126458200178888) (lf 126458200178888)) (node (lf 195719848542276) (lf 126458199326806) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 12953329823) (lf 1720444884563640382) (lf 12953329823) (lf 12953329823)) (node (lf 855787295844221082) (lf 3506553) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1695947) (lf 9372026952319524274228) (lf 1695947) (lf 1695947)) (node (lf 1876169) (lf 9372063008604333998182) (lf 1876169) (lf 1876169))))) (node (node (node (node (lf 1335443) (lf 199018987405386) (lf 118757188632596) (lf 1335443)) (node (lf 124256760709283) (lf 140754603065534) (lf 124256760709283) (lf 124256760709283)) (node (lf 12953559213) (lf 3383707) (lf 12953559213) (lf 12953559213)) (node (lf 1974481) (lf 9150449851752004452406) (lf 1974481) (lf 1974481))) (node (node (lf 14027071633) (lf 140203907735727) (lf 14027071633) (lf 14027071633)) (node (lf 16040583343) (lf 3408153) (lf 16040583343) (lf 16040583343)) (node (lf 140200551866543) (lf 94568200896536) (lf 140200551866543) (lf 140200551866543)) (node (lf 66526426767385) (lf 9150449853951027707962) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 117658348617874) (lf 2023603) (lf 117658348617874) (lf 117658348617874)) (node (lf 12148170901) (lf 3522875) (lf 12148170901) (lf 12148170901)) (node (lf 1859779) (lf 100067101294636) (lf 1859779) (lf 1859779)) (node (lf 17181573280) (lf 139650862661696) (lf 17181573280) (lf 17181573280))) (node (node (lf 270357) (lf 16577781943) (lf 270357) (lf 270357)) (node (lf 1581209) (lf 3408241) (lf 1581209) (lf 1581209)) (node (lf 1695947) (lf 102266661453876) (lf 1695947) (lf 1695947)) (node (lf 1892579) (lf 131956697071716) (lf 1892579) (lf 1892579)))) (node (node (node (lf 13221601413) (lf 1974509) (lf 130854635290686) (lf 13221601413)) (node (lf 3959791659) (lf 17249067201) (lf 3959791659) (lf 3959791659)) (node (lf 35738356244535) (lf 3539327) (lf 35738356244535) (lf 35738356244535)) (node (lf 1761491) (lf 125356540198966) (lf 1761491) (lf 1761491))) (node (node (lf 14161191059) (lf 1144046262788341934) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 3195179) (lf 3959857203) (lf 3959857203)) (node (lf 7084410014100092207262) (lf 105563317338136) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14564270233) (lf 126456320278586) (lf 14564270233) (lf 14564270233))) (node (node (lf 1261056276323049492) (lf 8121147495) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 1396180759832092722) (lf 3522881) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 15369576645) (lf 109962706092076) (lf 15369576645) (lf 15369576645)) (node (lf 843875) (lf 117661166649416) (lf 843875) (lf 843875))) (node (node (lf 12819112095) (lf 206716307161176) (lf 12819112095) (lf 12819112095)) (node (lf 1531963) (lf 3424627) (lf 1531963) (lf 1531963)) (node (lf 129756332376260) (lf 109963242962996) (lf 129756332376260) (lf 129756332376260)) (node (lf 15504023753) (lf 136354877866086) (lf 15504023753) (lf 15504023753)))) (node (node (node (lf 1302673) (lf 1941677) (lf 1302673) (lf 1302673)) (node (lf 95669055742114) (lf 17248952513) (lf 95669055742114) (lf 95669055742114)) (node (lf 106115691405495) (lf 1572928) (lf 106115691405495) (lf 106115691405495)) (node (lf 1761367) (lf 139650191573046) (lf 1761367) (lf 1761367))) (node (node (lf 14161240211) (lf 16175177937) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 3522869) (lf 12148170899) (lf 12148170899)) (node (lf 9371810785588483047582) (lf 126454038577176) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1720474) (lf 9150620990736868098106) (lf 1720474) (lf 1720474))) (node (node (lf 1269787) (lf 8523800631) (lf 1269787) (lf 1269787)) (node (lf 1581239) (lf 3359063) (lf 1581239) (lf 1581239)) (node (lf 15503909059) (lf 131952938975276) (lf 15503909059) (lf 15503909059)) (node (lf 15504007331) (lf 136352864600136) (lf 15504007331) (lf 15504007331))) (node (node (lf 1318945) (lf 2105533) (lf 1318945) (lf 1318945)) (node (lf 105016045559963) (lf 3424633) (lf 105016045559963) (lf 105016045559963)) (node (lf 14027448523) (lf 131953475846196) (lf 14027448523) (lf 14027448523)) (node (lf 1892553) (lf 9150621013826612281444) (lf 1892553) (lf 1892553)))) (node (node (node (lf 1695903) (lf 69826572574823) (lf 1695903) (lf 1695903)) (node (lf 129754989961386) (lf 3514795) (lf 129754989961386) (lf 129754989961386)) (node (lf 140200686117023) (lf 1884262) (lf 140200686117023) (lf 140200686117023)) (node (lf 1777753) (lf 9150620988537844842550) (lf 1777753) (lf 1777753))) (node (node (lf 98966248267908) (lf 679987) (lf 98966248267908) (lf 98966248267908)) (node (lf 12550824099) (lf 3359035) (lf 12550824099) (lf 12550824099)) (node (lf 1614019) (lf 9150666008041444212760) (lf 1614019) (lf 1614019)) (node (lf 14564335777) (lf 125357211287616) (lf 14564335777) (lf 14564335777))) (node (node (lf 102265185853586) (lf 17114800375) (lf 102265185853586) (lf 102265185853586)) (node (lf 16711606425) (lf 3457383) (lf 16711606425) (lf 16711606425)) (node (lf 1646665) (lf 8855464070661142249516) (lf 1646665) (lf 1646665)) (node (lf 129757741859012) (lf 131955757547606) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 10805780625) (lf 140204310388927) (lf 10805780625) (lf 10805780625)) (node (lf 846779546229620890) (lf 3539321) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16040714443) (lf 102266795671606) (lf 16040714443) (lf 16040714443)) (node (lf 2040049) (lf 9372063014101892137072) (lf 2040049) (lf 2040049))))))
set_option maxRecDepth 524288 in
private def p11141 : Prog := (q (q (ReplayFast.packedGroup 6 0x2f605a80b7001902ee05d80bd00190e1e1d38115070d0ede11083b6896312c41e244b5874a04541c14381822604441c0402d805a00bc125448582221212151c1130545068e1f1833d03460f62259c1a5067112c61de81a5065d12be1a781a7064d12b60d3833289570d440d2832689530d440d0834e87c30f8419d81a307ad04fe09f815a894f0734103443184360782178c28d038109f608982f104f903ee0c28430814b049c05280fa83af06240c1802283ab07540eb44a5841e05d21afc28b06bd127610e848989120b360e6820881870b3406142a785660a9a14bc10d011a0a5a248c163029205ba07fc21d04f9028e07f80a301f911fe131844a88bb117413640cf84ae033a05fc0bf01f5117e0bf841a83a7073c10d8208818303f405fc0bf01820032043c1d3010d0e16129825107090296052828288970a3c08c82848843073c110842108c5036606c804688370a2424e425b820211fc147825a87d300e403c829a85c7106c13542ad8442126417084628553083c0a342918422051a137c45f03b9082e107820a84b70464156420b83f2082a111c1a104dd082e10582e309220a2c2258219092e088c0b183e906160a4407b81b7031a126c05682a901120f940e7825a85530d4c1aa81cd04b7096c154449b868e02241c743e982c60fa4252405b80b604a40db824505090fa604483e507d2073c24d44a586a60d641aa81cd0937126c224820685c7082c22582190446058c1ba81cf040e0b8c17b822306ea126c0ff837884df128c13742db85b60bca251c2fb05be0782154c2a9040d112e145848f0502091422581b6841707e424881ff052a061c0e0819f02c6128c25284a7041602241f4420b849a09bc17a82bd0476086404d820a894f0d64126826f05ea0af424c81f306a91296251837905920bd415e849903e60dd2251c37b06b602241f544a1830e071a24fc1870381127612f82808937093c1364499839e08841034117820202e408b80fc8833041414a84188537044c14d405d832a01740db4497824a099414242f185e20c3a156c2ad05091256144830a88b7044c22d427d84ae044c13e4465851a1192212c42f084a10b2117c24f045e11ba14dc29b05dd11fe08c847e8927087411083ec8923041422c447f851e11fa247c28b050d123610d83f089170874151448985ca0c3413e42a985520b8a243c0810365121610f8462890701ac011447f850e0a14130822c8617097c14242d184aa11fa15dc28d03890a5e059829684470a2c11142ad848e03ea14bc10301f508f6000800902a508be224826e845b05fc052823083af075c0064147852e08ea09ac135028e04ba010c22d004208ba067c21f04fa0c2c15d82d1019e08f40f142a5801e0052045c2a5055a022a0dec1bd04f11206047841088ff087c0f0447d843e044c231447b853209e409e81c4860b094c18282ee88f30a6c21742d5820609e2169c0b902cb041407e414b82ca052c16982d4804b009400a4477857e09c223ac0830312071a239c37300720cd2238c10104f1088e111846584c20a0220ec299083907760e681dc8237099408d846488df086c0e7820688db044c09d446b84320a1a234c0ad0072030a233c1150265097612e80d083cb079412542c585ca0b12150c2530541119614782848543034413782a105fd118e12a827c88c301bc011445f883609b222ec4490411116e15f8412855f0a3414040ab83aa099c125409181560abc048404d80e200c402644218412043404680fa859b1084166403f831e06da01ec03f000200f209bc21d04f9028e051813685230a4413c4459852a09e222bc0ad0226034222ac14f02e9114e12281b488a3041413c444f844e008a15fc2bf027511360538230889703dc13c444985ee0b8a106c1cd0419111e0bf8230888b01c4018805e8887063c0da4441805610fe035805e806f017c01b81b4887b0074042414784ca0a020a2c147028a092a21dc263082f0a34142435f841e09e211cc17902b108de11c823704f10c0e181812e860f04c409782630607029c14042f980ea00a6014804485e30b3c09d42eb851a098c14042dd84a6105a154c2f905510b4617c82dc85770be415d42ab86060aaa156c2f105590b3e16882ce858f0b4416342b785a20ada172c2eb05c90b7e17582de85b70c1c16d417d84260d7a0a1c14302f910e61468278886f084c13c42b18212085c04f42af85620aba21ac299020e1062219c21702dd10c60d781c885db02140e2424186060bb412042d385e20b4a160c30305810afe17b82cc85730ae415f42f785f20bda217c0af018510b6126826c884f02c408a80f4882f02bc07a82bf060e0bcc1364011813a0042182c42504d90c06213826c85630c0415842e982ee008a170c309057b0c0c170429d853a0ba2151c24d054609f2099c24d082d04c6099801d02610a8615082bc85470a8c182442b849e09aa211c423057d10a613784278186109617a82b386060aca151c2a305e609ba164c24d04dd0ae615182c902750ad618382b885370ad409d829b05990bbe05680c285530bbc120429f853e0aa2211c30705e50b5e18382d688430be415a441f851e1076083827882fb05f40ac435f841e085c1af441b85ea0b6618182d88833085c13c441784da09f41798415860e0c12209c25304dd1046058810f01e5) (q (ReplayFast.packedGroup 6 0xa3421d830700e600fa262c2a3077d12ce22682a3016911fe054838288f301ec1e3446b81520d6a12ec4cf04b904a6094830288c30a3425d84fd082d0a8e10e82a2889b0ed41e3848106b509d613a8277013d112e11082a2835306a421840b5816a0f1a07dc299010203ea224c4b307bd0e661308430818310ec22682ea817f0944129839880b304140048001017e0304049805900450df61d68369871e0d4c24083be854b05fc15241e98166108205ac34d03d20e92001c0b5000500d601a8416868b0d141b481e906f9109610984388823044c24443d7811e10421e8c1a70669070e19881c28327064c0da438b81721082091c2650245040608083da825b0f740d28336824704b414241218242048c0114297865206941b841e587c6069419e417982f20512099c07f03c904060d2833480c70f5c03183d1069e02241b7407b85e6105417a82bd098a0a5c09b406387aa01ec17b838b05f60f4403181330202085c25e43d781c204ca1d4c113026d04ce1dd838905ee0f54089821d0265018e1eb806307520f3e0cf849e87530bdc1c483a905920bd4160842700ae00fc0a181b885bb058c221406387ae018c03d83a907b20e241b7811505ba019421242c3843a129a031c3d700f60f6412683a907120f5408a806305860b1c18781368587135c14c8461011e0d3a031c389022a0eec26c80630586109a17bc07b07b10b0e16182f7071709b421682530715016e146805b05d904d6143806f02690cc600d801f01090466118828680f701ec224811900f6112423f844901ce0f3c1f0833107ae094422483d701c2046c1b784290711000e00180ca889311240ff844a809f01e4027444980f6112c145805b092e13a4224445d82061162225c3d500f6112c1dd4453851a125c076444b851a137c23541c5842e10e203dc1c503fe0714107828b030e127c25084f100f606ca144c453055d07160e2845d07aa0eec0e282890752097c218841703620434198844b06de1184235c0a9069d112e03c803908f107160e283d6883f085c20f41c587aa0f4414681c508ea112c0c1846b09a2115c1738245050e0af425c81b48897046c14684bb08960702235c475051a06040c18235055b115c23541c5851a0ea41dd82ad033e10c40e2826500ee13ec1c442ad85420e2413282af082e0434053812d03ae0ab425d42a18162043c15044b98432136a22fc26102b2134222ec25f092a11d408f84d108be00de01b81b8889702041804449851a0c04176443188920aba12dc44b048a04040da825b08710c060d98045007d05d610981748423073c218419580720c0206cc16d036901c614a8211097100c6018804d00e203620c9c195032600320ddc2170375112614684f8841309b417a82bd01360822215c4c901f3093c22e403580e603e401a41d3885611240e944e386560e340d2839487fb138c1fe42a582e20a940b744ff84ca105a07ac10f057203d227bc2cb09ee04ea14dc4f7053513f603782c489f7043c26c44cd84ee05e40e0406d867a00e41bd4053838a014c03682ed899a0bb227cc28505e2009c15d44f780ee071207ac10f01e913d608284f0818701e4061426784420f02030c06104cd13ce01f843f038d13c6222803e897f044425f44ed887e070a013c02709d90c3612a830c88ab084c22a44d5841e13520acc28d02b112b6128822287c312b41f04475853211d20a7c213030a053c0b7449f852a127a277c10f01620972276c17b03c913ae21d81e505d513a62508187041e0a5403dc07b00fe113c11d44e7801e0092250c295094113960e581e089c7087411083fa87fb0ff410d83fe861b073c11081e285a30c3416844ad89c6068425644e3866206941e743af81b6035401e428183ea0eba114c299052603b20acc26104520a020a2c14502b1000e0018007007510f600c843c88e30a6423844c5843a0b32181c26105090b161818284854f023c0e940f384120b14079404f8072013c15382ee88b3083c22c447780f211da230c21709710ab603b8476837706140ba40f180ae03c40dd8163055910a60568428870f08540ef41e9811e135a0f2c0a708c1059605984c4812f02640b28096833b07a40f2419b833a066c125438187020e1a1cec4130739138603581b680bf0c9c01c8342806b00d402f4423872e0ed408783c68823104c211841089bf085c22840c3815e030a171c2e303b91376084809e89830444260826689b7058c253408b8102022a26cc253057d0de61bc8039067511760e7821b08b9046608c849489af045405880f2805f0874104402b805600bc0db44d5830e05ba269c17902b9134614784570509133e11f8198899b070401381c481170a640e24011813a022c00840f5816203d2265c345085e0d2a264c09b0121011e0188046898f01d402544c58206032a261c4ab06b10c3616f830c897b0874172c2e509790ba6035802705d1130616582c1097d096e107825a897f02bc07a44bd859a023404f430b85120c2a25dc28d038d0c2e12f8281014e0c2a141c26104560a0a25cc10904f112de0418456857f0afc1364429807210a2227c225089d115e08f811d0045030e0618266870f0e1c1e6404780e2011a022c071006201120a0c14100190e9e12b8456870f0ee408783a284cf044409d416982d205ba05dc2670176092a1c0c381070d) (ReplayFast.packedGroup 6 0xbd4171814900520ddc15182a106f60d9c14684df01520d0a014c2bd052a061c10783d709a9001e00380e30005001e056836a8007000c1958003000e067c13481a709c60e2412c839702aa0e4421682f5057a0b7424c4003800e067c129802b0052012413682f505e61054001803305821204196805b093e0142019c1fd095d000e129826d05e6105417a82c1033e000c1938481066a0224194832d04b21174028400384a609b4179841505ea0af4160826909860404240808900f60a5c08180b3000602c4210812c805300ac003819f009200cc04d825304da0bfc16782f504b200a4160821b009711ac1fa403384a609b417f82cf006601e423680b08093001c0158253033e09a404c84b104da012417a83bf057a09640a781ef078e058c24c83c080930d34044836b04a609b417a80bd04b21174024402b805602940848007033e012c129826d05e6105424f806280970cbc015c0a50056001c0d381a504a609b417984150096000c0fc838503fa0f4c1ea847d016a0f62025c00703fa0262015c007034e094c13682ff059e012c015802905ed00ae003804b0066094c13682ff059e029403c84d908da0434015810108760faa015c25304de0524058843b076a06ec0b28013005502c60cf807b00b60792025c007014a09a404c84b1077e06a402540a5814a0ca4056c253025209b2052c007014a026e0d280ad04a609b417f82cf033e026c03c825908da0dea04dc253013502b6129809b06e10296129836b013702b40ca4063838a014619e83a90671012e129826d078e012c1d2846702aa099a025c419009311e41e1403384a609b417982b50162043c0684025842605340b440078092012c0fc804900a20a54003803304e20bd416c838f08ba061c0ee84f3029212840008025039100ce024803300a30124111804b87de000c003839103320e4a024c00700960fbc00180510092018c05f82110149018e024825300a209ac179841505ea0af416083ef0006012c00380bf00c6040c04d404980a20fbc001804b000e085418b80b5014a0a8c1f8804903a5066616e822e817f0bac0608213003605ec15240b589ea085421c409b878e02d40f483c080c70d341e183c1054e0e92028c1f90097001c025800300c6066420982f5058201441a9836907ca0eb422580a902060fac1af83e680a3001c025800300c6066420982ff059e0bd415e809b017e104c17e829f05ea0b0410d844b00a20cda10dc45d0899026e21d82eb021a086409d82cd013601e419340bf817e0846151846a83330efc1e0825304d60bd405e80ef020610ac22c83c2817b0af41a683a5011e0b7410640638096000c12980bd08260bec16f819900c601c405f82a304c60fc20ccc33500f2116c03183ea817b012c0018253077e0f0413582fb05be02f413183c2817b085c08482e50432099c1e3828b046e08ea026c08906d5012e003804b04a609ac17f82cf05e60ad4026832900f211dc236810d08760dea026c2530179012e129826b05ea0acc1b58469065d012604684dc800f001c189403389360d8a003c25d08260bcc15a825304d206641f78003047e0e1427782d7040a001c019804907da02a41aa4049839e086c2568493084a0fd2019c3d304220f52003c21509ba0124025804d098e00cc003801d012d08fe0cc82690366127a111c07107dd086e0e780a904360d3c1118350833309741f7800303320e441008393015203e411f834683330664199819904ba0e0c0018201070b0f7c1ee80a901f208fc1a843838332104c17a82b308d20dc211fc08d0561066611f819885af0424081834901520ec20ccc2530332104a11fc41305e60ad4129823f01a5084620982fb05be094c108425d870609a412e800301d909761de838504d610a417d82df04ba0f040ab83c284bb07e413582f305ae0ad41df83c107760734111825d04320884086848f078d10a60fb8201070a0f041e1826b05f60b7c10843ef84d203b20ccc2f305ae0662094c12905e50f5e25c823a80a301e40284263843613920d4c263035109661318430806b091c01a41c9830e1292091c28d024506761298428825b04b41f7415784b20842094c2b5017b02b40694099865e069c1dd407b865a06941d5400381c6000a031c1090389000e031800302ca04240158217025100ae015803a805301e4236400380c6035408482170562028400180990026007403d80bd0052032a05ec157017904a600980a080f7035408482b10006026400e804a806b092401a81b680c707c40f980e301aa018a03bc1f70365018e070807700f609a41e181f700c6118405fc393014b11fc08983f480ef038403d819d07ae040c0ac80b304c20a3405281290046062422480bf04d60bfc1678269060604341e1813b03ee01dc0d981c888ff11dc19c43d788920f0c1c9835707ae0ec2230c1a7067101ee06a807a85cf069c19e407b81c607dc134806305ce1184070849d096611fc164824d00f61312259c46b078d12760d384af01520cba230c46101c209c417a849d08ff11fc1a3449d858212ca230c1a7095e0f44195832d067a023c129811509390b9e06a80e103ee133c1738159016609840a2437d83660e62173c261051a0abc2308417058a08640c08073046a06e4173816305820af4253837c899f03840cec4cf01660bac0c7819c899f))) (q (ReplayFast.packedGroup 6 0x7c0df82ec803f005420d828d038207f4180401583f205fc118828d01a2029c121824703f208b40028001084a084c085805d003e00540b581de803f139c0ef401582ea054404380b680030a3412d811b083e007c06c808100fa12dc011808309d600dc24a841702c6001412281b7088210fc000801501c607042438455033e04f402c827900e20d64004817d045e0d72071c0d904b601f401b81bf02da11ea06cc47509760aec00f811b08ae12540c280e7060101b62508230803f007c12d806c81ab034408540af81ae0022050c105071502660c5844e801f0a54005c1f9041e02640c3817102de003c1008153047a002c05b4099841e0b54105400d820a028413a8013012a0032011c08300fa02640ac802280c3093c03081e2814f0abc0538416807702bc08882550442073c23180f306120b04120803b097d034610a80d109ea09e2069c0e701b6001a068c1f103fa032c0e8815a819707f40f88215070e09e427a813e8193036c1f0405988e600241bc402b859e0adc163802a807f061c14a820f007e08ea00cc23500b2081a00bc019002e04ba062c06f092902960bc81c6813b057426981c28137029420d4049809212ea038c09d080101b60b3803680b306040b1843280a3048402c40498246099404d4029843a01c2004c007000a002412d8051009200a41cb40518012012412d837a807f0864028402981ce01b41824009886a076406580090112031413882f306920ad41a380af04a6034a004c0cb053207340ec8009005209c417a82bd08ea117c01f803702c6059c15682068013032c0c380090191032e024809181220dea062c19f04b2031407d84a88053067c12c80c501f600a2048c08906b5002600484ba809300140248107085a0bec10b84bd05ea02441c982b306ee11a405fc0e7067102460838217030e02fa024c0050272032c04880ef009210b417a81cd057a03441ab4049819602240e6804906ed024621682f3082a0bd416082b3049a03540488347022a109c09b80650995024621682f5039a0af41a58091005d035621682f5058209ec04481cd00920d141b240d1899200ba065c20f030e032c10c81468197061c107842d00a20bd2064c1870551031e17a82ff05660b04167802a818b12ac0808089052d03061b982ef071d02fe148821905c902f60a584a6816f05040c940b58172011c07e40b3827a09e2004c07d001102c617383d88137075c095841681330a3c08e8282808b0a3425d8055038100fe147801d003e047c08c400581aa02640fa80e3000a00fc0718044800b001404c81f706f9026607280d501c6026405981030136059404cc09901aa0012056c1af0409026607080d5013202b4175843b044e04bc03784a0813302b406a80e1013102b607080e301aa02b4058849e815b0a340568301030a12ec198843d046204d2056c28d08620aec12284e105d902961858230814706bc2184099851a030421d801f060d01ee0bf803680eb06141024071846a0604028402d89fe048c02d812b088e00da002c0e1000a00b40524005800a01c404c807500f603940718341005a038403c82b9016901ee0728099072a028c03a80e5005a026400280ad00f204ec16582c100f6135a056c07904fa07cc05640a381c6039419d809981c2001a002c0e1005a04c407280070702001401083fd081d00b6071810301c202cc016407581c2001c07283c4800b07c4002403b831a03c2002c00501c2001c07283fd01c600ec158808d00ea0fec1fc83cb07420ffc12a841080eb03840728007064a038407280e3000a00ec158808d000e0ff403a8099014602dc0898394816f095424440a3873e095c208409987ee0e6c0e780ff05c200ba01dc00707fa00ec19f83cb07420ffc03c827c807701d4003803a80eb001c1e2403b81520d62016c045014601d407e400583ee039410280e5000a038c0168249018a02ec07080e501c6001401d8007005a02dc0b281b303d60294098840307e604c401f843f00ce026201dc00501ca038c01d40bb81b206f201dc0c7005b00ec0d94005800a05940168249036a13c40a1402d8196079c0f684cd028a063c125400581c6039407080c7017a079c0f6802d0496001405d818f047102ee05d84ed007e0f8205ec0c9018e026a05dc131014a101205ac00706c2001c1dc83cd09020e8a058c201036502b61db83b880f701ec1d940ab892612341fa40a5884612d4088811306fd026e02282f901f902662068233081500ee0f3819a8013020c22740058012001401d407b811e0d62031c2650861018616d826c80b70994157405185b20af40ee8491094d0126126821d041100ce05581d5017500ae25f8061085d000e001838e800f0c4c001c003000e0c5c0158033035a038c129826d05e6105402480ff04b211aa024c259009100ce00180e3000e00cc27a802b062e1094129826d05e6105417a82bd009203fc221816308de07c41f8404984a609b417982b507ea0e9c1bb40338006038c10b800709ea00ac129826d05f600cc056837306ee12f41bd4033842e13d421c402b800e000c0d6849e800f000c071800680530dbc0d08370800f001c05681f903e2094c13682fb05be0dc41bb815706e9001e0038029015a094c136819f05e610541b881a106de06141e7837701fe0bc41bd4029800e02b41b9825304da) (q (ReplayFast.packedGroup 6 0xe4c1c8838f008202241bf84df068d00060038003001a001400781fb03fe06c40fa800b05260c5c14d8007000600040ff81fb07ce0c5c006800503ea002c04483570526019c03284df09820ec2000c00700060034002800f03f607fc0d881f500160c5c149801107ca02241aa804709be0bbc0008067006d004608980ce8017001c18b836306ee0dd41b9800b08f9003e00182030006001c0048197002d002600480070006003c00a83e305260c5c1ed8011071a004c1ef800506e202241a884df03ea0eac02083dc8027001c001801507c60c5c24f81b106660fa400e4011800e000c00a83e305260c5c00280df06e20ccc01c80c30756137c0448350801f000c00381ab0526014a006c0dd000500260fd8002800f03a40014001850200041d9400386420006003801b0072000c00481f9000207c406880ab004207f418c8007034e09dc00280d3007a006410a8269081206cc0de84f1008600940064007800600240fe800705e6105417a82bd003207c410a80d30036000420e833d066e0c5c01d80a1065900260698009066a003c126801f0012001418b80d3000600042398045071e01e401382bf05ea004c08682ab05a6015c0088068801f000400483ea8007000419180030032003c06b8316801f000c0fc800303e210b417d82df00020934055800f07da073c0f0400f81520c42001c009003e000c0138009003e0efc0008353000a004c00780a907cd007e00480d700920e3c004801b000a03ec2398304803700140048373000a006c0fc837701a209dc0f88215013e023407c83748037001400c802705f60b7c00d834303f20ddc054830d000a07c406b836c80370004011401380120fac18b8373018e0eb2004c009003e006c082802705ea0af416c821703ba0524000809f0832085c22880b9011a0254049820d059a058c055843302e6060c0c480130242014404b8033001a0644018401f862a0024013801b003e0bfc0008435062e00ac191401f80020014004802705ea006c17d829d042e007c1bb802906f5007e0048027007e0bd200dc0af00360024013801f011200041a4835b018e0c5a00fc009004e0bd416c81dd003600140858009004e0bd415e81db00021164017401b8002007c2218163001e006a011c00506f5006e004802705ea0c5c15e804b05860d5c044801a803f003c0028009003e008c0448377006a00b41ba40238012007c1ab8035005a0d5200fc0010121001e0138006803307f4003c0070092084c00f801908e213c200fc005009a01240f880550002008c17d829d0156001c11a8181003d015600383770726067405f401f85320124109800504d2039c00f81c6805f0ddc1bd834306ce023c017404d83f20126004800306320384073800907a2000402482f5056611cc060404985920e72023c113056613da022c0cd000d0106242802b061d00de03280f4806b087c0e58060805b07dc0168269001e00d406d81b3016a09dc029403583e20064134810d024a036c1d781b3006a017c2034035803200d4054804d09160f2201ac37701120f9a018c0db008d00b60188116804f09c400c80db004e0a3409180d704e2067c176402784da093c21683f104e210b402081550161008e136824f085a0fc200fc027045202ca00ec00506e1006e0028376803300640cf826907c2006c0458006803709a4064401986360944000819f0036079407d83c704da0bd417d829d003a0fac137814903ee00040e682bd093e0fd4055801908d5007615e81f9029e07bc1fa816308de0fc200dc31b0036007418e81ef063d007611081cf04a2128c216401b863610b417d82df05ea0af4128815f033e09bc186849f0036087405e401b83ee0fb200bc27303ea0272005c1cb05a1000600a800500161194146830302b208ac00b81b700e6075c25d81330002114c00b8445036d005e0c7801500160e6403b818f006a002c146839904c201540d780a4802b07d4005c00b0942005400584bb002e026a00ac01b001612ec00b8015003a01b200ac01b001612ec04c800b09760aec00f81af002a008c12281b5040a05ac0b681de8047002c25d80a703ad005600584bb002e090c00a401f8016012400f401b8836016c00d801f801612ec15d81610601006e00582bb035e106c00d84a10409006e000801b00160aec15782450486001425d828d004602ea00dc00b051a0a1c1578245036e01cc25d812703ad005e0bb817b051100560538231055d002e146800b00c6125c00a8017003613c40d9401b851a002c24b82010059005e27f805b051a125c091807b02650056005828d092e07fc016400b80020a3400a801704be031400582c4802f000400a8005003601bc00f82af048a06d4105801709d2021200fc01b002a00140008225026603b200dc005000200541468417050e09141128227036e00dc2414015802a007c00d8045092a01d2022c495040a0a340e08417048a00040db806b035e021201bc07f01d9007e00f801b803601fc04d8001004f0014076401f80de0054000828d003e009c13f81c1010a028c0d88204803f01bc00080850836005403a828d015a070200ac001051a00540dc81b500d6091414282c501ee10da00ac001051a00541578287048a06dc00f803705d2011201bc005051a049c06a84248047032c085401f80020a3400a828700de) (ReplayFast.packedGroup 1 0x6003400480010406000c00a800506f60e5c0758007032e0c5c19e81a3009d00060038003062e0a4c006800503f607fc0fa800b0002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11141 : (runProg 5 (evenMask 217) (s11141,get4 s11141 0) p11141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h23 h28 h30 h42 h46 h64 h78 h84 h92 h102 h106 h111 h116 h117
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u39 := (R u7 (R u3 Z313 3) 7)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u69 := (R (R (R u3 Z3934 3) u42 42) u106 106)
  have u14 := (R (R (R (R u3 Z4081 3) u42 42) u78 78) u106 106)
  have u53 := (R (R (R (R u3 Z4573 3) u42 42) u106 106) u117 117)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u45 := (R u62 (R u46 (R u14 Z2358 14) 46) 62)
  have u48 := (R u62 (R u46 (R u14 Z2364 14) 46) 62)
  have u109 := (R (R (R (R u3 Z4557 3) u42 42) u45 45) u106 106)
  have u112 := (R (R (R (R u3 Z4561 3) u42 42) u48 48) u106 106)
  have u122 := (R (R (R (R Z5978 u4 4) u19 19) u68 68) u83 83)
  have u125 := (R (R (R (R Z5980 u4 4) u19 19) u68 68) u83 83)
  have u75 := (R (R (R (R (R Z6751 u4 4) u11 11) u19 19) u68 68) u83 83)
  have u18 := (R (R (R (R (R Z6793 u4 4) u19 19) u68 68) u82 82) u83 83)
  have u24 := (R (R (R (R (R Z6807 u4 4) u19 19) u68 68) u83 83) u88 88)
  have u99 := (R (R (R (R (R Z6811 u4 4) u19 19) u35 35) u68 68) u83 83)
  have good : Claims4 f s11141 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u116 (R u84 Z2711 84) 116),(R (R Z6713 u4 4) u68 68),(R u65 Z21 65)⟩,⟨(R u112 Z803 112),(R (R Z3258 u111 111) u125 125),(R u112 Z803 112),(R u112 Z803 112)⟩,⟨(R u126 Z1530 126),Z3868,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2030,Z5429,Z2030,Z2030⟩⟩,⟨⟨(R u71 Z332 71),(R u53 Z2836 53),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1128 u82 82) u88 88),Z3339,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z1590,(R (R (R u3 Z4581 3) u42 42) u106 106),Z1590,Z1590⟩,⟨Z2250,Z5506,Z2250,Z2250⟩⟩,⟨⟨(R u75 Z529 75),(R (R (R u57 Z2948 57) u58 58) u61 61),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R u121 Z1280 121),Z3591,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u65 Z1692 65),Z4903,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 (R (R Z2501 u110 110) u111 111) 112),(R (R Z5612 u42 42) u106 106),(R u112 (R (R Z2501 u110 110) u111 111) 112),(R u112 (R (R Z2501 u110 110) u111 111) 112)⟩⟩,⟨⟨(R u14 Z653 14),(R u121 Z3055 121),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z3803,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u116 Z1861 116),Z5312,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R (R Z2634 u35 35) u52 52),(R (R Z5759 u42 42) u106 106),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R u53 Z2741 53) u54 54) u61 61),Z7169,(R u65 Z32 65)⟩,⟨(R u18 Z882 18),(R u126 Z3291 126),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R u126 Z1544 126),Z3882,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u112 (R u102 Z2071 102) 112),(R (R Z5444 u42 42) u106 106),(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z2868,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u24 Z1197 24),Z3437,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z1595,(R (R Z4789 u42 42) u106 106),Z1595,Z1595⟩,⟨(R u112 Z2273 112),(R (R Z5522 u42 42) u106 106),(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R u121 Z2963 121),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R u92 Z1326 92),Z3614,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z1712,(R (R Z5225 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u112 (R Z2506 u110 110) 112),Z5642,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z3071,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z3829,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u109 (R u102 Z1902 102) 109),Z5337,(R u109 (R u102 Z1902 102) 109),(R u109 (R u102 Z1902 102) 109)⟩,⟨(R u116 Z2644 116),(R (R Z5777 u42 42) u106 106),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R u126 Z2813 126),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R (R (R Z1044 u5 5) u17 17) u23 23),(R u126 Z3301 126),(R (R (R Z1044 u5 5) u17 17) u23 23),(R (R (R Z1044 u5 5) u17 17) u23 23)⟩,⟨Z1557,(R (R (R u3 Z4213 3) u42 42) u106 106),Z1557,Z1557⟩,⟨(R u121 Z2123 121),(R (R Z5468 u42 42) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z2874 u117 117),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u57 Z1248 57),Z3546,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1601,(R (R Z4839 u42 42) u106 106),Z1601,Z1601⟩,⟨(R u112 Z2287 112),(R (R Z5548 u42 42) u106 106),(R u112 Z2287 112),(R u112 Z2287 112)⟩⟩,⟨⟨(R (R (R Z571 u4 4) u11 11) u28 28),(R u57 Z3021 57),(R (R (R Z571 u4 4) u11 11) u28 28),(R (R (R Z571 u4 4) u11 11) u28 28)⟩,⟨(R (R Z1364 u11 11) u28 28),Z3620,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u102 Z1757 102),(R (R Z5268 u42 42) u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2541 121),(R (R Z5666 u42 42) u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1461,Z3854,Z1461,Z1461⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z5373 u42 42) u106 106),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z5782 u42 42) u106 106),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),Z2825,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1075 u69 69) u117 117),(R u126 (R u112 Z3306 112) 126),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1583,(R (R (R u3 Z4473 3) u42 42) u106 106),Z1583,Z1583⟩,⟨(R (R Z2213 u11 11) u35 35),Z5478,(R (R Z2213 u11 11) u35 35),(R (R Z2213 u11 11) u35 35)⟩⟩,⟨⟨(R u14 Z452 14),(R u116 Z2921 116),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u121 Z1274 121),Z3572,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1606,(R (R Z4865 u42 42) u106 106),Z1606,Z1606⟩,⟨(R (R (R (R u109 Z2345 109) u110 110) u111 111) u125 125),Z5586,(R (R (R (R u109 Z2345 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2345 109) u110 110) u111 111) u125 125)⟩⟩,⟨⟨Z637,(R u57 Z3032 57),Z637,Z637⟩,⟨(R u92 Z1426 92),Z3776,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5275 u42 42) u106 106),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2560,(R (R Z5671 u42 42) u106 106),Z2560,Z2560⟩⟩,⟨⟨(R u14 Z770 14),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1485,Z3861,Z1485,Z1485⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5380 u42 42) u106 106),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z5860,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u116 (R u84 Z2712 84) 116),(R (R Z6739 u4 4) u68 68),(R u65 Z22 65)⟩,⟨(R u112 Z804 112),(R Z3259 u125 125),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u126 Z1533 126),Z3875,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u112 (R u102 Z2058 102) 112),(R (R Z5433 u42 42) u106 106),(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z2856,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z1169 71),Z3341,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1591,(R (R (R u3 Z4585 3) u42 42) u106 106),Z1591,Z1591⟩,⟨Z2251,Z5508,Z2251,Z2251⟩⟩,⟨⟨(R u75 Z535 75),(R u121 Z2955 121),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3593,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5198 u42 42) u106 106),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u112 (R (R Z2502 u110 110) u111 111) 112),(R (R Z5614 u42 42) u106 106),(R u112 (R (R Z2502 u110 110) u111 111) 112),(R u112 (R (R Z2502 u110 110) u111 111) 112)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R u121 Z3056 121),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z3805,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z1871,(R (R Z5317 u42 42) u106 106),Z1871,Z1871⟩,⟨(R (R Z2635 u19 19) u52 52),(R (R Z5760 u42 42) u106 106),(R (R Z2635 u19 19) u52 52),(R (R Z2635 u19 19) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R u53 Z2743 53) u54 54) u61 61),Z7456,(R u65 Z33 65)⟩,⟨(R (R u18 (R (R Z887 u2 2) u17 17) 18) u20 20),(R u126 Z3292 126),(R (R u18 (R (R Z887 u2 2) u17 17) 18) u20 20),(R (R u18 (R (R Z887 u2 2) u17 17) 18) u20 20)⟩,⟨(R Z1547 u78 78),Z3883,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u112 Z2076 112),Z5453,(R u112 Z2076 112),(R u112 Z2076 112)⟩⟩,⟨⟨(R u65 Z418 65),Z2869,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u24 (R (R (R Z1203 u8 8) u20 20) u23 23) 24),Z3452,(R u24 (R (R (R Z1203 u8 8) u20 20) u23 23) 24),(R u24 (R (R (R Z1203 u8 8) u20 20) u23 23) 24)⟩,⟨Z1597,(R (R Z4803 u42 42) u106 106),Z1597,Z1597⟩,⟨(R u112 Z2274 112),(R (R Z5542 u42 42) u106 106),(R u112 Z2274 112),(R u112 Z2274 112)⟩⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R (R (R u121 Z2964 121) u122 122) u125 125),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨(R (R Z1339 u82 82) u122 122),Z3615,(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨(R (R (R (R Z1734 u2 2) u33 33) u38 38) u42 42),Z5232,(R (R (R (R Z1734 u2 2) u33 33) u38 38) u42 42),(R (R (R (R Z1734 u2 2) u33 33) u38 38) u42 42)⟩,⟨(R u57 Z2509 57),Z5650,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z3092 u52 52) u58 58) u64 64),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z3830,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u102 Z1951 102),(R (R Z5342 u42 42) u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u116 (R u99 Z2645 99) 116),(R (R Z5778 u42 42) u106 106),(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩⟩⟩,⟨⟨⟨(R u102 Z292 102),(R u126 (R u102 Z2815 102) 126),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1051,(R u126 (R u112 Z3302 112) 126),Z1051,Z1051⟩,⟨Z1560,(R (R (R u3 Z4329 3) u42 42) u106 106),Z1560,Z1560⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5470 u42 42) u106 106),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R u24 Z2888 24),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u121 Z1268 121),Z3564,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1602,(R (R Z4859 u42 42) u106 106),Z1602,Z1602⟩,⟨(R Z2292 u106 106),(R (R Z5549 u42 42) u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩⟩,⟨⟨(R u92 (R u75 Z578 75) 92),(R u57 Z3022 57),(R u92 (R u75 Z578 75) 92),(R u92 (R u75 Z578 75) 92)⟩,⟨(R (R (R Z1365 u11 11) u19 19) u28 28),Z3635,(R (R (R Z1365 u11 11) u19 19) u28 28),(R (R (R Z1365 u11 11) u19 19) u28 28)⟩,⟨(R Z1762 u106 106),(R (R Z5271 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2542 121),(R (R Z5667 u42 42) u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z745 71),(R u116 (R u92 Z3117 92) 116),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z3858,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5376 u42 42) u106 106),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z5786 u42 42) u106 106),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),(R u53 Z2826 53),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u24 (R u18 Z1077 18) 24),Z3333,(R u24 (R u18 Z1077 18) 24),(R u24 (R u18 Z1077 18) 24)⟩,⟨Z1586,(R (R (R u3 Z4553 3) u42 42) u106 106),Z1586,Z1586⟩,⟨(R u99 Z2217 99),Z5497,(R u99 Z2217 99),(R u99 Z2217 99)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z2928 u88 88),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1276 121),Z3575,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z4866 u42 42) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R Z5588 u42 42) u106 106),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩⟩,⟨⟨(R u109 Z641 109),(R u57 Z3033 57),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z3784,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5276 u42 42) u106 106),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u18 Z2570 18),(R (R Z5755 u42 42) u106 106),(R u18 Z2570 18),(R u18 Z2570 18)⟩⟩,⟨⟨(R u112 Z791 112),Z3211,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R Z1495 u125 125),Z3862,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u71 Z2013 71),(R (R Z5381 u42 42) u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z5866,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u116 Z2713 116),(R (R Z6852 u4 4) u68 68),(R u65 Z23 65)⟩,⟨(R Z805 u78 78),(R (R Z3260 u111 111) u125 125),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u126 Z1535 126),Z3880,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u112 (R u102 Z2067 102) 112),Z5434,(R u112 (R u102 Z2067 102) 112),(R u112 (R u102 Z2067 102) 112)⟩⟩,⟨⟨(R u71 Z362 71),Z2859,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),Z3375,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1592,(R u3 Z4729 3),Z1592,Z1592⟩,⟨Z2252,(R (R Z5511 u42 42) u106 106),Z2252,Z2252⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R u121 Z2956 121),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u92 Z1315 92),Z3594,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5205,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),(R (R Z5615 u42 42) u106 106),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R u121 Z3057 121),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z3806,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R (R (R (R Z1893 u5 5) u33 33) u38 38) u39 39) u45 45),Z5324,(R (R (R (R (R Z1893 u5 5) u33 33) u38 38) u39 39) u45 45),(R (R (R (R (R Z1893 u5 5) u33 33) u38 38) u39 39) u45 45)⟩,⟨(R u116 Z2640 116),(R (R Z5774 u42 42) u106 106),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u53 Z2744 53) u54 54) u61 61),Z7460,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1023,(R u126 (R u112 Z3293 112) 126),Z1023,Z1023⟩,⟨Z1553,Z3884,Z1553,Z1553⟩,⟨Z2083,(R (R Z5464 u42 42) u106 106),Z2083,Z2083⟩⟩,⟨⟨(R u65 Z421 65),(R Z2872 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),Z3491,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1598,(R (R Z4816 u42 42) u106 106),Z1598,Z1598⟩,⟨(R u112 Z2275 112),(R (R Z5545 u42 42) u106 106),(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R u57 Z3019 57),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1341,Z3616,Z1341,Z1341⟩,⟨(R u102 Z1744 102),(R (R Z5237 u42 42) u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5652,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u92 Z1443 92),Z3835,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u102 Z1953 102),Z5347,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u116 (R u99 Z2647 99) 116),(R (R Z5780 u42 42) u106 106),(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),(R u126 Z2816 126),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1054,(R u126 (R u112 Z3304 112) 126),Z1054,Z1054⟩,⟨Z1566,(R (R (R u3 Z4381 3) u42 42) u106 106),Z1566,Z1566⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5471 u42 42) u106 106),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z2899 u52 52) u54 54) u64 64),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z3566,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1603,(R (R Z4862 u42 42) u106 106),Z1603,Z1603⟩,⟨(R (R (R (R u109 Z2342 109) u110 110) u111 111) u125 125),(R (R Z5550 u42 42) u106 106),(R (R (R (R u109 Z2342 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2342 109) u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u92 Z591 92),(R u57 Z3029 57),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z3665,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u99 Z1799 99),(R (R Z5272 u42 42) u106 106),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u121 Z2547 121),(R (R Z5669 u42 42) u106 106),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R u126 Z3201 126),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R (R Z1470 u30 30) u61 61),Z3859,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z5377 u42 42) u106 106),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z5787 u42 42) u106 106),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩⟩,⟨⟨⟨(R u71 Z330 71),(R u53 Z2827 53),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u24 (R u18 Z1088 18) 24),Z3335,(R u24 (R u18 Z1088 18) 24),(R u24 (R u18 Z1088 18) 24)⟩,⟨Z1588,(R (R (R u3 Z4565 3) u42 42) u106 106),Z1588,Z1588⟩,⟨(R u99 Z2223 99),Z5498,(R u99 Z2223 99),(R u99 Z2223 99)⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R u57 Z2946 57),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R u121 Z1277 121),Z3579,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u92 Z1644 92),(R (R Z4867 u42 42) u106 106),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u112 Z2497 112),(R (R Z5608 u42 42) u106 106),(R u112 Z2497 112),(R u112 Z2497 112)⟩⟩,⟨⟨(R u109 Z644 109),(R u57 Z3034 57),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z3787,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5298,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5756 u42 42) u106 106),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u112 Z794 112),(R (R Z3233 u61 61) u64 64),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R Z1496 u125 125),Z3863,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5416,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z5868,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R u53 Z2740 53) u54 54) u61 61),(R (R Z7103 u19 19) u83 83),(R u65 Z31 65)⟩,⟨(R (R Z859 u82 82) u83 83),(R (R Z3261 u111 111) u125 125),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R u126 Z1541 126),Z3881,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u112 (R u102 Z2070 102) 112),Z5441,(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩⟩,⟨⟨(R u71 Z369 71),Z2860,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),Z3433,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1594,(R (R Z4774 u42 42) u106 106),Z1594,Z1594⟩,⟨Z2262,Z5519,Z2262,Z2262⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),(R u121 Z2957 121),(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R u92 Z1317 92),Z3596,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5212 u42 42) u106 106),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u112 (R (R Z2504 u110 110) u111 111) 112),(R (R Z5616 u42 42) u106 106),(R u112 (R (R Z2504 u110 110) u111 111) 112),(R u112 (R (R Z2504 u110 110) u111 111) 112)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R u121 Z3059 121),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z3827,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u109 (R u102 Z1899 102) 109),(R (R Z5330 u42 42) u106 106),(R u109 (R u102 Z1899 102) 109),(R u109 (R u102 Z1899 102) 109)⟩,⟨(R u116 (R u99 Z2642 99) 116),(R (R Z5776 u42 42) u106 106),(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u126 (R u102 Z2812 102) 126),(R (R Z7604 u19 19) u83 83),(R u65 Z68 65)⟩,⟨(R u53 Z1032 53),(R u126 Z3294 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1554,Z3886,Z1554,Z1554⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5467 u42 42) u106 106),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z2873 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),Z3519,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1600,(R (R Z4828 u42 42) u106 106),Z1600,Z1600⟩,⟨(R u112 Z2286 112),(R (R Z5546 u42 42) u106 106),(R u112 Z2286 112),(R u112 Z2286 112)⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R u57 Z3020 57),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨(R (R Z1363 u19 19) u28 28),Z3619,(R (R Z1363 u19 19) u28 28),(R (R Z1363 u19 19) u28 28)⟩,⟨(R u102 Z1750 102),(R (R Z5248 u42 42) u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5663 u42 42) u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z3094 u28 28) u58 58) u64 64),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1447,Z3837,Z1447,Z1447⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z5353 u42 42) u106 106),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u116 Z2695 116),(R (R Z5781 u42 42) u106 106),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),(R u126 (R u102 Z2818 102) 126),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R u126 Z3305 126),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1580,(R (R (R u3 Z4429 3) u42 42) u106 106),Z1580,Z1580⟩,⟨Z2189,(R (R Z5472 u42 42) u106 106),Z2189,Z2189⟩⟩,⟨⟨(R u65 Z431 65),(R u116 Z2916 116),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z3570,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1604,(R (R Z4863 u42 42) u106 106),Z1604,Z1604⟩,⟨(R (R (R (R u109 Z2344 109) u110 110) u111 111) u125 125),Z5579,(R (R (R (R u109 Z2344 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2344 109) u110 110) u111 111) u125 125)⟩⟩,⟨⟨Z599,(R u57 Z3031 57),Z599,Z599⟩,⟨(R u92 (R u84 Z1425 84) 92),Z3716,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u99 Z1805 99),(R (R Z5274 u42 42) u106 106),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u121 Z2548 121),(R (R Z5670 u42 42) u106 106),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z758,(R u126 Z3203 126),Z758,Z758⟩,⟨Z1476,Z3860,Z1476,Z1476⟩,⟨(R u71 Z2007 71),(R (R Z5379 u42 42) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z5855,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩⟩,⟨⟨⟨(R u71 Z331 71),Z2830,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1124 u82 82) u88 88),Z3337,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z1589,(R (R (R u3 Z4569 3) u42 42) u106 106),Z1589,Z1589⟩,⟨Z2242,Z5501,Z2242,Z2242⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R u57 Z2947 57),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1279 121),Z3589,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z4901,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u112 Z2498 112),(R (R Z5611 u42 42) u106 106),(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R u121 Z3045 121),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R u92 Z1430 92),Z3789,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z1818,Z5300,Z1818,Z1818⟩,⟨(R (R Z2611 u82 82) u122 122),(R (R Z5758 u42 42) u106 106),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩⟩,⟨⟨(R u112 Z802 112),Z3255,(R u112 Z802 112),(R u112 Z802 112)⟩,⟨(R Z1498 u125 125),Z3864,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u71 Z2019 71),(R (R Z5421 u42 42) u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z5872,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11141 ok11141)
