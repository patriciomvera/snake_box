import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s31831 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080958477629521964) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 8043645207327418089526) (lf 11208532131) (lf 11208532131)) (node (lf 1062963875027648652) (lf 765696607303057434) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 202317723713616) (lf 1044943975268007958) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 352267) (lf 1053965465221333003) (lf 352267) (lf 352267)) (node (lf 1351112876580225036) (lf 9150548936441364922432) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 119311307530437) (lf 134705745477726) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260675) (lf 7969876236634862157862) (lf 3260675) (lf 3260675))) (node (node (lf 10134659219) (lf 9150539909450900865052) (lf 10134659219) (lf 10134659219)) (node (lf 532535) (lf 1035944469373681748) (lf 532535) (lf 532535)) (node (lf 999919527894007962) (lf 7969876220142187741192) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277119)) (node (node (lf 10478020867438799962132) (lf 9150593959243499175976) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1630279) (lf 15704342628) (lf 1630279) (lf 1630279)) (node (lf 135805324288167) (lf 7674728317161321299980) (lf 135805324288167) (lf 135805324288167)) (lf 3285391))) (node (node (node (lf 1335431) (lf 1116992772206690358) (lf 1335431) (lf 1335431)) (node (lf 95119098552453) (lf 116560447045686) (lf 95119098552453) (lf 95119098552453)) (node (lf 14966972619) (lf 1103496268921569316) (lf 14966972619) (lf 14966972619)) (node (lf 1007699) (lf 7453250302382673575962) (lf 1007699) (lf 1007699))) (node (node (lf 112710479093893) (lf 1117021359509012586) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 8634112159970596012096) (lf 7449468967) (lf 7449468967)) (node (lf 122610110881943) (lf 7231790284410349322248) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162383) (lf 8191246185913173721150) (lf 3162383) (lf 3162383))) (node (node (lf 14295474325) (lf 128653330300956) (lf 14295474325) (lf 14295474325)) (node (lf 11946770586) (lf 8634058128869695373398) (lf 11946770586) (lf 11946770586)) (node (lf 8265145767599913156766) (lf 1044953869933281288) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3490121)) (node (node (lf 4228128799) (lf 9150404810258172526636) (lf 4228128799) (lf 4228128799)) (node (lf 5973352517) (lf 1103463281693196296) (lf 5973352517) (lf 5973352517)) (node (lf 136905372803241) (lf 7969687075554907602964) (lf 136905372803241) (lf 136905372803241)) (lf 3473785))) (node (node (node (lf 4630618117) (lf 1053954470104891403) (lf 4630618117) (lf 4630618117)) (node (lf 819747502366670982) (lf 1080963973644058678) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 132506252353741) (lf 1103500667370799146) (lf 132506252353741) (lf 132506252353741)) (node (lf 1108019663920054450) (lf 7674728328156437577760) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 81605370723245044590002182) (lf 92369446043676) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 131954281611408) (lf 963882477154910284) (lf 131954281611408) (lf 131954281611408)) (node (lf 5973401685) (lf 7674539163777948139528) (lf 5973401685) (lf 5973401685)) (node (lf 3440925) (lf 8191327255104513048646) (lf 3440925) (lf 3440925))) (node (node (lf 118209782210711) (lf 100066832859176) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581121) (lf 9150639020528540401750) (lf 1581121) (lf 1581121)) (node (lf 123709958062288) (lf 8191020978444014092300) (lf 123709958062288) (lf 123709958062288)) (lf 3424599)) (node (node (lf 14966579351) (lf 9150503889449974857772) (lf 14966579351) (lf 14966579351)) (node (lf 129207314784459) (lf 1103464381473275916) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962027) (lf 7674737328758622568468) (lf 131407411962027) (lf 131407411962027)) (lf 963856091224653852))) (node (node (node (lf 73735) (lf 117654455762955) (lf 73735) (lf 73735)) (node (lf 15637749925) (lf 9150503900445091135552) (lf 15637749925) (lf 15637749925)) (node (lf 14295916739) (lf 1103496271203270726) (lf 14295916739) (lf 14295916739)) (node (lf 1117028512710705334) (lf 8191237164420267802660) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5435957257) (lf 7527136358968959959068) (lf 5435957257) (lf 5435957257)) (node (lf 4228309031) (lf 131955086458956) (lf 4228309031) (lf 4228309031)) (node (lf 15101272277) (lf 7231871349203642138632) (lf 15101272277) (lf 15101272277)) (lf 3195179)) (node (node (lf 118757994430600) (lf 7896161319033439420456) (lf 118757994430600) (lf 118757994430600)) (node (lf 14161633475) (lf 1053965465221365856) (lf 14161633475) (lf 14161633475)) (node (lf 55531981545509) (lf 7010483400919983849484) (lf 55531981545509) (lf 55531981545509)) (lf 3375461)) (node (node (lf 123708011454623) (lf 1035922479141126188) (lf 123708011454623) (lf 123708011454623)) (node (lf 1495237412451287052) (lf 1103490770289606676) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856929895) (lf 7231871356900223533078) (lf 62129856929895) (lf 62129856929895)) (lf 1080956278606266408)))) (node (node (node (node (lf 286731) (lf 11543085067) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 8633941017687197483062) (lf 11476983971) (lf 11476983971)) (node (lf 7449747535) (lf 1103473178908606496) (lf 7449747535) (lf 7449747535)) (node (lf 132507192074449) (lf 8781587010278994346006) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1400971) (lf 128649974808587) (lf 1400971) (lf 1400971)) (node (lf 11611234445) (lf 9150566950839874437184) (lf 11611234445) (lf 11611234445)) (node (lf 1098995421161226388) (lf 5903588682303826657288) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3514795) (lf 1044943976341749798) (lf 3514795) (lf 3514795))) (node (node (lf 14161207443) (lf 9150548916650155622428) (lf 14161207443) (lf 14161207443)) (node (lf 8120705079) (lf 14227898452) (lf 8120705079) (lf 8120705079)) (node (lf 53332690034719) (lf 7453376393276635529224) (lf 53332690034719) (lf 53332690034719)) (lf 3440961)) (node (node (lf 88521223397525) (lf 11275108392) (lf 88521223397525) (lf 88521223397525)) (node (lf 127008023109831) (lf 9150666050922397696102) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941383) (lf 8191291194421656813580) (lf 135805726941383) (lf 135805726941383)) (lf 3441009))) (node (node (node (lf 1597579) (lf 963875882433953856) (lf 1597579) (lf 1597579)) (node (lf 94569074278532) (lf 8855401025763917086774) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040845519) (lf 134705745002532) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 7305649331493499338784) (lf 679987) (lf 679987))) (node (node (lf 7526974222789667537028) (lf 16107233392) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174653609) (lf 9150639008433912496192) (lf 16174653609) (lf 16174653609)) (node (lf 135804653068487) (lf 5903633718300100444168) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293455) (lf 7969885260326791331908) (lf 3293455) (lf 3293455))) (node (node (lf 1237015) (lf 6715389554328785485864) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 8486511197877514797142) (lf 4362575901) (lf 4362575901)) (node (lf 1004422578034032798) (lf 5534689831825006821388) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3457357)) (node (node (lf 6375596059) (lf 7896071249239915102252) (lf 6375596059) (lf 6375596059)) (node (lf 1477229061658427460) (lf 1103473177297993736) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 136355080093864) (lf 7010483405318030360596) (lf 136355080093864) (lf 136355080093864)) (lf 3375485))) (node (node (node (lf 9463472261) (lf 1008922873824018516) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 126456051843126) (lf 1384489) (lf 1384489)) (node (lf 1080987069898670284) (lf 1103500668712976446) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121147495) (lf 8781541979780278698016) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695889) (lf 7822194192156302082076) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 8634058123372137234508) (lf 12282388643) (lf 12282388643)) (node (lf 8120901719) (lf 7231844327605877866504) (lf 8120901719) (lf 8120901719)) (node (lf 3178785) (lf 1071984267951456326) (lf 3178785) (lf 3178785))) (node (node (lf 14563860629) (lf 8265006128515753967656) (lf 14563860629) (lf 14563860629)) (node (lf 12953567392) (lf 8634085152666482901082) (lf 12953567392) (lf 12953567392)) (node (lf 123709555343520) (lf 6051225687487578062860) (lf 123709555343520) (lf 123709555343520)) (lf 3440987)) (node (node (lf 53330676293661) (lf 9150539918246993887276) (lf 53330676293661) (lf 53330676293661)) (node (lf 129207314768067) (lf 1103486371706159116) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071986469458690218) (lf 8191327227616722354196) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 1080949679992307723))) (node (node (node (lf 1122439) (lf 1080981567373705302) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 954868680830386240) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 134705745281094) (lf 14430134419) (lf 14430134419)) (node (lf 136905708437736) (lf 1044943976207532068) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1187981) (lf 8265006121918684200988) (lf 1187981) (lf 1187981)) (node (lf 105015642841239) (lf 963886875201421396) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 8191102041038283653128) (lf 1794139) (lf 1794139)) (lf 3506477)) (node (node (lf 10671595675) (lf 8634031081983163662376) (lf 10671595675) (lf 10671595675)) (node (lf 5704884293) (lf 9150621011627589025888) (lf 5704884293) (lf 5704884293)) (node (lf 195719848296484) (lf 7969714092754625363980) (lf 195719848296484) (lf 195719848296484)) (lf 3506533)) (node (node (lf 106113677893777) (lf 8634112148975479734316) (lf 106113677893777) (lf 106113677893777)) (node (lf 114912724082829) (lf 999880489391865876) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090855) (lf 8191102048734865047574) (lf 132507192090855) (lf 132507192090855)) (lf 864785690750451723)))) (node (node (node (node (lf 548899) (lf 954863185621057590) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 918834386253217846) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 936836691678330912) (lf 6375989319) (lf 6375989319)) (node (lf 16175177961) (lf 6051252716781923729434) (lf 16175177961) (lf 16175177961))) (node (node (lf 80999653353768227677749252) (lf 136348770959460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15906218149) (lf 8634085138372831739968) (lf 15906218149) (lf 15906218149)) (node (lf 52232775720983) (lf 7231754255613330292744) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260681) (lf 1044953871946547238) (lf 3260681) (lf 3260681))) (node (node (lf 1220629) (lf 9150593952646429409308) (lf 1220629) (lf 1220629)) (node (lf 8120705065) (lf 126458065109076) (lf 8120705065) (lf 8120705065)) (node (lf 123710025195735) (lf 1044943974328483848) (lf 123710025195735) (lf 123710025195735)) (lf 3211591)) (node (node (lf 720662262378037388) (lf 128654135607336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1035945575865442438) (lf 131957099724906) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9076870068535266394278) (lf 1071984264059142156) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359091))) (node (node (node (lf 7158066364012550996100) (lf 105562176782400) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 8634058111277509328950) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7583965261) (lf 1103489671985922086) (lf 7583965261) (lf 7583965261)) (node (lf 2007251) (lf 7305658338692754096160) (lf 2007251) (lf 2007251))) (node (node (lf 139275) (lf 6346436651858344083484) (lf 139275) (lf 139275)) (node (lf 12953395345) (lf 136352327729216) (lf 12953395345) (lf 12953395345)) (node (lf 9076798002144061571270) (lf 7453160220494521352200) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3277079) (lf 8191291225207982391364) (lf 3277079) (lf 3277079))) (node (node (lf 84023517546408279781031942) (lf 94569274638376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 1035945568885309526) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 6124985642184786214924) (lf 53332287299617) (lf 53332287299617)) (lf 3375445)) (node (node (lf 10805829787) (lf 8486367059599694495788) (lf 10805829787) (lf 10805829787)) (node (lf 58829979623499) (lf 882780302010253320) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 1044923084412551188) (lf 61030076604459) (lf 61030076604459)) (lf 3473789))) (node (node (node (lf 10000375941) (lf 1035944471588290644) (lf 10000375941) (lf 10000375941)) (node (lf 2751766537) (lf 131953610063926) (lf 2751766537) (lf 2751766537)) (node (lf 1080987069898670224) (lf 1103496271069052996) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986798647) (lf 7231871364596804927524) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695879) (lf 9150359765465805717532) (lf 1695879) (lf 1695879)) (node (lf 499763) (lf 123158993305676) (lf 499763) (lf 499763)) (node (lf 8120967257) (lf 1044923083607244808) (lf 8120967257) (lf 8120967257)) (node (lf 3162407) (lf 8781650092559614853200) (lf 3162407) (lf 3162407))) (node (node (lf 10805747849) (lf 9150449844055423057960) (lf 10805747849) (lf 10805747849)) (node (lf 5033746499) (lf 8634112174264247173210) (lf 5033746499) (lf 5033746499)) (node (lf 6778806339) (lf 7231817308207136849932) (lf 6778806339) (lf 6778806339)) (lf 3318163)) (node (node (lf 87046201075363972919820304) (lf 9150548925446248644652) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8634058123378647646346) (lf 1103496267310956556) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175177963) (lf 7305604289999667413014) (lf 16175177963) (lf 16175177963)) (lf 819747500218302504))) (node (node (node (lf 1122313) (lf 119853479051275) (lf 1122313) (lf 1122313)) (node (lf 129204227498147) (lf 9150539929242110165056) (lf 129204227498147) (lf 129204227498147)) (node (lf 1744981) (lf 1103500669920936016) (lf 1744981) (lf 1744981)) (node (lf 1007723) (lf 1044953871812329508) (lf 1007723) (lf 1007723))) (node (node (lf 14026940553) (lf 8855301932278463594524) (lf 14026940553) (lf 14026940553)) (node (lf 135802505322647) (lf 8634058127770183745620) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765696388194831515674) (lf 7674611221371986198536) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3473717)) (node (node (lf 14698143899) (lf 8265105207707556298792) (lf 14698143899) (lf 14698143899)) (node (lf 117111747289283) (lf 9150666047623862812768) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400238163494748198) (lf 7453223273088327909388) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457383)) (node (node (lf 15100813457) (lf 9150638997438796218412) (lf 15100813457) (lf 15100813457)) (node (lf 130306155323589) (lf 1103473178237517846) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080995317913796814) (lf 7305793441184017317910) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 954857688331354156)))) (node (node (node (node (lf 1204357) (lf 100062269456395) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 8265096208204882935862) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027448519) (lf 1103473179177041956) (lf 14027448519) (lf 14027448519)) (node (lf 1007735) (lf 7231844337501482516506) (lf 1007735) (lf 1007735))) (node (node (lf 112709673787525) (lf 1080990363466727526) (lf 112709673787525) (lf 112709673787525)) (node (lf 3154468903) (lf 1035933474257403968) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 8190984947447971807240) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 7305793463174249873470) (lf 3244301) (lf 3244301))) (node (node (lf 5704425477) (lf 10469802012) (lf 5704425477) (lf 5704425477)) (node (lf 12013887643) (lf 9150666041026793046100) (lf 12013887643) (lf 12013887643)) (node (lf 123710025162911) (lf 8191291192222633558024) (lf 123710025162911) (lf 123710025162911)) (lf 3342663)) (node (node (lf 87971467526284) (lf 7896026213243641315372) (lf 87971467526284) (lf 87971467526284)) (node (lf 4765294601) (lf 134703462965318) (lf 4765294601) (lf 4765294601)) (node (lf 9076870067985174806694) (lf 6125012668180596998164) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481))) (node (node (node (lf 2483101701) (lf 1080969472745799744) (lf 2483101701) (lf 2483101701)) (node (lf 100616656707747) (lf 8634085132875273601078) (lf 100616656707747) (lf 100616656707747)) (node (lf 101553901350691461298487312) (lf 134705745018918) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023603) (lf 8781397864592202580000) (lf 2023603) (lf 2023603))) (node (node (lf 385035) (lf 756690506016423964) (lf 385035) (lf 385035)) (node (lf 105564660367504) (lf 8855392030659290234956) (lf 105564660367504) (lf 105564660367504)) (node (lf 9076798002144061472918) (lf 1044917586049024008) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244315) (lf 1071984267817238596) (lf 3244315) (lf 3244315))) (node (node (lf 14429708439) (lf 7896026211044618059816) (lf 14429708439) (lf 14429708439)) (node (lf 12953575583) (lf 8634112172065223917654) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179345) (lf 7305577262904345001996) (lf 123710025179345) (lf 123710025179345)) (lf 3490133)) (node (node (lf 10671579287) (lf 7822338316140471222316) (lf 10671579287) (lf 10671579287)) (node (lf 120410416455883) (lf 1103500665089097736) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355992207350703931434) (lf 7305793440084505690132) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 774704900767711243))) (node (node (node (lf 13221666949) (lf 1117009265149542484) (lf 13221666949) (lf 13221666949)) (node (lf 11342766217) (lf 8265060184905422045248) (lf 11342766217) (lf 11342766217)) (node (lf 6107603027) (lf 1103503967650562116) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 1044926384021225508) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 8043600157037493141532) (lf 1140957193) (lf 1140957193)) (node (lf 303125) (lf 126457528238156) (lf 303125) (lf 303125)) (node (lf 136904298930391) (lf 7305649318299359805448) (lf 136904298930391) (lf 136904298930391)) (lf 3309863)) (node (node (lf 87970997764232) (lf 918826689671823400) (lf 87970997764232) (lf 87970997764232)) (node (lf 15235326147) (lf 128657491050586) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 8781343810401557757964) (lf 15504007363) (lf 15504007363)) (lf 3440993)) (node (node (lf 106113677910173) (lf 119858310889516) (lf 106113677910173) (lf 106113677910173)) (node (lf 42336231399437) (lf 1103472078591655956) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177901) (lf 1044923084546768918) (lf 16175177901) (lf 16175177901)) (lf 92368037249064))) (node (node (node (lf 11342585993) (lf 123154362826848) (lf 11342585993) (lf 11342585993)) (node (lf 1417261) (lf 963875880085143616) (lf 1417261) (lf 1417261)) (node (lf 1531272257522515988) (lf 1103512764549021776) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007277) (lf 7969849215037097885734) (lf 2007277) (lf 2007277))) (node (node (lf 1204243) (lf 112160655638556) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161174) (lf 1008922871475208276) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122060489244874) (lf 7969849198544423469064) (lf 122060489244874) (lf 122060489244874)) (lf 3227961)) (node (node (lf 18143888236565) (lf 117659019165736) (lf 18143888236565) (lf 18143888236565)) (node (lf 112163408068740) (lf 1080990361923141732) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805726957799) (lf 7453250294686092181516) (lf 135805726957799) (lf 135805726957799)) (lf 3457387)) (node (node (lf 1335331) (lf 136350985551916) (lf 1335331) (lf 1335331)) (node (lf 1062963875027697860) (lf 1103490770423824406) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1974385) (lf 8781532967083465801750) (lf 1974385) (lf 1974385)) (lf 94564711235595))))) (node (node (node (node (node (lf 155653) (lf 1080958476085461003) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 8265006136212335362102) (lf 11476967587) (lf 11476967587)) (node (lf 1695823) (lf 1103490770692259866) (lf 1695823) (lf 1695823)) (node (lf 24696987728) (lf 7969930271034297679894) (lf 24696987728) (lf 24696987728))) (node (node (lf 614411) (lf 1080987064931844192) (lf 614411) (lf 614411)) (node (lf 11068316684945203691532) (lf 117660629778496) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1098997070630109380) (lf 134706148212846) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3318163) (lf 7674737338654227218470) (lf 3318163) (lf 3318163))) (node (node (lf 10403094675) (lf 116558702215196) (lf 10403094675) (lf 10403094675)) (node (lf 450601) (lf 1053958868151599188) (lf 450601) (lf 450601)) (node (lf 1826911) (lf 8191237149027105013768) (lf 1826911) (lf 1826911)) (lf 3309887)) (node (node (lf 10478020867438799962124) (lf 123156577386536) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 6912925767) (lf 16107044964) (lf 6912925767) (lf 6912925767)) (node (lf 128108608413863) (lf 1044942875085275148) (lf 128108608413863) (lf 128108608413863)) (lf 3309935))) (node (node (node (lf 1597575) (lf 12214919222) (lf 1597575) (lf 1597575)) (node (lf 94569275629730) (lf 8265105215404137693238) (lf 94569275629730) (lf 94569275629730)) (node (lf 16040714443) (lf 936838890701586468) (lf 16040714443) (lf 16040714443)) (node (lf 1007667) (lf 7674611231267590848538) (lf 1007667) (lf 1007667))) (node (node (lf 112711552835717) (lf 15704580202) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 9150620994035402981440) (lf 7449600047) (lf 7449600047)) (node (lf 135804250415303) (lf 7305577260705321746440) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211535) (lf 7969930293024530235454) (lf 3211535) (lf 3211535))) (node (node (lf 14295408773) (lf 9150666010240467468316) (lf 14295408773) (lf 14295408773)) (node (lf 104465551409306) (lf 9150566962934502342742) (lf 104465551409306) (lf 104465551409306)) (node (lf 1008928926708973726) (lf 8781623031379431981064) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3195211)) (node (node (lf 6375612447) (lf 100067101294636) (lf 6375612447) (lf 6375612447)) (node (lf 5436383241) (lf 666607519896076296) (lf 5436383241) (lf 5436383241)) (node (lf 136355549880550) (lf 6051252713483388846100) (lf 136355549880550) (lf 136355549880550)) (lf 3506553))) (node (node (node (lf 2483200005) (lf 1080976069815566412) (lf 2483200005) (lf 2483200005)) (node (lf 1035920284480454790) (lf 1116992771199893558) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 123709085556881) (lf 134705745051690) (lf 123709085556881) (lf 123709085556881)) (node (lf 2040053) (lf 1044942876427452448) (lf 2040053) (lf 2040053))) (node (node (lf 1187979) (lf 6715389547731715719196) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 8634040108973627719756) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 6051252706886319079432) (lf 66526426882133) (lf 66526426882133)) (node (lf 3473693) (lf 1044953874094030918) (lf 3473693) (lf 3473693))) (node (node (lf 7896026205551422750854) (lf 7527136365566029725736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592289) (lf 128657222615126) (lf 4362592289) (lf 4362592289)) (node (lf 123709958062240) (lf 1044916486805815308) (lf 123709958062240) (lf 123709958062240)) (lf 3490135)) (node (node (lf 14966841503) (lf 112161729380396) (lf 14966841503) (lf 14966841503)) (node (lf 120410416439491) (lf 1103472078054785036) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411765419) (lf 7969885233938512265236) (lf 131407411765419) (lf 131407411765419)) (lf 1008892087498440732))) (node (node (node (lf 188423) (lf 1035945571099918422) (lf 188423) (lf 188423)) (node (lf 128104447385737) (lf 112163071557696) (lf 128104447385737) (lf 128104447385737)) (node (lf 14295916691) (lf 936857582399258694) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 1044942876695887908) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 7822284264148849655836) (lf 5436088337) (lf 5436088337)) (node (lf 4228309015) (lf 136353133035596) (lf 4228309015) (lf 4228309015)) (node (lf 16711885013) (lf 7305658325498614562824) (lf 16711885013) (lf 16711885013)) (lf 3309867)) (node (node (lf 1269787) (lf 8265096200508301541416) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 1080987063388242016) (lf 15235375299) (lf 15235375299)) (node (lf 195719848542276) (lf 7231844329804901122060) (lf 195719848542276) (lf 195719848542276)) (lf 3391845)) (node (node (lf 10805813393) (lf 1053936877919043628) (lf 10805813393) (lf 10805813393)) (node (lf 1495239061920055308) (lf 1103496267847827476) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 61030076833839) (lf 7305658333195195957270) (lf 61030076833839) (lf 61030076833839)) (lf 1116985074618007559)))) (node (node (node (node (lf 548875) (lf 11543863340) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 8855301946572114755638) (lf 12013854883) (lf 12013854883)) (node (lf 5302214727) (lf 1103475377931894816) (lf 5302214727) (lf 5302214727)) (node (lf 16175194345) (lf 1044953870872805398) (lf 16175194345) (lf 16175194345))) (node (node (lf 1663115) (lf 131950455947364) (lf 1663115) (lf 1663115)) (node (lf 15906218155) (lf 119859653066816) (lf 15906218155) (lf 15906218155)) (node (lf 1098997070629994644) (lf 6051162634893771505672) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3178761) (lf 7969930279830390702118) (lf 3178761) (lf 3178761))) (node (node (lf 12013756563) (lf 117658213859356) (lf 12013756563) (lf 12013756563)) (node (lf 532521) (lf 8634112170965712289876) (lf 532521) (lf 532521)) (node (lf 53332690001951) (lf 7674737322161552801800) (lf 53332690001951) (lf 53332690001951)) (lf 3522881)) (node (node (lf 88521223397517) (lf 8855473075661373751336) (lf 88521223397517) (lf 88521223397517)) (node (lf 963883583311200390) (lf 131956831289446) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407143297191) (lf 1044949472155140108) (lf 131407143297191) (lf 131407143297191)) (lf 3457393))) (node (node (node (lf 1335443) (lf 963875882702389312) (lf 1335443) (lf 1335443)) (node (lf 94569275629700) (lf 9150548930943806783542) (lf 94569275629700) (lf 94569275629700)) (node (lf 1712209) (lf 127554355683364) (lf 1712209) (lf 1712209)) (node (lf 13651140118577370775602) (lf 7674584212968361459744) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 7527046280383705464964) (lf 16644104312) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953428113) (lf 128655746220096) (lf 12953428113) (lf 12953428113)) (node (lf 122609976533143) (lf 6051207670890045292552) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162391) (lf 1044943978355015748) (lf 3162391) (lf 3162391))) (node (node (lf 10256632915856606773254) (lf 7084324435803647606824) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 499757) (lf 8634085150467459645526) (lf 499757) (lf 499757)) (node (lf 1843297) (lf 5682263784414951669772) (lf 1843297) (lf 1843297)) (lf 3490125)) (node (node (lf 4228112407) (lf 8043645201829859950636) (lf 4228112407) (lf 4228112407)) (node (lf 1477229060987322376) (lf 1103475376321282056) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1117024664621465768) (lf 7231844334202947633172) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3391869))) (node (node (node (lf 10000343173) (lf 116557293060180) (lf 10000343173) (lf 10000343173)) (node (lf 2751782949) (lf 9150639002936354357302) (lf 2751782949) (lf 2751782949)) (node (lf 1008921229322190992) (lf 1103490773510832196) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147479) (lf 1044949473497317408) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302667) (lf 774704904525938716) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 9150566957436944203852) (lf 12282388627) (lf 12282388627)) (node (lf 6510288981) (lf 7305631303900850290696) (lf 6510288981) (lf 6510288981)) (node (lf 3211553) (lf 1071984268219891786) (lf 3211553) (lf 3211553))) (node (node (lf 10805764233) (lf 864783494143279144) (lf 10805764233) (lf 10805764233)) (node (lf 1597507) (lf 123159932829786) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 6125012663782550487052) (lf 1859683) (lf 1859683)) (lf 3473755)) (node (node (lf 10625612834976808796176) (lf 116559775957036) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8043708269824413548682) (lf 1103489670241091596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071986469458493610) (lf 1044953870738587668) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 1116978478555529244))) (node (node (node (lf 1237127) (lf 1117010364392734806) (lf 1237127) (lf 1237127)) (node (lf 10994466657705893576714) (lf 8486457142587358347328) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698569923) (lf 127556637384774) (lf 14698569923) (lf 14698569923)) (node (lf 136905708437720) (lf 7969930278730879074340) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14026940557) (lf 864776897073512476) (lf 14026940557) (lf 14026940557)) (node (lf 100617327796375) (lf 8634040113371674230868) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 1044926382142177288) (lf 52232909840411) (lf 52232909840411)) (lf 3522861)) (node (node (lf 120407194837147) (lf 8855392010868080934952) (lf 120407194837147) (lf 120407194837147)) (node (lf 6778626117) (lf 126458870415456) (lf 6778626117) (lf 6778626117)) (node (lf 1892455) (lf 6272631652368769122316) (lf 1892455) (lf 1892455)) (lf 3539301)) (node (node (lf 123705863938193) (lf 8855473077860397006892) (lf 123705863938193) (lf 123705863938193)) (node (lf 130305886871749) (lf 134705744871444) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192090831) (lf 7305766419586253045782) (lf 132507192090831) (lf 132507192090831)) (lf 918828887084204043)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963870384875814966) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 9150503894947532996662) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731143) (lf 1103500666699710496) (lf 7449731143) (lf 7449731143)) (node (lf 16175177937) (lf 6125039693076896153626) (lf 16175177937) (lf 16175177937))) (node (node (lf 81000833945388945089052676) (lf 1106020) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15906218125) (lf 8855446067257749012544) (lf 15906218125) (lf 15906218125)) (node (lf 48934106488855) (lf 7305541231908302716936) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293449) (lf 7674728333653995716650) (lf 3293449) (lf 3293449))) (node (node (lf 5704425491) (lf 123155772080156) (lf 5704425491) (lf 5704425491)) (node (lf 1405189058732671016) (lf 8855491114249139077204) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 123710025195727) (lf 8781541966586139164680) (lf 123710025195727) (lf 123710025195727)) (lf 3227975)) (node (node (lf 87971467575444) (lf 131952670539816) (lf 87971467575444) (lf 87971467575444)) (node (lf 8486466157489704943750) (lf 136355146301546) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8781695141208057757862) (lf 6124994653782087483412) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424627))) (node (node (node (lf 1089541) (lf 1035933476472012864) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 9150566945342316298294) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192781) (lf 1103490771497566246) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007219) (lf 7453232291282698944544) (lf 2007219) (lf 2007219))) (node (node (lf 253969) (lf 6715371533333206204444) (lf 253969) (lf 253969)) (node (lf 16174817449) (lf 954875277900152908) (lf 16174817449) (lf 16174817449)) (node (lf 8191327264458147414166) (lf 7674521149379438624776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293463) (lf 1044949475913236548) (lf 3293463) (lf 3293463))) (node (node (lf 12282159251) (lf 7084369471799921393704) (lf 12282159251) (lf 12282159251)) (node (lf 11732417495893667069982) (lf 1053959967663226966) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457315920) (lf 6272559594774731063308) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391829)) (node (node (lf 10805829783) (lf 8633941012189639344172) (lf 10805829783) (lf 10805829783)) (node (lf 99739700883462732043010058) (lf 1103490769484300296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355992209000575549514) (lf 1044925283435839508) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3506557))) (node (node (node (lf 11074117765) (lf 1053958868151468043) (lf 11074117765) (lf 11074117765)) (node (lf 1333088032240467976) (lf 136351656640566) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1080987069898653840) (lf 936856482887630916) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7986667575) (lf 7305658340891777351716) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695903) (lf 94568469331996) (lf 1695903) (lf 1695903)) (node (lf 417829) (lf 1117004865827799116) (lf 417829) (lf 417829)) (node (lf 123709622509781) (lf 8781370829800298774536) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211559) (lf 1071984268622544976) (lf 3211559) (lf 3211559))) (node (node (lf 14563942549) (lf 105564391079976) (lf 14563942549) (lf 14563942549)) (node (lf 13356277955) (lf 9150621008329054142554) (lf 13356277955) (lf 13356277955)) (node (lf 6778806307) (lf 7305604284502109274124) (lf 6778806307) (lf 6778806307)) (lf 3342687)) (node (node (lf 10625756967207516225552) (lf 117659287601196) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8634058124478159274122) (lf 1103500665357533196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726093) (lf 7231844335302459260950) (lf 15906726093) (lf 15906726093)) (lf 954855489039663144))) (node (node (node (lf 2751602697) (lf 1053962166686400523) (lf 2751602697) (lf 2751602697)) (node (lf 15772000427) (lf 116561118134336) (lf 15772000427) (lf 15772000427)) (node (lf 46734814781461) (lf 972891876976427088) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007707) (lf 1044957170347261988) (lf 1007707) (lf 1007707))) (node (node (lf 1319057) (lf 9150449837458353291292) (lf 1319057) (lf 1319057)) (node (lf 135801968320663) (lf 8855419056655101018196) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066955) (lf 7231979435594699227144) (lf 122610245066955) (lf 122610245066955)) (lf 3506485)) (node (node (lf 14698111123) (lf 8486466136592473571368) (lf 14698111123) (lf 14698111123)) (node (lf 117111747289221) (lf 131956428636256) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777123) (lf 7969732107153134878732) (lf 131407277777123) (lf 131407277777123)) (lf 3359083)) (node (node (lf 15101075617) (lf 128654404042796) (lf 15101075617) (lf 15101075617)) (node (lf 114912724033677) (lf 1103486372377247766) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957436268750) (lf 7453367393773962166294) (lf 131957436268750) (lf 131957436268750)) (lf 981879282806915083)))) (node (node (node (node (lf 1335429) (lf 1035927978913873974) (lf 1335429) (lf 1335429)) (node (lf 6778331173) (lf 954863183272247350) (lf 6778331173) (lf 6778331173)) (node (lf 14966989007) (lf 1103486373316771876) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 7969714100451206758426) (lf 974947) (lf 974947))) (node (node (lf 95118293082253) (lf 15436144742) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 1053947873035321408) (lf 4228243499) (lf 4228243499)) (node (lf 103367511405016791359471638) (lf 1044912088490803208) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260685) (lf 7969876249829001691198) (lf 3260685) (lf 3260685))) (node (node (lf 10537312403) (lf 9150620974244193681436) (lf 10537312403) (lf 10537312403)) (node (lf 12752142506) (lf 131955623329876) (lf 12752142506) (lf 12752142506)) (node (lf 122610245099727) (lf 1044949471886704648) (lf 122610245099727) (lf 122610245099727)) (lf 3408201)) (node (node (lf 1302559) (lf 8264961094718503436332) (lf 1302559) (lf 1302559)) (node (lf 5973352519) (lf 134704134053968) (lf 5973352519) (lf 5973352519)) (node (lf 136905372803303) (lf 6272586620770541846548) (lf 136905372803303) (lf 136905372803303)) (lf 3408249))) (node (node (node (lf 4630585349) (lf 1116998269764829248) (lf 4630585349) (lf 4630585349)) (node (lf 127004935774371) (lf 9150593966940080570422) (lf 127004935774371) (lf 127004935774371)) (node (lf 123709085573325) (lf 1103489672254357546) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 7453250305681208459296) (lf 1859795) (lf 1859795))) (node (node (lf 385031) (lf 8486258964412544385052) (lf 385031) (lf 385031)) (node (lf 131954281644200) (lf 9150539935839179931724) (lf 131954281644200) (lf 131954281644200)) (node (lf 9076798001593970114710) (lf 8781325793804024987656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277083) (lf 7969930297422576746566) (lf 3277083) (lf 3277083))) (node (node (lf 14429905047) (lf 8264961092519480180776) (lf 14429905047) (lf 14429905047)) (node (lf 106115691372703) (lf 8855473100950141190230) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025179297) (lf 7453151215494289850380) (lf 123710025179297) (lf 123710025179297)) (lf 3539285)) (node (node (lf 12819095707) (lf 7896125292435443646508) (lf 12819095707) (lf 12819095707)) (node (lf 129206509478091) (lf 134705744773128) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407546245291) (lf 7674728321559367811092) (lf 131407546245291) (lf 131407546245291)) (lf 819740903148535836))) (node (node (node (lf 13221798021) (lf 14228185172) (lf 13221798021) (lf 13221798021)) (node (lf 15637749927) (lf 918839883811356736) (lf 15637749927) (lf 15637749927)) (node (lf 6107619411) (lf 134705745264708) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 7453250307880231714852) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731789) (lf 819740900799725596) (lf 2214731789) (lf 2214731789)) (node (lf 4093943829) (lf 9150639015030982262860) (lf 4093943829) (lf 4093943829)) (node (lf 15101272279) (lf 7674584199774221926408) (lf 15101272279) (lf 15101272279)) (lf 3326247)) (node (node (lf 118757994446996) (lf 8855355982071061905448) (lf 118757994446996) (lf 118757994446996)) (node (lf 13624729795) (lf 131956025983066) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 6051252709085342334988) (lf 15504007331) (lf 15504007331)) (lf 3473761)) (node (node (lf 123705863954589) (lf 8486511174787770613804) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388872717) (lf 1103473178103300116) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 7305649325995941199894) (lf 15906480301) (lf 15906480301)) (lf 1035920282332479528))) (node (node (node (lf 756683911430455428) (lf 123152013983755) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538124898341) (lf 8486466149786613104704) (lf 33538124898341) (lf 33538124898341)) (node (lf 12544182333624451366932) (lf 1103503968992739416) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1999084) (lf 8191210143922015158310) (lf 1999084) (lf 1999084))) (node (node (lf 1543675923) (lf 8265096193911231774748) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 8634085149367948017748) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122060489244826) (lf 7305793433487435923464) (lf 122060489244826) (lf 122060489244826)) (lf 3277113)) (node (node (lf 18143888236557) (lf 8486484150990983086120) (lf 18143888236557) (lf 18143888236557)) (node (lf 116561454579844) (lf 1117019159478976612) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407277777095) (lf 7674611223571009454092) (lf 131407277777095) (lf 131407277777095)) (lf 3506539)) (node (node (lf 2617548835) (lf 7527136373262611120182) (lf 2617548835) (lf 2617548835)) (node (lf 936861435992506508) (lf 1103496267982045206) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 202317723713616) (lf 7674737329858134196246) (lf 202317723713616) (lf 202317723713616)) (lf 94567328940076))))) (node (node (node (node (node (lf 286725) (lf 1116987274648551468) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 864791190724673590) (lf 12013838499) (lf 12013838499)) (node (lf 5436465223) (lf 909811795379175450) (lf 5436465223) (lf 5436465223)) (node (lf 132507192107241) (lf 8191291199919214952470) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1155211) (lf 15033491552) (lf 1155211) (lf 1155211)) (node (lf 1351112876580175884) (lf 981890278594658368) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 1098997070630109332) (lf 5460866824533992112136) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3416479) (lf 7969885243834116915238) (lf 3416479) (lf 3416479))) (node (node (lf 10403111059) (lf 8265105201110486532124) (lf 10403111059) (lf 10403111059)) (node (lf 991287) (lf 1080980466318475348) (lf 991287) (lf 991287)) (node (lf 53332690034775) (lf 1044942874816839688) (lf 53332690034775) (lf 53332690034775)) (lf 3350935)) (node (node (lf 10478020865789331144716) (lf 1080956277062664232) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 98531217821735768159698950) (lf 16643981412) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 7674737324360576057356) (lf 131407143526599) (lf 131407143526599)) (lf 3375473))) (node (node (node (lf 1204363) (lf 12214951990) (lf 1204363) (lf 1204363)) (node (lf 774711505958748292) (lf 963870382527004726) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14966972615) (lf 1103500666968145956) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 7674737332057157451802) (lf 811091) (lf 811091))) (node (node (lf 112711552966797) (lf 15704342539) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953428137) (lf 126456722931776) (lf 12953428137) (lf 12953428137)) (node (lf 119311441649815) (lf 1044916486537379848) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244303) (lf 8191327250706466537534) (lf 3244303) (lf 3244303))) (node (node (lf 117108525670533) (lf 131951865233436) (lf 117108525670533) (lf 117108525670533)) (node (lf 532541) (lf 119861129461846) (lf 532541) (lf 532541)) (node (lf 1008928926708908190) (lf 1044957168468213768) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342667)) (node (node (lf 2080595991) (lf 7527136367765052981292) (lf 2080595991) (lf 2080595991)) (node (lf 5973254153) (lf 1103464381204840456) (lf 5973254153) (lf 5973254153)) (node (lf 1117024664621465768) (lf 6125039689778361270292) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 963886877550231636) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981128999046) (lf 12214632502) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 132505178579089) (lf 1103489673596534846) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007253) (lf 7674737335355692335136) (lf 2007253) (lf 2007253))) (node (node (lf 1187975) (lf 7084324429206577840156) (lf 1187975) (lf 1187975)) (node (lf 450611) (lf 9150548943038434689100) (lf 450611) (lf 450611)) (node (lf 6510288983) (lf 6125039683181291503624) (lf 6510288983) (lf 6510288983)) (node (lf 3490077) (lf 8781623065464292442182) (lf 3490077) (lf 3490077))) (node (node (lf 10805764245) (lf 7822284270745919422504) (lf 10805764245) (lf 10805764245)) (node (lf 1441187619047702560) (lf 131955757547606) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 123709957996704) (lf 8781316788803793485836) (lf 123709957996704) (lf 123709957996704)) (lf 3359067)) (node (node (lf 1318945) (lf 954857685714108460) (lf 1318945) (lf 1318945)) (node (lf 129206509461699) (lf 738667312957390860) (lf 129206509461699) (lf 129206509461699)) (node (lf 129207851638955) (lf 1044943975133790228) (lf 129207851638955) (lf 129207851638955)) (lf 85771235917852))) (node (node (node (lf 319495) (lf 1053959969609433174) (lf 319495) (lf 319495)) (node (lf 15637749897) (lf 7896161332227578953792) (lf 15637749897) (lf 15637749897)) (node (lf 14698602707) (lf 1103500669249847366) (lf 14698602707) (lf 14698602707)) (node (lf 206716307161176) (lf 7674737337554715590692) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 9731940489) (lf 7896071240443822080028) (lf 9731940489) (lf 9731940489)) (node (lf 3691307031) (lf 8043744303011894837332) (lf 3691307031) (lf 3691307031)) (node (lf 16711950553) (lf 7674593206973476683784) (lf 16711950553) (lf 16711950553)) (lf 3440941)) (node (node (lf 10404098780955983101962) (lf 954855486690852904) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8338874188302428700867) (lf 1117015860944076896) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848542244) (lf 7305631306099873546252) (lf 195719848542244) (lf 195719848542244)) (lf 3424613)) (node (node (lf 12953329821) (lf 1116987273641754668) (lf 12953329821) (lf 12953329821)) (node (lf 114912724082885) (lf 936830094608564244) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503521126143398363182) (lf 7674593214670058078230) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1116985074618007563)))) (node (node (node (node (lf 286739) (lf 864791193073483830) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 9150449851752004452406) (lf 15235080355) (lf 15235080355)) (node (lf 6375989323) (lf 1103490771094913056) (lf 6375989323) (lf 6375989323)) (node (lf 16175194321) (lf 8781623039076013375510) (lf 16175194321) (lf 16175194321))) (node (node (lf 1155085) (lf 131948912345099) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 1008911876358930496) (lf 130303739125901) (lf 130303739125901)) (node (lf 1761367) (lf 6124949611188743929864) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 8191291208715307974694) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 9150566931048665137180) (lf 14161240211) (lf 14161240211)) (node (lf 991297) (lf 8855473099850629562452) (lf 991297) (lf 991297)) (node (lf 105784551419033653416149022) (lf 7969885227341442498568) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3547567)) (node (node (lf 86322065875085) (lf 126455112319016) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035941177349128326) (lf 136354877866086) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805189808295) (lf 1044953870201716748) (lf 135805189808295) (lf 135805189808295)) (lf 3482023))) (node (node (node (lf 1597587) (lf 1008911878707740736) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 117659958689846) (lf 56628540153895) (lf 56628540153895)) (node (lf 6510223439) (lf 1103512761596231716) (lf 6510223439) (lf 6510223439)) (node (lf 2023669) (lf 1044925284241145888) (lf 2023669) (lf 2023669))) (node (node (lf 7527046286980976582794) (lf 16643981323) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174817453) (lf 9150666030031676768320) (lf 16174817453) (lf 16174817453)) (node (lf 135804653068439) (lf 6124994647185017716744) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211543) (lf 8781541999571487998020) (lf 3211543) (lf 3211543))) (node (node (lf 10256777031044682629126) (lf 8043555127638289121320) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 499741) (lf 9150593984532266614870) (lf 499741) (lf 499741)) (node (lf 53332690018385) (lf 5903624713299868942348) (lf 53332690018385) (lf 53332690018385)) (lf 3539277)) (node (node (lf 6375596055) (lf 8265006130714777223212) (lf 6375596055) (lf 6375596055)) (node (lf 1477229061658411016) (lf 1103486371437723656) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 136355549880488) (lf 7305631310497920057364) (lf 136355549880488) (lf 136355549880488)) (lf 3416479))) (node (node (node (lf 11074084997) (lf 116554944118795) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 128655075131446) (lf 22542605918217) (lf 22542605918217)) (node (lf 1080978823360118928) (lf 891820486613844036) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121147447) (lf 8781587015776552484896) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695883) (lf 8486276978811053899804) (lf 1695883) (lf 1695883)) (node (lf 1466531) (lf 119860458373196) (lf 1466531) (lf 1466531)) (node (lf 66526963769429) (lf 7453205256490795139080) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244321) (lf 1044953874765119568) (lf 3244321) (lf 3244321))) (node (node (lf 14563942551) (lf 8486367057400671240232) (lf 14563942551) (lf 14563942551)) (node (lf 4765294659) (lf 1053962166686482522) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 6272586616372495335436) (lf 6913040483) (lf 6913040483)) (lf 3490139)) (node (node (lf 10625756950164884652048) (lf 8043744281021662281772) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8634004080183119200394) (lf 1103490769752735756) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1062978719843958954) (lf 1044957169273520148) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 1116978478823964700))) (node (node (node (lf 1368199) (lf 14362402902) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 8634031095177303195712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569875) (lf 1103512763877933126) (lf 14698569875) (lf 14698569875)) (node (lf 1121531563521933528) (lf 1044949473765752868) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805715081) (lf 8486367050803601473564) (lf 10805715081) (lf 10805715081)) (node (lf 105015642742935) (lf 9150548947436481200212) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844703002698) (lf 7305676339897124077576) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3391797)) (node (node (lf 10537361555) (lf 9150539916047970631720) (lf 10537361555) (lf 10537361555)) (node (lf 6778691653) (lf 9150639026026098540640) (lf 6778691653) (lf 6778691653)) (node (lf 61029808136231) (lf 7231862344203410636812) (lf 61029808136231) (lf 61029808136231)) (lf 3359079)) (node (node (lf 123708011454621) (lf 9150620983040286703660) (lf 123708011454621) (lf 123708011454621)) (node (lf 112713566560397) (lf 1103469879702585366) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411994831) (lf 7969849206241004863510) (lf 131407411994831) (lf 131407411994831)) (lf 954857688062918700)))) (node (node (node (node (lf 1106053) (lf 1008906381149601846) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 112162400469046) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 1103503965234642976) (lf 7449862223) (lf 7449862223)) (node (lf 16175145169) (lf 6272613645666841002010) (lf 16175145169) (lf 16175145169))) (node (node (lf 81000834017446539126980612) (lf 819211) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 9150593972437638709312) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641372183) (lf 7453115184498247565320) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 8191264189316566958122) (lf 3178765) (lf 3178765))) (node (node (lf 1946329093) (lf 1035913683048103964) (lf 1946329093) (lf 1946329093)) (node (lf 12819259547) (lf 9150639019429028773972) (lf 12819259547) (lf 12819259547)) (node (lf 123710025195679) (lf 7674755336560062316552) (lf 123710025195679) (lf 123710025195679)) (lf 3260743)) (node (node (lf 87971467575436) (lf 136350717116456) (lf 87971467575436) (lf 87971467575436)) (node (lf 5436399685) (lf 136355548954736) (lf 5436399685) (lf 5436399685)) (node (lf 9076843046387410583718) (lf 7305586274501646270484) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506547))) (node (node (node (lf 872488965) (lf 1053947874981527616) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952419553286) (lf 119858981978166) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7584096337) (lf 1103496269055787046) (lf 7584096337) (lf 7584096337)) (node (lf 2023651) (lf 7674593220167616217120) (lf 2023651) (lf 2023651))) (node (node (lf 385041) (lf 7084306414808068325404) (lf 385041) (lf 385041)) (node (lf 16174620817) (lf 8486457149184428113996) (lf 16174620817) (lf 16174620817)) (node (lf 9076798002144061571222) (lf 7969669054559328321544) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326231) (lf 1044953873959813188) (lf 3326231) (lf 3326231))) (node (node (lf 14429642899) (lf 7527091329569755938856) (lf 14429642899) (lf 14429642899)) (node (lf 11732417495893667069982) (lf 1117010363385938006) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457315872) (lf 7010429357724455305228) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424597)) (node (node (lf 12819112095) (lf 9150449846254446313516) (lf 12819112095) (lf 12819112095)) (node (lf 99740291179273090748661770) (lf 1103492968507588616) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355992209000575549482) (lf 7305658332095684329492) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3539325))) (node (node (node (lf 13221601413) (lf 1080980467862077524) (lf 13221601413) (lf 13221601413)) (node (lf 11342766245) (lf 7822338327135587500096) (lf 11342766245) (lf 11342766245)) (node (lf 1728595) (lf 1103500669115629636) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 7674593222366639472676) (lf 16712130791) (lf 16712130791))) (node (node (lf 927828394321723526) (lf 7527091322972686172188) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 499749) (lf 13691027532) (lf 499749) (lf 499749)) (node (lf 136903762043093) (lf 6125057697579801018376) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227943) (lf 1071984269159415896) (lf 3227943) (lf 3227943))) (node (node (lf 14563844233) (lf 7822338313941447966760) (lf 14563844233) (lf 14563844233)) (node (lf 13624713411) (lf 126458467762266) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 7453178237092054122508) (lf 7181492323) (lf 7181492323)) (lf 3375457)) (node (node (lf 10625756967207516209168) (lf 8634058105779951190060) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1679437) (lf 134705744805900) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 7305631311597431685142) (lf 15906726061) (lf 15906726061)) (lf 963862688294420520))) (node (node (node (lf 9740061023700435124228) (lf 14630838362) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15771984035) (lf 8043744292016778559552) (lf 15771984035) (lf 15771984035)) (node (lf 48933972254741) (lf 134705745363024) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007677) (lf 1071984265669754916) (lf 1007677) (lf 1007677))) (node (node (lf 14027071633) (lf 105563585773596) (lf 14027071633) (lf 14027071633)) (node (lf 855784546461073558) (lf 9150566961834990714964) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610245001371) (lf 7305766411889671651336) (lf 122610245001371) (lf 122610245001371)) (lf 3522869)) (node (node (lf 8043492070650799079562) (lf 8855401018067335692328) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 116561924366530) (lf 136354475212896) (lf 116561924366530) (lf 116561924366530)) (node (lf 128108608643271) (lf 7231889365801174908940) (lf 128108608643271) (lf 128108608643271)) (lf 3391851)) (node (node (lf 123708011454609) (lf 9150666019036560490540) (lf 123708011454609) (lf 123708011454609)) (node (lf 130306155323533) (lf 1103489670912180246) (lf 130306155323533) (lf 130306155323533)) (node (lf 131957436235982) (lf 7674728322658879438870) (lf 131957436235982) (lf 131957436235982)) (lf 981879286095626284)))) (node (node (node (node (lf 1597573) (lf 1053942377423388726) (lf 1597573) (lf 1597573)) (node (lf 6778363941) (lf 8855392018564662329398) (lf 6778363941) (lf 6778363941)) (node (lf 16040730831) (lf 1103489671851704356) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 7231889373497756303386) (lf 974931) (lf 974931))) (node (node (lf 112710479126669) (lf 15435874315) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468971) (lf 1116998268758032448) (lf 7449468971) (lf 7449468971)) (node (lf 119311441748167) (lf 8781280757807751200776) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293453) (lf 7674737351848366751806) (lf 3293453) (lf 3293453))) (node (node (lf 14295408787) (lf 126454307012636) (lf 14295408787) (lf 14295408787)) (node (lf 12752142490) (lf 136353669906516) (lf 12752142490) (lf 12752142490)) (node (lf 122610245099679) (lf 8781587002582412951560) (lf 122610245099679) (lf 122610245099679)) (lf 3424585)) (node (node (lf 2214846491) (lf 819749696892747820) (lf 2214846491) (lf 2214846491)) (node (lf 5436399625) (lf 16443572347) (lf 5436399625) (lf 5436399625)) (node (lf 132506789404841) (lf 7010456383720266088468) (lf 132506789404841) (lf 132506789404841)) (lf 3424633))) (node (node (node (lf 1409392645) (lf 12886007872) (lf 1409392645) (lf 1409392645)) (node (lf 127005875314855) (lf 123157516910646) (lf 127005875314855) (lf 127005875314855)) (node (lf 132505178595533) (lf 1103490771766001706) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859763) (lf 1044939577892519968) (lf 1859763) (lf 1859763))) (node (node (lf 385055) (lf 8855193845887406506012) (lf 385055) (lf 385055)) (node (lf 131952939434128) (lf 116561923440716) (lf 131952939434128) (lf 131952939434128)) (node (lf 1777753) (lf 5903651732698609958920) (lf 1777753) (lf 1777753)) (node (lf 3326235) (lf 8191291226307494019142) (lf 3326235) (lf 3326235))) (node (node (lf 100615985488019) (lf 819747497869492264) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292319) (lf 9150621006130030886998) (lf 12819292319) (lf 12819292319)) (node (lf 123710025113761) (lf 7674512144379207122956) (lf 123710025113761) (lf 123710025113761)) (lf 3359063)) (node (node (lf 14966579355) (lf 918828888695078956) (lf 14966579355) (lf 14966579355)) (node (lf 120410282221763) (lf 1103512759717183496) (lf 120410282221763) (lf 120410282221763)) (node (lf 130307900137643) (lf 7969876226739257507860) (lf 130307900137643) (lf 130307900137643)) (lf 864776899422322716))) (node (node (node (lf 7231862348606289805445) (lf 1008923973335646294) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402121) (lf 8486421113790339317824) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430150867) (lf 127556503167044) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 7305793448880598712356) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957261) (lf 9150404801462079504412) (lf 5435957261) (lf 5435957261)) (node (lf 1387141673934684180) (lf 128656551526476) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 16711885015) (lf 7969732104954111623176) (lf 16711885015) (lf 16711885015)) (lf 3408169)) (node (node (lf 118757323341960) (lf 9150503887250951602216) (lf 118757323341960) (lf 118757323341960)) (node (lf 14161600707) (lf 136354072559706) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 6125039685380314759180) (lf 15772442819) (lf 15772442819)) (lf 3490145)) (node (node (lf 12953329823) (lf 9150593961442522431532) (lf 12953329823) (lf 12953329823)) (node (lf 1495239061920104516) (lf 1103486372243030036) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1080994218401956012) (lf 7674584207470803320854) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 1035920282600914984))) (node (node (node (lf 106507) (lf 1035951068658057312) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 8634040102376557953088) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531270608053633044) (lf 134705745428568) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195139) (lf 7305793449980110340134) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 954848889621086236) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220062870) (lf 9150593983432754987092) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122060489179290) (lf 7453367386077380771848) (lf 122060489179290) (lf 122060489179290)) (lf 3162431)) (node (node (lf 15944730714125) (lf 119858042454056) (lf 15944730714125) (lf 15944730714125)) (node (lf 954875284410613892) (lf 15435874404) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777063) (lf 8191120057635816423436) (lf 131407277777063) (lf 131407277777063)) (lf 3539307)) (node (node (lf 2885984291) (lf 7822284278442500816950) (lf 2885984291) (lf 2885984291)) (node (lf 1062963875027697804) (lf 134705744887830) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 24696987758) (lf 7969885235038023893014) (lf 24696987758) (lf 24696987758)) (lf 1053936877918584843))))) (node (node (node (node (node (lf 155659) (lf 1116987274916986924) (lf 155659) (lf 155659)) (node (lf 15235063971) (lf 8486367065097252634678) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 1103472079396962336) (lf 6376005711) (lf 6376005711)) (node (lf 16175194349) (lf 1044949472826228758) (lf 16175194349) (lf 16175194349))) (node (node (lf 1269899) (lf 126452897726564) (lf 1269899) (lf 1269899)) (node (lf 11611234469) (lf 8634058116775067467840) (lf 11611234469) (lf 11611234469)) (node (lf 9002984002601856041108) (lf 5534653800828964536328) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3482023) (lf 8191246172719034187814) (lf 3482023) (lf 3482023))) (node (node (lf 12013723795) (lf 963856088875843612) (lf 12013723795) (lf 12013723795)) (node (lf 4362526761) (lf 1117009263874310228) (lf 4362526761) (lf 4362526761)) (node (lf 53332690034767) (lf 8781532959386884407304) (lf 53332690034767) (lf 53332690034767)) (lf 3408193)) (node (node (lf 10478020867438799912972) (lf 1116985074618499112) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 127008023044291) (lf 128658296356966) (lf 127008023044291) (lf 127008023044291)) (node (lf 127008828350631) (lf 1044946173620207628) (lf 127008828350631) (lf 127008828350631)) (lf 3408241))) (node (node (node (lf 1335435) (lf 954868683179196480) (lf 1335435) (lf 1335435)) (node (lf 92370051022980) (lf 8634040096878999814198) (lf 92370051022980) (lf 92370051022980)) (node (lf 16040714439) (lf 1103503965503078436) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 7969885237237047148570) (lf 811059) (lf 811059))) (node (node (lf 6346382602072256233604) (lf 1117024658043895920) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11611218065) (lf 8855491103254022799424) (lf 11611218065) (lf 11611218065)) (node (lf 122609976631495) (lf 5682272789415183171592) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260687) (lf 7674737355146901635140) (lf 3260687) (lf 3260687))) (node (node (lf 954848892909928580) (lf 136349911810076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362575917) (lf 1008923970986836054) (lf 4362575917) (lf 4362575917)) (node (lf 1008928926440472734) (lf 1071984263790706696) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3440973)) (node (node (lf 4228112411) (lf 7822284272944942678060) (lf 4228112411) (lf 4228112411)) (node (lf 5973352457) (lf 1103472077786349576) (lf 5973352457) (lf 5973352457)) (node (lf 131957033582760) (lf 6272613642368306118676) (lf 131957033582760) (lf 131957033582760)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 981901273039798283) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 9150620988537844842550) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 132506252353681) (lf 1103490773108179006) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023543) (lf 1044943975939096608) (lf 2023543) (lf 2023543))) (node (node (lf 1302673) (lf 7527046286976412385308) (lf 1302673) (lf 1302673)) (node (lf 1499315) (lf 117661435084876) (lf 1499315) (lf 1499315)) (node (lf 66526963769431) (lf 6272613635771236352008) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522845) (lf 1044957172628963398) (lf 3522845) (lf 3522845))) (node (node (lf 10134659209) (lf 7896071247040891846696) (lf 10134659209) (lf 10134659209)) (node (lf 12953575585) (lf 136353804124246) (lf 12953575585) (lf 12953575585)) (node (lf 1013431976446263456) (lf 7305586270103599759372) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391835)) (node (node (lf 53328528777233) (lf 8486457131592242069548) (lf 53328528777233) (lf 53328528777233)) (node (lf 129207314800843) (lf 1103473177566429196) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071986469458690250) (lf 1044949472692011028) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 1053928081825431563))) (node (node (node (lf 581639) (lf 1053959967663112203) (lf 581639) (lf 581639)) (node (lf 1044928033423917192) (lf 8265096213702441074752) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430134467) (lf 972886379418288198) (lf 14430134467) (lf 14430134467)) (node (lf 136905775456473) (lf 7969885242734605287460) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805715085) (lf 8043645193033766928412) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 8265105231896812109908) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454570708) (lf 7969741112153366380552) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3457325)) (node (node (lf 10404368998033136959498) (lf 8486457129393218813992) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1613893) (lf 15033204832) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 7674566187574735667212) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457381)) (node (node (lf 15100813469) (lf 11543543852) (lf 15100813469) (lf 15100813469)) (node (lf 130306155323595) (lf 1103503964429336596) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503516619794991923246) (lf 7969741119849947774998) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 11275395112)))) (node (node (node (node (lf 548883) (lf 864791188308672523) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 105565330604086) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 1103496268653133856) (lf 7449731147) (lf 7449731147)) (node (lf 132507057856721) (lf 1071984264730230806) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 42334217805837) (lf 136348502524004) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611185293) (lf 8486511185782886891584) (lf 11611185293) (lf 11611185293)) (node (lf 52232775721031) (lf 6272523563778688778248) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227913) (lf 1044949473899970598) (lf 3227913) (lf 3227913))) (node (node (lf 7748434236364146507923) (lf 119857237147676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 991273) (lf 9150621005030519259220) (lf 991273) (lf 991273)) (node (lf 12913153249393488019486) (lf 8191246156226359771144) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3162439)) (node (node (lf 88521223348365) (lf 9150638995239772962856) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035945575395639430) (lf 9150666053121420951658) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266394310) (lf 1044957168736649228) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506545))) (node (node (node (lf 1597603) (lf 1008911878976176192) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 8265123229802647207990) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6510223437) (lf 1103486373450989606) (lf 6510223437) (lf 6510223437)) (node (lf 2007267) (lf 7231871362397781671968) (lf 2007267) (lf 2007267))) (node (node (lf 7527046286980775231620) (lf 16644137080) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174653585) (lf 131954281152576) (lf 16174653585) (lf 16174653585)) (node (lf 135804116066455) (lf 7305586267904576503816) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227927) (lf 7969930296323065118788) (lf 3227927) (lf 3227927))) (node (node (lf 10256777044239291965446) (lf 9150359772062875484200) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094009373) (lf 123159664394326) (lf 4094009373) (lf 4094009373)) (node (lf 53332689952801) (lf 6051198665889813790732) (lf 53332689952801) (lf 53332689952801)) (lf 3342673)) (node (node (lf 6375858207) (lf 864785693166534700) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 1103489669972656136) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 7969714097152671875092) (lf 1925227) (lf 1925227)) (lf 3441021))) (node (node (node (lf 13221568645) (lf 116557561495636) (lf 13221568645) (lf 13221568645)) (node (lf 2751782921) (lf 9150666024534118629430) (lf 2751782921) (lf 2751782921)) (node (lf 8855446076609906966672) (lf 1103492972534120516) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7986798679) (lf 1044953871543894048) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302663) (lf 8633850931400998748188) (lf 1302663) (lf 1302663)) (node (lf 1466515) (lf 9150593979034708475980) (lf 1466515) (lf 1466515)) (node (lf 8120901717) (lf 7674566185375712411656) (lf 8120901717) (lf 8120901717)) (node (lf 3277089) (lf 1044957173300052048) (lf 3277089) (lf 3277089))) (node (node (lf 14563860617) (lf 8633941009990616088616) (lf 14563860617) (lf 14563860617)) (node (lf 5033730115) (lf 14630551642) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 7010456379322219577356) (lf 7181475939) (lf 7181475939)) (lf 3277151)) (node (node (lf 10625756967207516225564) (lf 963864884968865836) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8634058124478226456714) (lf 909804098797781004) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1071985919098699946) (lf 1071984264596013076) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 10470088732))) (node (node (node (lf 1630343) (lf 14362001419) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 8855392024062220468288) (lf 11611234467) (lf 11611234467)) (node (lf 8043744303020015894674) (lf 134705745313866) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905574121688) (lf 8191327236412815376420) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1187977) (lf 8633941003393546321948) (lf 1187977) (lf 1187977)) (node (lf 135802505322663) (lf 117661971955796) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765696389844703002650) (lf 7453250292487068925960) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3424565)) (node (node (lf 14698127515) (lf 116559507521576) (lf 14698127515) (lf 14698127515)) (node (lf 55531042086981) (lf 128657893703776) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400242012121219142) (lf 7305649320498383061004) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408231)) (node (node (lf 12953329809) (lf 126455380754476) (lf 12953329809) (lf 12953329809)) (node (lf 130305886871693) (lf 1103472078725873686) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436268774) (lf 8191210135125922136086) (lf 131957436268774) (lf 131957436268774)) (lf 954857684640038923)))) (node (node (node (node (lf 1138821) (lf 100064618643510) (lf 1138821) (lf 1138821)) (node (lf 3020234789) (lf 7896161326730020814902) (lf 3020234789) (lf 3020234789)) (node (lf 14027448523) (lf 134705744969760) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367919587536) (lf 7010483408616565243930) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 86321394720901) (lf 1053968765702455398) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062944631225090188) (lf 123158187999296) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151174) (lf 7674476113383164837896) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195149) (lf 1044953872214982698) (lf 3195149) (lf 3195149))) (node (node (lf 5704491029) (lf 1116978477548732444) (lf 5704491029) (lf 5704491029)) (node (lf 12819194011) (lf 128657088397396) (lf 12819194011) (lf 12819194011)) (node (lf 123710025162959) (lf 7969930263337716285448) (lf 123710025162959) (lf 123710025162959)) (lf 3293511)) (node (node (lf 86321998758028) (lf 7822239236948668891180) (lf 86321998758028) (lf 86321998758028)) (node (lf 5973270597) (lf 134700107522068) (lf 5973270597) (lf 5973270597)) (node (lf 9076870068535266164902) (lf 6051225691885624573972) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3252619))) (node (node (node (lf 1409359877) (lf 1053947873035026443) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 1008906378800791606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6510223377) (lf 1103500667102363686) (lf 6510223377) (lf 6510223377)) (node (lf 2023635) (lf 1044926383752790048) (lf 2023635) (lf 2023635))) (node (node (lf 253963) (lf 7822176177757792567324) (lf 253963) (lf 253963)) (node (lf 16174817425) (lf 8634031101774372962380) (lf 16174817425) (lf 16174817425)) (node (lf 9076770979996205891734) (lf 8191029983444245594120) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195163) (lf 8781623064364780814404) (lf 3195163) (lf 3195163))) (node (node (lf 12282224791) (lf 7822239234749645635624) (lf 12282224791) (lf 12282224791)) (node (lf 12953575607) (lf 14362116182) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401054597152) (lf 7231790286609372577804) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3473749)) (node (node (lf 14966595743) (lf 105564659515436) (lf 14966595743) (lf 14966595743)) (node (lf 99740291233317385788735498) (lf 1103496267042521096) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355992209000575352874) (lf 7453250299084138692628) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3383707))) (node (node (node (lf 11074183301) (lf 1117009264881107028) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 7896125303430559924288) (lf 128104447402149) (lf 128104447402149)) (node (lf 5839167571) (lf 972885279906660420) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 8191102056431446442020) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 7896026204447548293148) (lf 1187857) (lf 1187857)) (node (lf 499733) (lf 9150621000632472748108) (lf 499733) (lf 499733)) (node (lf 14564384981) (lf 7231862342004387381256) (lf 14564384981) (lf 14564384981)) (node (lf 3260711) (lf 1071984269562069086) (lf 3260711) (lf 3260711))) (node (node (lf 14563942537) (lf 8265060171711282511912) (lf 14563942537) (lf 14563942537)) (node (lf 14161584323) (lf 9150639022727563657306) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 7969687071156861091852) (lf 15772475619) (lf 15772475619)) (lf 3408225)) (node (node (lf 10805829789) (lf 9150566939844758159404) (lf 10805829789) (lf 10805829789)) (node (lf 44535388921869) (lf 720657312494387220) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177933) (lf 7674566193072293806102) (lf 16175177933) (lf 16175177933)) (lf 1008898684568207400))) (node (node (node (lf 11342520453) (lf 14630469643) (lf 11342520453) (lf 11342520453)) (node (lf 1053936882281627786) (lf 8265105220901695832128) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1531272257522516036) (lf 127557308473424) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 25502367804) (lf 7305766428382346068006) (lf 25502367804) (lf 25502367804))) (node (node (lf 1712273) (lf 9150503880653881835548) (lf 1712273) (lf 1712273)) (node (lf 1107989974220161190) (lf 119860995244116) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 120410684874907) (lf 7674701293364533772296) (lf 120410684874907) (lf 120410684874907)) (lf 3211577)) (node (node (lf 1286173) (lf 9150548923247225389096) (lf 1286173) (lf 1286173)) (node (lf 954875284410613892) (lf 1053968763756265572) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608643239) (lf 7305676342096147333132) (lf 128108608643239) (lf 128108608643239)) (lf 3441003)) (node (node (lf 8265006124671624773776) (lf 131952938975276) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 130305886822541) (lf 882787998591647766) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877774) (lf 8191237156723686408214) (lf 131407344877774) (lf 131407344877774)) (lf 1008900880973791243)))) (node (node (node (node (lf 1204359) (lf 1080963975187660854) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 9150539923744552026166) (lf 95119098552483) (lf 95119098552483)) (node (lf 13893198023) (lf 1103490771363348516) (lf 13893198023) (lf 13893198023)) (node (lf 1007715) (lf 7305676349792728727578) (lf 1007715) (lf 1007715))) (node (node (lf 95118293049477) (lf 1080992560946429963) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 12885721152) (lf 4228243495) (lf 4228243495)) (node (lf 122610110881991) (lf 5534689829625983565832) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326221) (lf 7969885257028256448574) (lf 3326221) (lf 3326221))) (node (node (lf 10537312389) (lf 9150638988642703196188) (lf 10537312389) (lf 10537312389)) (node (lf 12752076954) (lf 8265123247394833252438) (lf 12752076954) (lf 12752076954)) (node (lf 1008928926708973774) (lf 8191327221019652587528) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3457353)) (node (node (lf 2214846487) (lf 8855256905078282829868) (lf 2214846487) (lf 2214846487)) (node (lf 5973270537) (lf 1103458883646619656) (lf 5973270537) (lf 5973270537)) (node (lf 136904835915945) (lf 7231817312605183361044) (lf 136904835915945) (lf 136904835915945)) (lf 3449251))) (node (node (node (lf 2483134469) (lf 1035940073541779532) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 1035927976699265078) (lf 127005875298467) (lf 127005875298467)) (node (lf 132506252353743) (lf 1103496269324222506) (lf 132506252353743) (lf 132506252353743)) (node (lf 1728691) (lf 7305793446681575456800) (lf 1728691) (lf 1728691))) (node (node (lf 647215) (lf 9150341751067296202780) (lf 647215) (lf 647215)) (node (lf 131954281644176) (lf 8043744298613848326220) (lf 131954281644176) (lf 131954281644176)) (node (lf 53332287348821) (lf 7305604282303086018568) (lf 53332287348821) (lf 53332287348821)) (node (lf 3391773) (lf 1044949476047454278) (lf 3391773) (lf 3391773))) (node (node (lf 118209782145171) (lf 9150404808059149271080) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565935550622) (lf 126458199326806) (lf 105565935550622) (lf 105565935550622)) (node (lf 123709622460577) (lf 7969660049559096819724) (lf 123709622460577) (lf 123709622460577)) (lf 3408215)) (node (node (lf 12819095703) (lf 8633995055385167888428) (lf 12819095703) (lf 12819095703)) (node (lf 129206375243971) (lf 1103463281961631756) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 1044942875622146068) (lf 131407411962059) (lf 131407411962059)) (lf 954848888546885643))) (node (node (node (lf 1105927) (lf 117656804687958) (lf 1105927) (lf 1105927)) (node (lf 11342749833) (lf 8633995066380284166208) (lf 11342749833) (lf 11342749833)) (node (lf 14698586323) (lf 1103512763743715396) (lf 14698586323) (lf 14698586323)) (node (lf 16577650871) (lf 7674728330355460833316) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214731785) (lf 100066027552796) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 9150666036628746534988) (lf 1499191) (lf 1499191)) (node (lf 136904298930389) (lf 1044925282630533128) (lf 136904298930389) (lf 136904298930389)) (lf 3162411)) (node (node (lf 118757994446984) (lf 112161460944936) (lf 118757994446984) (lf 118757994446984)) (node (lf 15235342531) (lf 1035951066443448416) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 6272613637970259607564) (lf 15772442787) (lf 15772442787)) (lf 3514795)) (node (node (lf 15100813471) (lf 123156845821996) (lf 15100813471) (lf 15100813471)) (node (lf 1495239061920104460) (lf 1103489670777962516) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1957999) (lf 8191093041535610290198) (lf 1957999) (lf 1957999)) (lf 1053934681110429736))) (node (node (node (lf 221195) (lf 1053965467167572064) (lf 221195) (lf 221195)) (node (lf 1351112876580225060) (lf 8855401031261475225664) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1531272257522401300) (lf 127557845344344) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3227907) (lf 7674728331454972461094) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 8634031075386093895708) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 123159530176596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410617757850) (lf 7674728314962298044424) (lf 120410617757850) (lf 120410617757850)) (lf 3244351)) (node (node (lf 18143888187405) (lf 8486511172588747358248) (lf 18143888187405) (lf 18143888187405)) (node (lf 116561924366468) (lf 1117021358502264932) (lf 116561924366468) (lf 116561924366468)) (node (lf 135805324288199) (lf 1044928581433901068) (lf 135805324288199) (lf 135805324288199)) (lf 3211631)) (node (node (lf 2886000675) (lf 7896071254737473241142) (lf 2886000675) (lf 2886000675)) (node (lf 1062962225558880396) (lf 1103469879971020826) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 202317723713616) (lf 8191246163922941165590) (lf 202317723713616) (lf 202317723713616)) (lf 1053936880133685292))))))
set_option maxRecDepth 524288 in
private def p31831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50a054c0850151029e04280a6815b0214056448b8c8a122a243c645090d120e32284828913191424446698c8619a2336c6430cd93b9e0438ee682eb021c0ba438f80de0e3a1c8c06f07210e2e037838a9e430d6c7904f1181e23c42771c06d1dc53f9e7f3807481fb01fc07e817902c9408e2ae8030a043174c33d46e78f1a1b9a36ac2e10da93f862ed83f8834f069c03282e71fc1407e0178228872701bc1c9501d8a4a149c80dc46509fd3e1e07a844c8e071d4438146d5853e01940d383330daa3e1a37fc2e500091b5636a87970dfd1c963828724825703ec0955019810e06f48045017805a00641bd407b80d201ea80ac10300613c4e0268f129357275c18689aaa02706cc06a5011805e0df2807c61501de09641a482c08d4f10942cc40c18d4e0302806c0ef0042006c802500b81ee106406a500981ee401e20d80d49f733ee404a500584ca01ea7c7c2650d5f18542d346a5829e12c2350c0610182018435086a50f4a1e5c34586af1f1d3dae7b580d49f1f3e3c03a4f6b81d23daa397c72f03a53e867d080c0a0070a647c3500181ee3ffa391c7a70e453ffe04480d4879f022c1e74fa381823e8c0964ffd89b615221e9c08b07a53fee03680d4866b0d0419a4ff981e615227fbc41b0a513fd601a80949fe7096c1604ff1855e03527f7c08b01a93fb635080c0845708ac1184faf8c2a0b027c9c061049a00e403a46d98336031c2f283350bf20d04160400580c23ebc3a886d9045e00340028f929f5f018434986b31f5d3e867d082348e031e043804feb8c2a0af27c2c0c11f0a074a7f4c27905711c6638287189f733ee406046a38d4603027f3cfc303953f9606382b89fc71a3c34c4fe181fe04aa7efc45b0a0a13ba7eec50516cd09ae040826a9fb7018406f819f039604ac397cfa50d991b8e25e85428d3f1cbc382869e8d3b1b8c3a8869c9fb303a414782b89f7f0214074828f1f7d3f5e0f281929fab07cc2a44fd3897605342584fd18bbe1662344c6890e711d1e3d687468f3b1e7c3ce46a98d520302399c7ad0e653f3e11e82f69f9b08741424fcb83ca06627c1c0e71f053f2620e80d49f8f10a42924fb781ca3eda36fc7a50dbd3f163cb86d49f871b34347c7970d1d3f0603180c11f4604c27c6c35508011a5e3d386969def18ac33b8ef70f211d862b2862b1f1a1d82793cf270ac91ebe3d786769f7f014c0534fb3810201940ff8fb304da1b4c370c7a70dc13e867d086d49f7b01947d94fbb86d63ca27dcc6a10f4a1a527dbc0850092029a466c8cd043a24527dac6a501811c4e3cb87129f6707fc1184fb186a212541c24f9f80c63e7a7d7c075000604aa788c04d1e213eb607f8f9e9f57022c7d4c41701a93e9e7d180c09f3f3e7c0604fa58f2e1aba7d1c6af1f431e5c3524f9f8d4e3cc40954f83810a063c7c146ab8f4a1aaa35dc7810d753e3e124824105be04aa368cf8f0da13e760d2812a9f371e9436846b78f4e1ada7ccc6cb03951c3e3d2870e9f2f03047c2cf850d913e560a381928d631ac43c086d69f2704ac03a8f918d563e3e3d2868a9f1b1edc3c84f1f81163c7a7c5c06302551a0e34186d88eeb1eb43ba4f8981c6072a115c6d901821a0c35442238446006c1154f8783fe08ba7c2c7a50d413e0e02880a69f0301b410082409eff01a47bf478b8bfa1a1e343878a9eff03bc03d4f7d809e3c1a7bdc4250a513de632f813b05920be2229c4d1086a114a335c64509aa19aa7bbc20b041a19027bac4e31eb51a2634487a29ee7191433d4f7182760bea7b7c6490cc93db633286850f353dae0f181988ddb1eb437647a98f5219da7b4c5a105713d9e3d585329ecb193c1c184969ec719647ad4f618a6a1eae3ab86858d0a1eac33b4f5f83c604840c94f258c8a117426b812109091bbe33b8f250ddd3d7632b84dd1eb7190c33547938f2618aa7acc6c10e6b1e7c39a4f578c86166c32a86689eab1cc43a2c7b70e893d4e0f685489ea3125c7a7c7310e7b1edc39e4f4d863a0c7c16682769e971e7c3774f49856e03527a3c6050cf507ae04e81eb03293d160f4809d03293d0e317867a8eb3174c1e083f888a71994299879d0f3e1d62224c4490192114a7a0c4c11e7f115c23b4f3d803200b41bb4f3b8642022410182769e7312ac253810e89730d6c25c4f378116107c1ad83d28dfb1e9437e4f3587363442799c7151e631e043584f2f871a15d42bf86409e5b02241904f2b819a03440184f298ad23c9e33b87651e4b1e7c3d74f23840a081c3204f2180de107c1c54f1f88420f4a78ec6171e3710a406a4f198c6a18ec25a4f178caa19b2337c6430cdd14f629e8f1588361142789c06901de097c03d4f1180d2098c03d4f0f81e60afa25cc08b083e0f2a259c4b90c6e12ca786c4b50966196c7854f0381160d547814f0b8832148e03783530719147e29180d30a3d3c2620c84509e0f01a4078807a9e0b01a420c838c9e070f9420b83ca9e0310641c54eff8c6219ea77ec67307623bee2768ef98cee1d1477bc7b70f513bd63cd87638f5a1d8a779c27f0cee1b9c3c687b09de318c4777c5db0cf53bb631f8637047a0bea775c673076213c2774c6370c6213943354ee7821a05d2772c46108c600c2771c209048d3b86339850508b613b276fc4c5085e3b6276ec4c909a229da76dc431086a2b3a76cc3830751) (ReplayFast.packedGroup 6 0x11da8a2c6650f3636763b186850c3e15926a7cd9d02fe353a8a1c17902f634d28a0c17d1ad144fe1048242a27b080412a824292cb0154055495592ca0dac4aa513b8c36189424b51398276117424184b5096e10942915137841e084432051358c82084419051339dc2131c28287470eae14d212bc20104ae090a898c40f06a215b41c240ff81fe3e8a897c083081a1c32896c051225703a414480aaa25303cc0da80d4a24f03cc892c1b701a9448e2138390a243185420c844ca23f3b54748856d1d8512a63398f2886bf119c254835f0c81447623290a2a237153c2b351199ffe03540438320a22f03d40738d3ca22b162c12351138b620ed2888cfe30121443e0708f92a21b174c2e4510b81f603fc6954fa380c63e8a884c05b0061441e0fe827d04d544162ac865d0c81440e06485f2a203032487fc24321fb006c03d50fb837204140a150f9893e43de2128390a1bb107c86e4fa7833e3e9c09750f581d202aa879c337058e0c6a878c0a50331436e0f990daa1df41242a44de785c6379a876c54d0ac943ae22b84bf08f11d8633a854d0ec143a62728542a1cf119427d50e58a260f32871c45f0905438626f90c2a1bf174433d50dd86b60e3286dc5490a8643668248348a1af120c86ac6371eb5434e2b190d18ebe1dda1bfc05906f10dd61ba801d06fd433e21a90cd8f22432e343860281d703ac055437787da0d541bb50c98e721e52863c6571eb5431639483dea187117c24250c18e661d8c85fc5630c4a11da85ec73308ed1db622f84888b6f1ea43b685b6a177197c17c50b988ba121a85bc7910ee616e285ac45d090942ce32f90b182760be2857c273064142b60f68348a1570f0427c50a98eae14ca853c3670905429632f813b09ae12d2851c16f09f5428639a8478824b0494244509f8eda1ea284ec4cd08f211dc0888367033210040e2842b0a6d426e22f84f8a13318b433d46e3838a1b8a84bc1210909425639690938dd60a0a848c2730b91423e139831aa11b1ca43a55089810601f4844508b81060204841508988660f7a843c07f00fa0ca4842c1c90305420e2a785b88e2f116427846c38e521b0a389c0650e2e1c4c3418fb5001208c2840c083081e1c3283fcf4501aa02140ca507d839640e40484f8d879e3e341e9507b836e03d4803507980c612543d38f3302611a563558694a0ef155c2e343338d521c0c19950758a36119427c50738bb60ffa7f5c2611fd541c61718f8aa0df0ae415f860b04cd418e077804f20c5408e0a184a102c116262af90228b0b16142c48640a0db0d7c1ae8640834f0b9c0d386b1045d41ae3a7850ea0d310641c6506788ba120a832c7650e9213b2831c26500f541860fd8f930da208ba82fc4270719417603581bf01a9416e2e985cca0b3005c03d50578c160af2809c06b2025184e309867aa0ab18542285053852619ea828c33f209f0b1c1904f998d6e3e62826c0ef009201ea825c33901a941260e19008a08f070c78d50458aae17322f5c5eb01a9410e2eb867aa08304040a1503f837e01ac7e4503d8ad60e3281dc1cd012640e634b86caa06f013403d5035885217d2819c35307150ba617882e90c8140c62ab8594a05f0b947ce86b1046940b62e885cca0573f0c0e65029884a0e2a813c2e51f3940961ed8092802704b47988012a03f183c33d500b86a6127c1c55005805e0de27fac6430cf53fb624a81309f733c8c1144fb3884e148a7d8c70b0ced1d0e3a1862a9f430d4c1bc4f9181d60fcc0554f3586a60dea797c35906ae190214ac2950cf53cb603a8f911f391ede1fb867a8d271a0c349807485fb1cac3ca42f585ea18e417e46a180da1a8236cc4150db11ed600e901e8f6701f47dc422b80ca08aa3d8c0651f411eb60378f2e8f4f10347d847a5810e3cb2095c19f02551e7e03790048f2f01bc805479380fa3fd23c6c2991f651e0e1d38f3480eb018403a45b78ce216da2dcc6710b7116d633885b48b6719c42d944ed8ce613b20b2c07f02c908be032822e812b01f404a426d810209b20b3c07f02cd024603e8090876b020c1da438580ce0e12119c065046508de032823684630194118423580ca08d2098c063026104b6031812c825f018c09743b381060eca049c07d01251e0621983dc876f020c1db44f18ce613c2277c67309dd1de6193827e8ecb1e7c3c947418f3e1d0238ec79f0e391d7e3cf87648d7f1eb435f467f8f2e19fa37cc7970df11c363d28fec8e171c3438546f58e1a1bd2375c70d0dd51b1e38686c68ebb1d7c3ae474d8ebe1d323a1c75f0e851ce63af87388e571d7c39547218ebe1c82362c75f0d891dce3c687788ee31e343b847298f1a1ca238fc78d0e3d1d9e3c687668d031edc340476d8f6e1dca3a9c7b70ed91c1638287528ea31d443c1474f8f021d3a37dc7810df51b3e3c086ce8cfb1e9c33e46778f6a19da3cac7b30ced1e463d886768c571e5431546818f2218aa009c681002519fe33f80128cfb19f40094fe781be01847f3500380ca400a7cec0ff00c63e7207ec19d01f93f7e3398fde8cd7195c3354f178c863c5a780c06f1e013c260788f088a7b03d429e43cb81160f2a057c085015d02ae04280aa848301b412043cd81160f321e8c08b07a1091e0368246848701b4121424580da091213bc08904ed12163228484871b01bc1c6414380d6)) (q (ReplayFast.packedGroup 6 0xeca07fc1a501fd1f5e402821d111d1f4610e85688eab175c2e883cc860f20043e884bd0eaa0c1c2cf85a10fb61f5c27184dd0fc210d4424885d10f2210c43e48138a9a3d942b187630e7d1f86011801506f601bc036806b10aa222c44c886906da0e0c6f882e51cf91f5e7468814860f1f4427187d70fa20c1c26e84e310021d54037806d00d2008c00a87db102a20444098435103e166c40d881706f60e0c1b6905519f51f6e3e888010cce1f66036806b0eb30b1c17d43078fa2138c40087590fa21d54037806d004600543eb8307105a209c21a84dd107220a42cd883306f620c41c1822d23c51f5e40087d1097a1d543eb87d309ba1f843ec87d50fb6210e1b6845723d23d923acc7d109c61d62400c8010ea91d663aa8759100319a46748dfe8eb3328408887550fa2343c44184bd0c8613743ac859b0fc221544458869085e0db422b884308f21cdc3b3918b1dde20023acc7d109ba32840888d0f110612f43ac888710be4784425475999421f4426e81110eaa343c4418023002a0dec037806900421d64428884510aa0e0c2d082ad0fa608943f682191cba0e8c66c47598eaa10bc3e884bd06da11fc39b87310ece1cf43ac883f8a9a158a3acc863107e1f4425e84571eca0db43aa842b01a2033c0348563236a44ec44b839d0eb2148468148838fa212f44248879110613741b6859b10ba21f422b8f651e9e11ea687c7550fa2328408884bd086a212443c84dd06da217422b847b0e6e1cc43b3873d0ac644ec1ce8ed09943343c3aa8023002a0dec65051e188ae3d947a790ea9a1f0d043aa8d0f23c21d54037806d073a0e8c7308e7ca3c300dc070866300de01ac0118015049e01d434886fb06260b941bd839d074637c282ac24f1cf9343e3e884dd1a1e3b4606880cf00d2008c00a852706f6340a687c75501a2033c0378069072a149c6874ca180de3284763c39d074636e2650c06f00d2328c1ca8ca08fc3167c2cd87e09d1b10d440f4e61804600541bd4dff80de01a4763839d1a491f463e8875500de01a47308d1f073a3b023f0c4350fc11f463aa8e611eb601ac03784b30cb237fc1d387d09bff204c1cd8dfe9d0f01bc035845d096d33a606880cf0cae149a3e8c06f00d601a468f8cb70926343a3aac75500de01b403580691cc212cc3e88d1f196e33a468782e509263d8c40947d18eaa3d6c3aa8e6100d601bc25980d1018a195432c866f1d1a1f442d084511da23a1c40d47d18faa1f443ed83831bfd3a3606880c500da093c82a8e8c9cc3034406790c70a4d04c611b86b10261112e06880c508a2175c225475589ba39843aa80d1019e01b42938ed123c2185474651e18eaa398406780d10a4e3b442d0861500de01a468c8ebd049e4792768c56b01a20314037806d08a217d47468ebd0ada3b42730c75501a2033c062806f00d2008c00a84e309ba149c73084511a323af41bd83991d6139860118015004216842cd87db10a2221c1bd836d044e086c7304e8780da01ac8f0475589ba138c25e91ed230a3a1c3aa881a9d0f033c06884dd0a4e37fc334865511360e0c4364dff80de01b40358dff05ca3a1a8f6c6590cd147ae0b78192a3d33d3c23b51e7855a08923aac81510261d5440851e587061f528f1c36d1cf942a68d590a88e87193c3a18f648eab115c7b285330e7a1d528f0ce8d05ca38128efc227052d477600d8240a3b7170c2e2858ea3b318ec31f8212a3af07ec8eac2a10461474e795838ca3a3160c12b51cf8bda155c2c751cd84120a2c13b85d10579472e1aa83caa39313ac0b35071835603ec83851c786c619028e2c0c501860d5402c8030a3870a6411b51c1877241d20fac1f5088615128dfc7910ee616ca8dec06d0486009c06a51bb8f361d8c2b151b988ba197c32051b788c20de28dac36d2367153c2b151b188ca13e486e84baa35f0dac2b151ad836a3ffa8d5c4cb23530db486044738c4a11cc2b351a78f0e180a8cfc32f233d46960ca819300a202aa8d1c54d0ac60f748d0c72b0ed1467e04787910e520f8a869c54f21a616ca3c0c2fd0f0146760c38f5908f9466e27090c2a333015405750458116022482251978ec61e1c2fe51958ebe1e228c9c0350f654646042808703ca06428c7c6850c4211e28c6c6510aaa3bda3e6c1170f99462e10c8568a31310c42fd518785321c328c2c6550cd139ee6f782e51cf5460e86490eaa30313947ad44d989b2431a8bfc1f302b545f60f98348a2f70dbc2b1462b8c5645e639c8476a2ef1ce4315517587623b828b9c085010e456a8b8c79b0cc91fd6045808708aa116427f87f4a2df04840cb4da78bae369a378c7670de14596042808722c945b60888196a2d7134c85a51699b4605ec69751678cee1b1c0c24da78116021422083fc9b3702246cd916702f605f46d351679b3602140448d3302f2357a8b2c1ed0329458e1d884eca2bf022c043915ea2c31bd439d515f88be13fa8a1c03500e915ce2b986408f171e2c3c84e178f2238563b385629b5308648764d9b810a02240438d4d1c2a05fc6cd45ff8f221a1c2ff4d618a9e15926a7cd4f228636a40be8d609a9f353c70b515d88a20ff280dc08b010e406a8adc1e5032945662669148a2af07941a45155810a021c0f38194a2a702148a8c0870329453e3448478a29b13348a5c459229342843d75147a192) (ReplayFast.packedGroup 6 0x1b0c3f583d501560144056896500fe020c000832b0ff21f2484587f30ef61d34278871708aa12243f7400187aa02ac0298049015a05dc33880b1000202dc03f808300fa02044308e951c42396c677818b10e238ec03a86910d9e073429792188f9305bc27e472d83060f7c17e87eb07aa220406483cf079a007439688370fd60f5443b80ae8e5b176404d87c9065a1cb2440c7eb07aa1fa405680ab003600741e8827710ef05bc439c4fb0c7e0c82438c21b042e1fe23f4c6c305fb1fac041807d01020bf419587e8906f0324374c277005e0f321efc1830fd6020c03e80810dd20f7c17e87e9a44a22221efc1830dd201f40408671106e1fa443882150cee424c1ef48718102020c72d807d1af21fac39683d510e602bc028887090e7020c040807f1c4201f46bc818d10e30b646db47e9906e060c3f4808300fa21c430880e91b0d21c60c186e90e5a20dc3f4887100fa020c3088d8690e31fac430c3d510a702ac423c01b04ed20de0c187eb0dd21cb41ea807f00fa020421083cd079e00bc00e835506b613d413b8d4d1c3a387c07583951c451ff62b6859911391fa63f586e90e5a0f542ee47c7884a402a396c6710bb2223484f908a8dd30cac17e83df8fd6020c03e86c307be1fe2361c7eb010601f42ec85bd911a0f7e84592230ef50bf644f85d90ff9060e37481830fd6020c03e80810baa16f417e86730d861fcc43883df043a0dbc141872d07c11b0e0c185bd05fa1b0c2ea87eb07aa020c03e84f502de2f3c3dcc0e901590f7e2de85d500fa02043f98871108e087484a83de8e5b1bac39645bd8baa0cac40442fd85fa1fac03e808324410f7e041807d0fd60f7c21583e106ce486c84488810baa01fc04084e10a92122c24181b71f06117c8f28d550b7a3532374d21b11491b0e03f8083010230142de8c0083071ba43f487eb010601f491081830baa486c3dc872d0dd648aa0c1d21b0f721fac3e388370306220484486c3210d060e3f5807f010601f442985410a8610ac0e283df0d86060a429d21b0fd6138443088528fd3486c91787eb010601f443985d510ee1fa43c8922921891fa6192832b0fd121de3398876a45310c43f54873a43648a444087eb00fe020c03e8873106e19cc19287910f2a1ca43a683df0e2e10ac429922d89c21502914d21b0fd6422439687290dd648a42ea922ca45321cc41b8673064a1e42374d21b0dd248a4440522f82de13ec27e863f064216f44525229a4361fac844872d0dd648a4916c809065648ae03e808110121efc44a52298baa22923dcc32d06561f1c2ea87b890cf0cb419587b88dd31ba4426c1f30a851efe10e82828dd3486c3f584e10dd21efc4264861810601f4218836907be1c9c39a8f4109b6219a426c08300fa10c41b483df0e4e1cd47a084db10c11efe25e87eb010601f41b783e10e4e1ca43af873508fe11dc310847305b61e42374c7eb00fe020c03e808110a617543f7884d0656087414186e90d8a1cac1ef842b0a8a07140f681830f7d22063f5808300fa020444085d50fee21ec913c32b244b087414186e924471cac1b583e0a437486c3f5808300fa1dec395922188620f7a90fc1ed0a8948760b791f4a437422c44a5219a18a1e423f5c7eb1129485e16382f69083086c2b247eba42e21042ea85d30fd5210690b88410bb648643fe484190824866338908b0a9e1ddc3b9875f0f220b542b2521780fa020410e832b05061b94375875f0aca485630f8676a427137c7ad51858b3e4612908c02b0032089a907c2e52385483631e85948d270b9412780fb006e48347c580bd01661a4c11a520d806e093c3598f310d061a4411a80b500e9482e31f82fa9f0309547c05209a08205828e1c1fb049608ba8a0c1ff2385386e1b7911a9a1f343c8a08e1aa40f193c3258b8ca40b03dc0798546a407197c32e838ea40303a414782bea3ff0e74674486381de0b0240fc321050e3cea3c1c81f1a361e0c690481f90c6207a8fecd831a0a444601a91109ef7129c7bd5197a32e15a28fdc06901ca3c6a8fcc1fb053e08ba463c8c711960dbc46451f784c20a1c1018224a3eb117c27d51f38ab600c28f8c3531e0147be2669144a0bf15ec82f51e9841209da888c0d9222201d28f2c1891dcd478e06f8074a3c3108427a8524a3ab174c2ae83bf0b8d462e15c85d9058144ee0df833ea27318d4317863b04b63dde7bb8242a17b0154053507d803a0e2a42ec85d1092131c422485d899a130c42e5061864a0b1477b50558ada4752815c6310c5a12ea302c0d10c0a17ca7dec45908ed3d9639987570a6d3d3e22a84ba9e671e6c768c45921793a3636982308f571eac29b4dff81b641f26abcf330709343e0bf81791aad04b60d68495025933a675583a31d7d22660bf8898994302040ff867c9133036c04948979992333c1ca8cca911701bc0348d111a0a0e5468d488780de01b432d8594910740ac03a46898d12199243eceab074a3b0a43cc399073e3ad2434cc610746312a431c39f073a3b3242fc1ff0455215614c8fbc90a3093483048438cbe44e241ccd11072e3412419c5d90cf520b601180150c8a0dea414ce3f073a3902413d02b1f25207e75f83a71d85206e31d8635096d20561d687210f45165e30885ac8b27165c31a859290030f042e347e18bb60294200475581a2008c3aa47db86a2))) (q (q (ReplayFast.packedGroup 6 0xc3c4c84ef185f235d60dc810502e935c61868a6a97cb03d422847c39fea017c79b83af0f85243e1868be490cb0cb419288f28f8709a43e18ef10cf618cc31688651ae218b46ba890f1dfe2462487c671065a045c48790a1994242843d74d759aea452e19689269ad7108c2f9490f897a130c2588d6a90cb2c5c5c989211de20cb408b8b590ce611643d787a90e6a1d1423c8717097a130c0b185410a8612c4432831d088610ec8d647c3a29635c448787c3065a244a487d193124e133448784591232153c44f85b90eee1cd416b8478a32719c419681171aea32843d784cd21431894850514b962e2dbc490832d022e2e4c2668b590ce6452a8b3c89f113223aa89cc54d1c2d44867aa847ca1d3432423e50c58eea42de3c385faa16315546504d7192060cb46b8509f899611e284ac4bd1ec5424e07b82c0a1170cf417c50898caa163a478c32d064a23c2843c30b0602250283cc29f0dfd409618589869f633ec447a502380620b3c80fc4690c813e0e22c901f0e2d253e7c1894ea03f3d5423b500b861a2dd27f5c36d21821e6a7d8c32d17c93e9e02d837a9f1b07247b04f8386160c344c74f65861a29b27acca6d113e29a277fc54f0b721ddc74ac75f236938762208f8c80bf387402f4e5ba412057a71dc2ab01a9388e162918c90430c3418088209c430c9470fcfb1068925a6536830b12d138760b78ef109f536de2f08b109b0f0e0c2b74d7f822e43aa6bec36d1e81017e02f8d769af712fc08b81c91eca43aa6bcc4bd1eb535de77f84fa9aeb227c5c24d71913e2c226b5c89f166d357e08b91489ab32a741808a4291130c344444a4b8602292a548ca91153d35561868a7c9a9b2aac609c30d17251ef617d833e80bf1ef402f4bdf982629b2548c30d1709289e18688a090ff29f41808a268f7b0ee4134808b075e2f7c43f87bd15212f7e1dc826901160ebc0fa884915220cb43e74bc78eca1dda548cbdf114523ee0f9854490ff212422180f30a891f0e44f8b668f672db4298c30d15210bfe5b682af860a28e202fc2ff04d20ebc33d805f15f223ec5e38afa80bf0c5c17f83b901160f5413c82af07ca017c07b884880bf058c00a805f00d201b403787c30a6220b408b87b2855f18bc316864304de0c5c18c817305fe0a241dc83bd01160f5413c84011a9a212401891c5009e0abc15385f30b5a21fc120913f0b1e42c41c54d5380c63e9a43fc87f022e244a43fcbbf17b6019443f4d4d82c6005402f806900da1f0c298882d022e21fa650c671216d323e0e487aa982b0c345834c13861a2c52602c6190d093006192889e929f2aa4187894e97d30cb419288f497cb227c54f48ef865a0c944774bdf913e224a5ebc36d22352f3e08b847f1eb2060240ec8a1060a20725e4c32d064a238a5e3c32d113d2f0621a8602906b07240c047bd865a0c943de48319062227c41a4aeb898a2ba2504c4c515d5229618288da91070c14502482d8206049a3ddc1b103ed0bfe14483b9011609e40b98319062e19ec17f884901ee190c07982af054e16b460b8c810a5e31d217fc62d0c860f5400a806b00da049c17f882d07ca2044037806d00d2017c32188830f66045c3e583050f751ece5f38bdd17be2f6c5f08ba1035e010414f841101b21eca441c06d00d62f245df8bc1178e045c17387ba905b20b4200481190ae0c14408487f97ce2f8c5ee8bdb1742101c06e81af053e464a424c17101a914c643f87c3109219c4446452d910614b42988c14913f19c42a790b6913b045c4468be917ca14bc5eb4899861a245a44ac30d111d2236196811722cd22261828a089107304c2978c7a910319c42db487d81be220a43dc1c1204521e633c91de8dff093c37f487186d6468a421c4d71085219e0d69078834f0a7c0d34861885647fa429c08523f520260328ca0900721e443e47fd835247223fcc64523711fde0f390e88fe7037481247ef81ee44823f5c0f71fd51fa614d826a8f4f019c3d3479f80b647da3c9c1bd23c11cb601e88988d87070c19f412b80c604aa2dec0ef0f3d0f7e06c879285fb15dc89c41cd80b60de20c1c83710a5000600085d1030622343f5807d010602042ea9227100502c602982288003060c17e800100fa020c2de87ea8003000403e8083016202046bc85d904ee080c6b88895043a20220c5c59d071902c60c187eb07aa1fa42ee818307be1fa400087eb07aa01f404080b1039a1b0c20b841f1af635dc3968d6b03160e74647472d80fa02046bd807f1a9a35f416c8d330312357c2a2852f0fee087443d46c38002020403e87eb07aa0f7c0c187e90162073433c83cd06aa0d6c6ba8d770d86407c6bf46c380fa02041ca8d7a839b01fc03e91e9016e108c20f8277005e08441e8816f09f6352c6ac8d530c6e1ff205bc3cf079a0d8485140b183061fa4433818305fa19c43f5808300fa02c405b842b243102de000807d01021fac1ea8d7b016e00741e6841f1aee0e74647804d009635ac16c8d32816f000403e80811af6060c3f4807f1a9a1fac1ea80b701a6107c6bb839d191e062c6b582d91a66040c0aa8175024e13dc1e183790905062e12f8222816f01f40408d7b079a0d541ad8d75072a35da058c1830fd20bf48f487eb07aa09dc01783cd0846107c3388083010218442c9889d213e15542dc400183060f7c39680e905fa) (ReplayFast.packedGroup 6 0x2b3c1948f5891d3296418688e894b319c41868a8d248629628b3c163111922666a68831247a239c1d786711132459c48b88f711e60dbc192921aa2cf19c48b38a9d14c2490e1b7832d24371e543c8872b0ece42228b3c6710652072433b81170e161b1c41a8163063e0cc41a24f598f2a1e441b7872b0ece0f847ac911a913320c491e88e71132387e18688f49133133470f8117065a19c45318899153d387e0e483290cf618cc18d83310ce2387a864c73908fd42863258a82a113386c1f08f59842a023414b4c158602284a609c30b12b929761868a5c92870c3c4a14b61861a298a581c46d02e613ea418c2ad106121c62178870921b0c1452648e1865a246245ac6f30dea1ce433b862108f920c6134923d1aee239c1d78b0304d248f447383af106223bc192832d11d6238484187770ebe386c10d82a9116920c6418846504d248f46bb83af16c2486c4864b6190621194134923d1aee239c1d78b61097a42642584b61a4362d825e7c67121412d865e7867119421e54312873908f2045c8b3483184d248f46bb88e7075e20c4581cbc91eb22c0c44f8b1696072c0c8588b01194222042a585df182a166e2cd90889063239c5f48ff510612d7e5af84cb16552d7e25f8b6e950b2a148588b33097e2d82542cb5f097e2cc253cc671022e4282418c269075e20c4486c89f1556227c609489986de2126864847e906309a4473808b075e24345428899097a150c2a080f5082e20c44244899979e19c444c8a7911d6460e22b8d5e9133460c08b8898a30719c41868b3508ae4522486c90d179f2a6c1868b7e921b09a43389167022e243453c918315192436134830d12192a165428bcea437195c26e84b0a3730dbc79f509d8cb6163a805c2c7220935de1ad841f07992f3e27d863f06392a1618b8d7692d313342618b2b113e2c9a486d22f1725239e0b78d7691b30c0450f48798616260235fc301146510f60ba90508613017c91e82ad075e3fd418484410a8a150433d81c5097a18cc190831b02c60cc4154843d12d219c47108a72887b253c21e8325065a23ac473836d1f0510f63388e210ce246e454288e706da2f3a184cff5055a491c02f843d10f248f406983d306aa1afc016801d024e0d840178ff5055a3cdc1d7909d061222768058a9690f306c40da831e8d7f007401783e90c260aa443c43099fea2fa49248401011a227435f81bb037e0c84161863909762a44338854f0f2a1d3418484591dc23bdc90d8b46861328d41848b5c8d7f2fa4924831f02c61afa44ecbe90ce2490c0b1831f064206fc31c84bb0f2a1d345458ee115051afe44e86bf061a19c444688e8913b19c4921889d0f2a1d3438b88d906122432924c2c7067a0c6a84ecff51f530ab46a6443d80be10f4416c3210c6619ea21ecff500be48f415681631f5205d484e882d059e0c6c198843d248f29cc922c30d163910f6015805f087a1ecc54b82a9044e0a5c046830d0d7f19c44468910887b0ebc02f802d07a610f40158d4d248a0c941548227052e023435f830d061622fa922cbe9248719c41548227052e02343ca889d0e9a1c5c47346bf8392421435f83448e0f0c6c0dd81748d7f1afc383523d8116017c1dc887302e20ab491e5241802a008414b82a9044d48fe338854f1e4d48f633d86330c5a0c6c7f8806b00da1ef28dfc6710a9e46fa91dc41708a148e632a8598a46b196c2cc5233882e1502912c64b2437193451651f781a60cfa80ac08b090612141aa9014a2672a1c7708a7ca13b06c40fb8175019200b41e94fcf966e44cc5a74fa9803200740ba80d307a522561aa8894824b0dcc0924f55860a2902513c77714031d7c8d9489589c6120a41dc2f510812086410883b060a2032418c831144e227c44a48a3861a220e18789528f870c2c4ca45b9803a089a02fc7c300be09a41d788a30b72220c91949fd861a0c144fe48838b723f3c45182691105243e1868a8a91070ebc48791f690830c34441477b860a28022dccfcf114609a41d785b904d22c242a790830eee1d7c42082a512dd16e6052921b1f520ebc2dc922521062d9c26681e51ea916e60528b4f1696153c26685b90eee1dec3ce87350eba199430e909c9f9f3f3c7fa8b1ca4570c2c4c451f7a45647da8ffc4570ec93f3e45182691f9d3d5622c80a521e20654088816308f23d5438b4fcf9fea0ebc7e792250b72153c5c24fcf9fea2d72451d22711463d9491388a3014a486c79b808b075e3f3c91a853103ce06548ff85449f9f489c8d188a3962e02945ac8fcf1145486e011921a9147228c7d48b6e9f9f116426692091ede2e1c33286470c9a0c3c5268991058e0cdc7e75237864a1ea291ac4590ce62aac19287af0f521cd43a287171dc2058c5a18197032a044423c84bd028a12ca919cb09180229ca487d225121e0c942dc854f153d48c61868a9ea45f2e146008ab0a4570c94545522982c61c5a913cff5172547fe20b844323fd489622c80a501160ebc3bb877b0e6a1d3438b8163032e044423e83670fc2105c1e9802324493ea604581ed03ea06542a281691f5148960ca80f52447075c06a522183c6065290dc0d107a548263cd87a30e661d7484e51ff82d203528fdc65b096147de44f8b4ea3cb195c25851e1860a28c28efc47d23931ce43b451b99df21c5a8d1c30d150d464e1868aaa9dff)) (q (ReplayFast.packedGroup 6 0x210245ac32d160248c2416c17700fa0f3c1e880d3005e00b40ba88b504ee20b245ac07d07a20d8c01683cf0846034c196811702ee3cdc1d782ad050209a444f88b5055223f47ae859b21622f3c2608b309263227c8588b7c91fb227c8128a9c916b0ebc1968177079e0ab41e8802d01a60a04134889f05520c3c186894a83eb0f4c00e8e1d03ea029a21ec62d0c5e163a140c175087a0c7a03ec281162e01f42ec85d7106e0a04481832d0ce201f41408b0911fa087445a85d7157923f62ec89ca916b023c3c8888d8dce0a12439c6711401211e1349082850301f42eb85d9075e20dc14089210bae17645c089f315ba0cb408b88b485030ebc3388847065623f4500807d0bb2175c41b891911fa211c047832b0ce21e4444686e702c621cc134828091fb211c03e85d7065623f2473d0c90ed1238e10d8930908f01f42ec85d7106e176442388e311ce234a600c2c721e60cdc32c8901a3d20bda473c32d0f79238e2eb85d91385211e2ec89e689ef197404586e921e613dc4239137201600c245bc33d1ffd20de0c1887690630b14328868080fb3fd403e8831106e239c48088e3061e0acc45b483780fa4912418c83100fa2c5c4e58b09065a220240bc2c70f97197417d407d906e205c03e8c0111ce0ee47fa808b0f9623cc33d863109f605c47a44c01906e489c41b881710620ebc4208f5910ee09a46004f5991a60874192867117af1e443b38bd6906f205c41b88e71241229618288de906f0c3440b883111ce2294580832b118a19ec3168d77106d2c063388b96914b239c475867b160222926bbd0f3066e2f6a5f3d119103b0274910481780fa0ee4418808b102e489c5f3830d155619ec31884fb02e2198c40e8f4897cf0c345bd8aaa97bf197c09d84b490833fd45c248178ce201f41968817172e210452283031fea356415989869083210447fc671065a2e5a420c3b90116210454f86e91fea05c44478f4890830c2c5c2865911fd205e338807d065a0ee40458bdf172e210433d863109f605c418288171e912f7e338832d172e20c45bd9230918f19644634bdd856a0352580d0f3066e2c025edd1e9242d2e5e74a87ae96f743cc19b867b160347a43169216950b0f848d08566916b023c45a48c38ece46ca03ec07d10ee230c48188c3150a2c5a559c30514412a16461883115092a3602980ae950b19c419686770dd62af44e58b09011e3f32461c07d10ee230c490883100fa21dc46188d3065619c41d788f9123228061b787950f5e227c395875f07c209f470d48c39062230c08b832d075e27cc56e808f170222d610e836f116a0f8416e87290c461e424e2c361238d245618689b6918701f441888c291ff2e144c488c78b4219a2461c8c70ce20cb446188fd91022b52463c32d13861ef44f348c390e6023c8b34881843a48fa3dec36f0b6f153c3388e16841f1d7c2b1418394d2211c0c191e9011602dc0b7819501a60f0c79584fb032e3d341078637028a07943de407d9062060c03e85b7110223fc0b781951fea2c540f28f64910309a41d788e7119223f4195889e8dc70c9419589a68b6f01f44188b1723d209a46bb83af0ce20cb444f8ab3138a023c85885b70cee1e5458085df0dd61cac2c9828307c2167410b895480fb239c03e883123d235dc4908269075e1b8a41bc30511851b8e33d86310c5a18bc27d816f0dc6227c841832b0eee231c50046e391960cac85888811fa2245203ec6e3106229a4423818302ee049c03e8837244d29e64f98a79149920de13483af106d29e610e8969858a0b7241bc117065a227c7fa867b13ca2b4c0478bbe80fb045c0c191e91aee01f2374c2c7066e0c72199c65d242d01f619683410cf618c45cb8be117b62f9c5df84fb0cee019c208807d02c60c5c363818117ba0c140d180db053e0cca371c831030647a41348d77075e1ba43718a79106e25a45544837864a2e4c44f8ca11102245c2a585550bbe05bc41b8b7a94f31b8c418818323d209a46bb83af061a2aac4b4ca79065626944d78969118929e644f8ca1110223ac2a585550bbe05bc41b8a9892d30dbc841816f032e1ddc27d81110e6a115423e48378b3218dc27d46e390621ba413483af12d21b8c5308aa9153a26d42a7836f2106087486885668dc720c44b486e914d2211c0bb81270dc62e4a374c8370dd2105c2118f690c2d1b8e53c8117065209a41d78ff5113e2d9454286e3179d2a1633889e515a619dc04786c7030d29e60e4852b075e09a4194889f022e05dc0c1883723d229e43dd8ff51a5a27940478ad294f30ebc194889f1aee13ec87386370c760d8453c8a85079a108c2cc4969906209a41868aab022e0cb41d78671113e26bc52d808f179e459c25e83af09f6439c1b0896924660f32534c02b04ed20c67fa883091b327f446c8a70906320c41568bdf247a239c41882ad17922c74338830d14aa1e443b38a690a9e46ba378c6f105b923a610d82a9132922663b4876b0dea1ce4314c62905b920c67d4923d11ce20c415683af113223d433883250f2a1e443958767061a245c47b836f21112266338883101162264439816302e2045c19688e894b30c3c4a448e98cee2234363808d030249040e28545082e3fc244cc2ad113121e61868878913320c491e88e7075e226447487b28c5318a423e48e98ce223a454a8b651222) (q (ReplayFast.packedGroup 6 0x487459844f7822a017c196845f09f6191433d85d70eaa17640b18b030ce20ebc36288eb09ee1caa475c6450cf6175c2ec888d865a24c413490f30e571cac2838835865a19c43c8808f043a2232395c88113851b1656a872b13cd1a7622f8e94845b138486d411580be48744cb88fd202a08b44758ab1075e487422f84fb1f9a0f541358163022a22044ee41158ce21ebc3ca91bf113e1d7c362829d210a20d40888115090a122425e8367191e446c06e821d220e1a7404a422da02a017c90e899711fa09ac338822d11ee234410e87af1f531d7c567c36b223508b680a854f132e23f41d7822d14c2413c4da422d80be117c27d8fa9202a153c4cb88fd075e08b44ee8acf209f0874047836b150908b622f84fb02c608b2812c3011341405647e8b849fa3196c32048fd932e0c3447e4e958906430c1aa837e8e571e5404786c50e563a527e6c44124593ea67ac83cd005e008c00e84e120293d6620b922c9d2b0f840c28e5186ce04442444a318bb23dca4cbc5d91ee6017a116c671064a1e5436288350222121425e8c8f085e2b8a03ec45f00b6015c244405f80be2c5c03e85d71fea28c203eca3100be01f41e8802f003a265c15682291e6e0f3c1e8836106aa108c1b1859b16a200bc12382ad05662c2455e89cb14422c444b7836b043a08b47284bd7961222044e5499780fa28c41e8836106c62d4402f8b7b14e60c044cb4b7b8c8620ca5a8c643058e19643204a319462017c5a88b1d0bae0ab402f8b7b060a265a5a8ca3100be01f41e8802f055a09dc58e90f31565265e50d8881132d28c602f9246918b0c0451848b596da2d047708b5690e7115c420c36d118520b68bc87688c53087410d892a84d70c94196832b11890596195879480bf01f402f85d90bae0f3c1e8802f04ee105c0b2854501a607cc01681e70501059602f807d0bae0f3c1e8836308463cdc1d781650b3609ac31447c390e227a2135c07d00be05942eb85d90ce20f441b183cf08463cdc2cd80d3075e1f0c7ac8459105a3004135832b10e628547118ad8905b20b41928bd68f87279c5b38b4f15aa0cac22c8efd0a0a3d7459b416580fa017c2eb85d91d2a01f402f85d90bae17e40b246ef8b1e16642ce824082cb0ebc1e780d307a200b40178277116a1bbc8798b511eb21f0c0b289f9065621023e1c67113be1f0c568416582ca0cac2834f598ce227643e18acc96a32e145a6c305148922d60bb8281065a22d4420405f9fea017a5a4cb4d16922b244388b508c532e045b78add10e22e1a02fc62900be3d6403e87bd061224827acc05f00fa3d645ac8b8113e62e4c5b7867308b20cac2668f6986da451a74acb59170227cc5c98b6f15ba19cc22c832b1d293d66156805f2326489a74ac4cd1c3b0dbc8a34bcf89960db423b48ff82220b72135c9df13de21c44e1405f9fea017a0fac36d1839017e03e826b0f7a18a402f81f48f7b105c47f41f58f7a15140fa81e711d72344440891683eb0c340f381f5118a220447547bd875e2cc42a281ed105a1ef419288409663246444088d28f7b1ef4192882c8613079c2a2405f84d601f4598844100be0c243f080a506aa3e9c14b4b31855a2f3c5c28ab116622b8a5e7cbcf08b21ef41928a63153e133c4a547bd861a298c3de8a9e97af19c4498879504d21d3438b816320a20c7a5e7ca8b169e2b34598c3250f7923a60b182690641142622c914684d718a403e826b0a1223a2580c36f218129a619b8333847a0cca284c67114d214245c289f9153b0cac10e8bd68a130ebc54e85090eff22044ef45098bf2059419589690e2e058c3748507860a268a0b2c4cd08b219c48df889f0f5e1ea414e879d0e6a1d147b7847909da1c5c08985070a1217940b286b70efd2a7622c86711232279c5b3832b099a1ebc3d487350e8a11e438b811102c63f5a534cb4f110227624b4ce950e91252e1b788c391861cdc23b48e984d601f41d788e911fb26dc54f888186562202474c8e90ce20c94186922f04d21ea43a283010e2e294c0b1904e91d32a2c1868b5c91070c9c3ca46ef879e0f44017827701a619c404583af0dde20b419287a90e8a1c5c0b190511e9921065c289f910e62b8a416c671136e2a7c53187c386562802377ca8b159a2d3c4ec832510e509ae156807d04d61bbc55882a90f851bbe184805f014a0a5c1548215246248fc192888284d719c41d783cf080609ac5c28ab115c60c943d7875f11d2386a135c5f904d60c3454b426ba462133413c826b064a2a2c53184590ddd09ae2668671113e1ebc8df879d0ebe0a747b785e50efe1b8413581fd1c362d82377c36f08ee1cdc3b387290ee6386c1f09083042a023413482968c5323f4416807d0c52045c196884118022d645c08a790ce61bba420c32d022e05dc5ac8841172619cc22c81f522b22dba47fc441079d18a60bb882d11de01f447e811716b22e044f98673043a1ebc7a5873506da18a247ec07d02ee0c24156882d11de21065ac8b8115ba19cc22c811706de43a2416c17700fa20b4184884111fa0cb408b88ff0ce21ebc7a582b316022e144c48c01042e25a452248ff9602279a47ec17711fa07d6045844103ea19ec2a280d30c660d1c7a6831b14d205d247ec3af116b0cb408b8671116a1ea43a28305110229145a792290dd122d633889d9229a277a420c8b511fe) (ReplayFast.packedGroup 6 0x1d5c399918ea2db10841e646898c961a247a0516786d23d028aec3011501456622c83b109960da4217847707ba1ca439b514d88b213ba899c193032e039c05551078c3a451a43fc67110fd43a62688afea1cf132c51d50db943e0c0c4b650d1861e0c1449b4f0d828a3c32864c4d114cd28362678a1892a32834180830312a124ce186830f060a24ca858c0cb11dd06160c288ef21112516186830f128942260c290858842149a828c0850116030c066915c9f9b115c8a34b2d965a132c2688fcca09f0b3c18d501580420352596d015099e2cb280acae709922bf27e7c087004e2232596c4c116593f362628aec9f97048427185d98bb212127d6c1b503253d6607482bc9e2f0c7418f8089059d39460438089063d32860b6888c97b7275c7ef89d0859f0b3416780309693021c0428196967319cc3388b56941b24fc1858a0c96670c947ac4ac3860a208a54dc325150f0cac4db4a8580c63eb253cc6e921e6058c8f48fdf242e197c32e8b38947304847e54a2f860228ba518c337242d278e19b915689ab117426a8482920316542c888f7884e0e2a477c1c31e9923161828a34912b0c1451e470989c62252372c6e50e121de41428269011a0c6c0cc8331038a0d1245ac33721e6197c5ed48898b3e19a243fc67316b10a0e3d787911e961b9c16e8283011a45b2438c59f1e2d1fe608883d1838a064a08ac11516de2c5c43883d106c2428c43b87f890e321c443bc32b13e521c65b78115162e21c40b7911d10ee0ee427d863f063a2234010881d235a44640c98339067a044443f90eb0e762e0437a8a7890e304545b78b170ff31fe441bc36d170120d610e832b1e511e2639a87888ff32d643e1c4cb0a1319cc28443d1906e0f423dec2c70cb23282395c4350b371f44254d1950c050f3e0478bc4822b191402f8115079e177433d43cf8c8a0f3a08ac11508be1cac08a921d08be2dbc254836707c22e044f9821d09a23ca430c914489530f8424184bd170227cc10e914509ae192c5a143eb866e0d2208ac05f022a0fac2ee922687d7166c1f58367022a3fd44f88b7f16ae0cac10e84a88b3704545b7859b0e57120c2718b928b370ebc31b859b1eea2d5a2cdc45d0c6e166c1958f7513e1176631b8f748a631d043a44115875e04542988b590ce627cc19587950e9a17642688f6c8bb318742ec84f10ddf058c37445d98c9a29322cdc6730f2a1d347708b428a630ebc467830d11122a1c4d98a9b0ce608743d787950ebe1d342b291330a961fe2157c8c5150d045629881150c8a0abc1e7c3eb0cf50abe15783d306c212242418305147243cc19b814906c747a417a42af81a60abc244830514721ba408e812102e90abe31b863f060a28e48798337120104561e8802f04ee43cc157405f80be06143de81850e56045402f83cf0bb2166c7fa82ad07a20d8c1d78b57155219cc19287a90e8a22d43fc8a4a8b371cac1e782ad022a14c408a8185055a468c0c282ad07a20d541b18361022a017c1d7859b126223ba2cdc2ad0ce61ea4186874522661fe444443cf830a1cac1e8836306c20f3c2118f37022a017c1d786ef16de2e4c518859b169219cc41a8ee10e9a1e5419589e30f8626fa41acac3166621c459c46ef8e5604540c283d1005e0f3c13b836306c200b421180d31e6e017c1d788f721e60abc41a8175111a1bbc31c91e107c219cc34287a90f361d147708a85097a12c45a14a859ede2e1a47bc72b030a23da467c325065626ca44ac12109151b062eb8ff4830b017c08a872b0c8a19ec2ec921d030a0f86196832b119d061690e892108be13ec0b186450cf6176422f83af15ba27cc5c0808f043a0614088848906ce0f8454287290c3e1e420c2c1850d821b1c7a586770c460b7208ace5100be045436283d106c222527d8c32b13613d6619589ac9d2b0cac475c21d11d5394602f81150e56138c34e4e1f947a0c0454b4a3189aa47923dec7bd2459045602f8a310229189e7a581c98c4e0b7208ac1150e56017c0e4883587a20d841aa893083931cac0e488351709234619588d0906b2b8c4fc8835124d32865ed831a991f0c9419589b4966319742ad864096070cfc7a64ad380a203a405346bf8d7e2a2247bc3d106aa0d84016802f079e017c13b893101a60a02465c63b0c6e23da377c88d0c721bba446c2770641072608a805f03921b141e8835506c224c436283cf08460ab41e8802f04ee0d8c01680d31e6e05d437483210c721bbc156888c914b0cb419588ca911b1b141d782b3132e22344524997860a0c3c49e41c9822a1cac1e8835506c2072402f8e1f12630484244492d9dea199247ec21d12591fe616387f891ef08fc2cc41c9822a0ebc0bb832d0392153c39583cf07a2034c016828104d232820e4c1151e6e017c39583cf07a23d640bb80d3005a0a04134836306c2108c32283af005e0cb449881c92016196c37741c982ee3ec45b381c91f9d1cae02f86c58c8a410a27bc63d0635045627b805f08be0454322867b0bb2487433883af0d8a234448b832b043a153c3d7889f0e5609a416290f311b91b1627b805f0d8a191433d85d913f11b1602f84f70c8a19ec2eb86c5106a2b8a475c7af0e573d2c3af82dd1ca2159a362c32d0c8a19ec2eb85d90ce22794569808f15a60ebc34e84e116ca10bc90c44f780be13dc322867b0bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x109446581850b6a277c5b58777043a1d7c8764185a3462dca08ac16f24aa18fc19082691f9e03f459981d711de065427e808d075e420c3be86eb0f7e277a07ecf5d022a30040c2861111fa05dc43f8341166e2d3c5c08a4508b6141416287a9231a1d145be8fdf0caa03f47ba8b0891fb18440c281151802190c0b7925509aa19ec22a863b0c7e17747e7831d064222347a2833923d240541dc87c90852109491c8b81148a2df43388e228f87086c47e44d582de495431f831d0672422436087c909aa149a308c185022a18447e58c0110fe0d040bb87a90e8a1f0c5ac8b43162e3f7c28280fc8f871e4437387a90e8a1ebc1a081770a9e1f0c33a81e515ba45340b180fd13a6087480d40fd8f5e1cd43428757097e43ac7b0853301fa06740718f9895bb2bbc5108acf88b62b1e16286530ec91f0e2a787910f5e1d9c33a8505236a2bba33acb25146a2bdc162865323fd18460c281150c86495433d84550c6e18fc22f86750c2219a233ac16f111a0084190831d0672190c33d85dd1e8a3ffc1dc87c90a061f0c5c88675162d1f0e33887af0e6a07947ad8193097a044423c8bd6830b3d740c24675899642a2168c7210ed106160c281978656279a0c2c877030a04547e5854f180219d419582d705a2274c4e589a321d6116c3299176830b06140cb47ab865627520cbc32b13b1061608a864302de495433d84550c7618fc7e78321063a223419c8021032e17740c18185203a13560f280c92349065e19c91e904d205bc6008f450d823ffc1dc87c9208e109491c84d5032e21da26ac32b13ed065e2a78675065627bc4d186510bc20b145e385b4822b3d7408a819709aa1eac5a78ad517022cdc22d85051df91eae4d784d59ebe045443f81970f561f0c19287910ece2b1c26a89f306d61f4226ac1971ebe04543d587c3064a21fc3c88767158e2b3c26a915913952b3e7af8197022a1eac3e1832510fe1e443b38acf158f2b744e1821d223613541b68abc8f8704540cb8f5f0f562aac54d84d50f8629ca3d5c7ab158e21fc19287a90e8a41844f9917513a5418643f87910ece1ea43a286770dd62b3c5a1821d1fbe0c040b18a4d058e0c84134827e959f08745674ac78f560c9443f87910ece1ea43a28643158e2b744e1821d1fbe0c0488d8163142a0d9c16386590e1211ba26ac4d506ce16da500c3b114013d7e08a8b879ebe27623d5ca6315062a2c555845b0a0a2a6c77e428388661eaa0cbc6c1032e2e0c0cb8283022a21fc54f84dd0cae2e044f38b870bc22df4185866d0b3e26225c3c3270f15065e3608283022a065c43f89f7155e2e4419387910ece087488d836709aa1c5e1b68b1a832f0a0c08a887f07a23c940cb89f313962a6c5cb41979e4a137432b887f064e3d7c33b87a90f221bac37a87450ece3bdc10e8779050a0c048768269011a065c0b1914d0e2e140c47f8b87149a0b1c09d8f710cda160c25948ff875e0c9c33b86eb050a02343bc87910ece446c2d883672496485a0cbc321032e0b0c47f4ef797ae2c5a1e8c9b711022aaa141c28302c6045443f8ef7153e279c59b8b4f064e0f4277cc32b07a13bde1418163022a21fc77b906113a627647ef8a9b1df14186193887f0f521d147af8fdf11022d0a7afc88116b13bde54d8a8b15060f4677c8fde85070a0c08a887f0c862a7c1808a45058e19643de846f066204841e88e208507045443f8a9b1ebe0cc43de831d063e3bdc161826920c2087414150d58242138c242506190fe268c4e989d908b6194c830854f13e53d7e360864321aa0b1c32c846f1ebe0afa86aca9b10fe3bdc18089a3043a1e4471086e7038a406e142808d03293bde43f8a0f15162a0c55582c50ca6116c2a78ef68b6b153c2da49af864a0cac4d741158c8605bc08a909f0cae406c88e84650a3a1b8c1638b02a13f05bc92a86370c7e2234190801b23d244cc0c190b10a4e1e1406480ab05f605140ca411582de190c08a865720364474232850309fe0c1c1de86e324a20b3a371d135111904560b7924f0c6e18fc19091e9022a42c43c290d505f605340a48192822b05bc927863f111a117c40e831d064209a4010845509fa0ee48d68193032a044404681150dc6495c2658b088dc705bc27e8111075e420c3bb8735213e420c3be86eb0dc61efc4e552578ce22c2423c873915361e520c1c16f030613f292ac16f214613fc8589084a4a71bac3b55251823e02840cb524d82de3f3c3c281d711de4932927c16f09fe428c1dc90b10a4d493627e83ef87de0652284c36d0a1142a621a90a8a49710ac1fd50b7886a46ac85b48c386da116446152458a0a3f7c298c5310931271621189c507a5490e10e90eca4830ec41ee49a5860228423e1c9a506da233c3e149a5a2b226942658f8386da0cac284484787620dbc7de8f830e6e058c3b98847064148f626588409f9b0dbc7e651378602285a237c88d064200ac017846f226d48be8e4856894eb19c41b78e1b0ed21d9c39c879108ee115c53a5229896a12dc2128524a44f10c41ee52218602252290dc0eb20f6065290cc0c90a4d220e33888828f1f1e3c2995217864e17fa8f2cef9229929d653a832713991e3e3ae878ea3c30da48a351c7860228d23fcc4790ff23d828dfc785018e06d48d24785867e0c723a9c7530f09468e2f08b6aa31f19c45c951798a66) (ReplayFast.packedGroup 6 0x2c743b2c8c316b91d2e10e89f48a1309a447142af8f7e2c745ae8c8f0a11060e1b69196822b136407e40b7855e04543a580b717262d744238ae2816f03f41578115016e07b40b781828e970abc08a80b7231e2bb458a8abb0a9e08440b1816f15ea0bfc1d88eeb0e921d2c3b9908304d243cc5638a1e842303f40f68183911a0c840ca801b225502de8c78b1d016e060c17f918f15c6211c3bd89f0830721dc3b240b782de02dc3c280fd02de223400d9133064247a401780211f9e060c0f38513243615241e6814909fe18dc17d40b781fa034c28a80b70f91045607e8ff50bba04540f6821102d205bc3fb84e50f5714a421f8548842303f40f68fcf063a22348d28339004203247a4411581fa08440b1816f022a1eac58b8459106e3ef4398874509de140c3fb47ab90fe2b245908af10f563f3208ac21102de3fd42ee811510e627344238a57064a14224e6ca650602285c463830b12c121ce22d821102c621044394115822a2b944e68abf043a29d208acacd13b22bdc1b78457043a0452439c9cb157a08747758fa90e91084607e831d111a0c848df82111dd22d42157c2af10e5220e0b490b090e72e4c3decb4710e62c7226ad253050911be0b7924d063a0cf447542af81fa0abc274846f03da13540b4874d8fee1394278c5290876152226ac0fd03da3fd40ca83f509ca1522237c2af08de2c5c55584d513e511be23782ae89ab0c9c284446f91861b0458d867308de19544e5827b162111be274864308de058c33989cb14e62bbc441845b0e9a135427842af855e19d45c3477f819214a233ac16f063a0ce447542af8efe0abc3de833d11d621fc54586751642275422b83271ed119d64ec8327172d0abe7fa924d055e153c7fa924d151621fc19286750f5d1dfe7fa877f0f7a0cf457b88eb9f9e03f40b7888d03d6008406a83b90a261f223bfd24d15ed1dee58a8aa915b60c9c70e476596463f3456543638f221d9c8a3911b16290bfe22c845b15d909ee2f0827a8587110c21d80d481fb0bfc4f182c3169a03f217fc0fd058648c207ec2c301fa2e12161c0fd06c60b1c3b282ff11d603f43b283630c7e1dec4ee82c30efd1dee475877a8ecb0d8c3b289d70eca03f45c949d7858e2432475c8eb06c5245615880aa8ecb0d8c3b288eb858e2a723bfc54f0ce23a523b2c77b1e4a1dec2a7867106c60b1c161863f01fa1dfc92a8915134227444eb865308b61d943a488eb17b524561b182c30ce2153c3bd863f1d2923ae0b181211fad1dfe07e8363058e16d407e8c8f0ef6153c3388363058618fc475436386c61dfc5b748b58c76118448047f98cb619043cac55923e51dfe1b1877e8efb156c11d85948ddf0dc424443638efa13441b14531822229e21b1c363116a1df43fc8f25232627cc339832b060a1e543a68b431fbe1bbc52643638ff23c943fc88b50efa048448a81e50326058c44089d30a0a116c32585070a620cdc879812906c52456440891491970c344d448b591961df4268877d0ff222d44ec8b59164a0874325881c91973c943fc47bf82de119488e888d09fe147428d8021005e2f9c1e6477d8ef63c9451980fd0f7e1df437481630ce62d1c77c89f88efb1efc51980fd0efa2b3c0b18b4709d2116c4654acf89d23cec18e83210a3e2d1c4fc8a53067247a4282821d0286395c1728dde8f7f03f451986730ef61efc0b180fd191e19cc3d487451fbe2d1a53cc36709151efe647832113f209a433b86eb0f7e02348b749b59f9e05bc4da888c94671dec792877b01fa2d7445ac45f24a921de544832713ad1fe63bd87f91dee1334519887f159e0cdc45a8b5910ee1a143d4879b0e8a3dbc53c48b5959e1ba40b190f323d20cdc266888113b2116445a82f51462274c094864724892b3e4868a9d9102141a519c77b1dee1fe47e7816f0dd222344da890d24aa115491e4a2f860a2942513c30512811fe63bd80fd0ff221fc5008a9b172e353244fc305061a283a3fcc77b23261dec50084cd02de0c84134867115361ebc44f8735075e13fc3e484550a061fe2500c30d14e51dee07e8b8501fa1dec4fc49b582de00bc18e8339223a119428d84ff202a3d141e6477b8ef603f48c78a9d172523fe55888fd8602294a477cc1514c11e2e32f8f708ef703f458e4775861a1dea2dad025136909ee3c585fd0f0e1d8c3ba8d6104f616d2474c30d134d238e51385b491972ce4465854f13e23be45ab48cb91c60cac5ed88cb1341238e3d78795158e1d347ef8a3291972b1c3a4481d8cca3bd46b04777843a238a298c53109dd0f7684683dc822b20b470d40fd81fa2d9c07e811516dd18463388a00822b3d7407e81150c223004338854f1696277c3bb832b0f5d184608a80fd1666184446582c70ce22d2c5978ad108b61ea41d887451039232e07e8e1e8c2303f408a86108efb00ac65046118efa0b1c3608b33152e2d2c33887a90e8a277c597861108b6207627888e9113d1df654b89df0a9e19c41938a2f0f5e1dde51e8acf165d18463388b7309ab087447f41858142066208acf5d02de153c33880fd0c860454600867b09aa49542ee84550c7618fc7a28fcf063a0c84446833904d247a401080d507721f242148425247206142da8a3d165e2b1c3bb411582de03f492a909f0c7e1b047e78321111a09a440e8115160640541dc87c90852)) (q (ReplayFast.packedGroup 6 0x3be445586571dee199c316806f0cf6112c730888b19d221841cc8eb29def1964067806b00d2007c00a8ef71cb53be632b88ab110a01bc036806b0cb21954411889b10da0e0c26284e31d0a0b946fe4de985c60b846f446578cae3be44554efd822e11fa77cc65f15853bde0ae81e5024d3bd6036806b1dd318f431a82fa9d2b453c3324e578baa4242566c5d11599388e052907290a7070c4294ddf8cb2460236cc2a30db1209e06f88269b0f0b848fc40ff80fe03fa1a2c4e109090c9e19383449af313844264d4d850e43ca650c05500b2064260ac0d30be53006042808b07fd2f9e043808b09fd2f6e4018d20827f04fc25b8a79096923f609982fa8ef31de418688fc97af18dc31c810e826b0b3c018811b02da11a409a4bc78cba08f448040e581ca02aa5cbc15703312e465a384c116392e1e11c821296df136c40d4b5983ce06440b0815909b643ea5abc1ed03312cce22c847c964713e427f9075037a0352581c65d0b29283609c815e90e728344394af182422d22572c03102da3c5a09ac135021d2b86163878a855f481c15744f1899e13c256ec12123352b3e1c18b46959b17a42e44acb823e0172555c08b15552b260e1831c958f106c2934abfa03a13f23f9c0410fe52aae1aa8030916f22dc571426d8b6209b254ec361079528362688a0c8eff031c3bf4a7d888203aa0a0c14105f529e6212838c94eb125407f4a59a2da13fa0b5c16b09f528ce4b684cb130127f632e88eb0c81275e1a991d293ab21ec0ac49cd92ee0c2c5404947861a0c3c4a349b5821219024d9c65f203d23ae16488ea92d301547c8495193ba132c4e449338382057a475c2cb006121d644288750a0a21b2474c4cb10b5238e451899506162ac2423c30d108d204640888cb899e43a2233c13b17be12cc233838c916f0da458e48a194c60da4539488d814a0ff2441c13b05e921e631f82f690ef211c186830110e7439c50f4847908e29c42658a94908f133c8644811963a132c5ba477995622a945398a8b1e663dba3b2c30b12d91d360b584fe8dcb10bc5704507836e149a277c1e3244511be8438952888721e452c8a9487df10c486641eb885e07aa1b1c09b03290abe3248b3e842324cc4a841eb86d2132c75741db8baa19ea08ac1db13c602dc0ed811501fa12f40f685430cc6220c2a4836322ca133c40882c2822b03f405b84bd03b60d8c0f582af042221fc08a8b1513e20db441a421181fa02dc25e81db03da150c0f582af0a92220c281843b08860d8c08a82110c662c7433d8b5d07ea11640ca819902c604441b6912109dd084607e82af07de2c740b18b5d08b225a427741eb81fa12f40f685431106152421d852902de08440ca863307ea19ea0edc0b7097a11bc0ed850703d61b9418684c914f91b9605b84bd08de07ac0ed82c7119e3d8c37241eb816e12f423781db0a0e1d340f545078c8a0b1c7e7850701f91d3618686e389922a0a283d16b08ba197c3718e8702d2062447141db816e11bc283865f0e9a076c4d9830d097a3d6c4f841db816e1d340ed84cf1ec9076e07e80b7097a11bc0ed887f0a0e197c3a688cf0eca0b1c7e78847114208743c886e70ef209a4924831b066238840e288e2908f35e405b4765897a3d6c554474d816e1d342678a008e9b1d3405b846f0a0e197c25e8d79191e076c43f8b968e9b02dc23785070cbe12f47ad8b1c8a0f02dc3a6850717263d942618d548e9b02dc0f5888111d2130c46541eb816e11bc440909513f1076e16380fd02de076c0f58321111a0c7421d8021116d076e0b781db11d5141e05b84bd1ec611be05b846f01fa12f4439446f88de02dc26789fc89e31324532446f88de23fa1f3c3e70cf5076e07e90b103b6151a237c0fd09b202dc25e850701fa3fd4321876508de05a40f3874c87df223443b8320816f02dc32284f10cf6211c2ee83ef01fa07b43098548908f211c1b1c0fd0c8a19ec0f685490a860fc41fa88830906065422f845d06c52436332830d214121ce792812103ce21cc308d0fb032513c605b83ef0c2213c241bc16f09fd13c605b8f25016e191407e84f1208620dc1f781e701fa150c2a48883087e14a2471c2c30a9113c627880b70bba3dca461c637090520de07e845f02de223401788368dcb27c4554821d0242122c37283670ebe1f42278c0b701fa04840f38199013a0afa1b1c4f106c521de0108ffe90e704840ad484789c203f241bd21d21ca13fa3fbc21d13d91d9607e87852162076c3b247bd843a086c497436386c606242a146118c7e425a283c6391eb50fbe07e84e1016d0f461a9838e86c7122c1f88540816f0f444f18363121a02da1b1c0fd07a202dc3fb863f0c660b1c33d83ef06c61ef42839043118a0cac182861114291ef61638ab287df03f41e887f70c6619ec163863f03da02dc2ee83ef0f791fde1e880b713c608443decab31186231233ac1ed07d508460b7867504210f4605b830d07a11dee1868aae8ecb1ef40ca4755843a27e21b1c16f09fe1d548b290a30a2a144c7a440b7816e1fdc07e8363055e2c743bd80fd055e1d923dec67b07ea15121b1cb1d231e1ef44f88b410656087422b836d06c50fbe0b783ef09fd1fde07e863923011efe2f08d868ee729cc1808a20855f144488e40b7816e045415789b50ee62c543bdc9f11f062d5a3b9c2af136a) (ReplayFast.packedGroup 6 0x1dc07a90250c8a0dd41b38c69073631d41f9825917aa2e74088862f0c5a190c2ca850f0296422460b8199099e05fc43289172272246a287cc39097a18b431986430c622ff425b82fb05ca41d451540f5806e01e40348447097a044433c80f518b611d41cb83a1211231a463a815b1e12106422681df18020b0a07ac265006d00f61d283a718a100de8468447006e092425e811102ba058403590912112132c01e84cf074e1f34287902500b603d416c8c2081eb05740b081b300d6106407a80d48a1f190c62d8c510b46160c2bd84190a7a03d42b58c3118be316420a8d6f0dae3e6c3a7868b00ea02cc2874d6f9ade215462291ad187500f61248037211a424484a864500ea0e9c1cf80d918c2312c01e8bcca12b42448469095073e312a84ac68d0d2e044425e815d088e00dc846908902c218b4322863106ea0f5426783a7073e31841f9853d179a12c406c809302ee3662848c111097a11d4844815ca11b423416c8ba6a11b09845dd50898c86191446c813b20ea2bb201ec3f306e900de3228033006e00f40228baf173e0dd479a83f317660e6c5db50878d2e024a48bc643022e245a6acc6431ab141ce57387c0888f406c22384bd20e62b9c808908301aa077c28c8542a107145c21f85408f571eac2a150758c8a13c618684f0a0e7190c3228b4720c3133c5775039a07218cc3188ae717be145c88c503983be3fe60e185429b33190c3228aed022e242243bc911022e2bf2223c4bd10ee111c7fc4877856601e425e81110c8619145968d9910ed2546321864512a20874583cb0709962d9257cc4cf15f140c633c861715ce18b43188f1d01aa109c2584af989a22be2812c6451e69407e069867908363c7280ec4ef01aa06f40c9501b8c86191440850158c5a18c40db81b3096921660f281608f9b0444321864516921f3442c50118c661e92573c62d0c6201ac03784b6920b03a40cc48458c8a241408b8ae68f83191442281170f8113ce3228a65022e23921b0c36109e60f4a803d0c122e1401666d839f1cc93fb600d90049fbf01440574fd78852449a7e7c2511f9b12a42b447c987821f22564c1bd15913f0e030806300ce32ba7b2c1a5033a32a20e8c52f03a13d4622e8e198cbe04ec25b40e5809203926d9c28b057536be22e90a49b5746d4267892c9b4b45ac2698da180b2120a6cfcf3f08ae3d426cdc45b22c5366609d815c959b155c566444188820fe26b9c5e920ed35be1708d6e9a9705fc0bc8d4a9adf0a7c11a48798c6e21e26b4c5c304ed359620c83909aa316843374891912205f40bc8d62912335440bf8e18900f201c69847f18be640c42fa47c580d615242a190d90fe2150c2a4841b027601ac0e088911ec614ac8b2852917ce18c4078801700f63da43e2867a912303c4780802901a91fc62a181c10a921fc42558143005a3c020bdcd3f1b4205ec6d7484f9b3e05ec6d548079b3205ec6d247fb9a6e0e5c69c47f18a9203c42a181c1083601ac3f8802501a91fc603585490a8607040a187f121b11fd610d821713391fc67ae85430a92106c0788fcd0a56005c8b287a50c6619ec03d87c5810a0d0412f8265054a3d942e987f50f8a1fec3f887ff099e36323ffc891043a201a3f8c7f1043a213a3fdcd6d1ae60e5c6b747c587aa3f0c3e28db28feb02146b28e2d0f8b1f1410e87f1100e1ffc3fa84cf10811f163e287fb04fa366a6b2cd631ad20e5c6b24fcd8a92150c0e0806b009e4024014837a9f87036c0bf872d207207527d4c0d5004e09027ccc02906f13e4627481749f073f0c03a4f698cf60fc47b2c6131ec303dc2264f5f843a2f027a6c0c701a611327a2c10902853cce27085489e2f006478b48098532202278bc02d06f11cbe0cf872f1f153be601f80928caf0b9432b4ef780aa1edc0554e8d8412090273bc41f06b60e4a008c00b002208aa404c8091d1939861e084fe9b6b144c91984f893f70c1418689fa9b2b04ec0af4d9380b640441144ce980b608a264fc559070e16525e0d1450c3618647934a478ba63fd2474c5fb232a158a450c92d0ad1226e2ab85908b6743142d9487580b62aaa406c06b1e2e0414018446f88de0c0c1858a0e85b70b6c23e47d9948e0c0455147cf863a18cc18f80890cf6174c2ed8f4c8eb3228418688b68e7703c403481c3200d1a560d68fec82571cb434a812a8d8f170c2f94535855208a2183c7330e3506060c0844b00da01ac1868305060e1d644064307860a01b451888228313155c72b418190da06240c081110896221445584e310b643ac39b86870fb2208c18187e70cd216840c3cbc111510606455806b00d205640c4844b110a01b418384e310b6060441e83010eb2208a0c0c1c500de01ac03481e50f9e0cb408b90eb0e761b1c0c081870a6a327c24a8ca28a6b01bc036806b01b200d429a8d951b260e0c127889b230a1f9a29ac06f00da12546da824f05ca3cb20c4c06b00d205740c4844b019e0314036806b00d204840af81f71eea28c456188aa831321b408880d1019e149c225888500da01ac034801f002a23a442d812721d61ccc3ab815f038a07940c4883d0a6a21d427d83010c7e0bec411485d897a425c42e444b99d222ac225883d0cb20c044114ce988960c3441e488b875e171a225c44b00da01ac1828823066e0bd224bc457092d195e1718e768897))) (q (q (ReplayFast.packedGroup 6 0x1d6441d86eb143a0acc46c46eb9ffa191441d86eb1431075e3228aee8257166479085c6806f03d401b82d705b20464182830d061e045c0958bc1166d04ae0888ffd03ae04ac45987c11275075e7fe883b03ae2f0451b41d78e9e21740eb474f86da47bc30c8f2884233e0c0ea411984220b6407a86430c8a04645768a710e9e1d660958be68e9f19143218ffd15fa0acc58c86eb886a31d41308c208233084407a81110c5a190c3b2811904aa097c0ac86eb1b322a040c98a3121f51bae088825f02b2058413084a5046904663b2811704220b6407a81110c86308408c808d033236644798ffd05661d3c491411985b200dc61287650492045c08c821105ae03d408887590326366443b86ea8eb3190c3e2883b0eb11f1632186eb145643ec3e246eb980e09247fe86eb0f8a053c2508ba7184e1f360d18fe68f8b05645f7825905ca3062375c643148628ec1b686ea8ecb045c16c80f5006e044432187650f9a3ff43e2830311ba1f0451d47c59ffa190c45f89810f8306643e28c07184a30842978c27209a1f023e6c977060628aa3b2c21105b203d4321812b0eb30fac540412b85be044409d815901de3c4c03d904d180e30845f7804f178630741ed812a842303d40888643061608443b2811710ee06643ac8977027641340ac475981ea044418582110eca045c43b81930eb20b646038343183606ec01b819901d21f34321883b10d63dac321886b166a309431786450cf2139c1b68545183a411c21083750b8e223405b475981ea044418582110eca045c43b819901d20d043e686430c8a19e43ac8f1310d625dc0b0815904c2139c09b85451e3a48023b2c6430c8a2bb441d876490ef04443218d99107622fa3acc13b1e260562108c30106820b6416b80f50222190c3228a2b11b235641088ffd022e28ec46e819906da0234375c64310ba293c15489a1050a1d64375921490bb10d45cd90cc907718b43198f71027609640ac48218c5e18b432185ad0b46096c2cc4235977608d463a47c1894205623bcc52f0346074a3acc28524a6159a3a7c6430c8a10d443b43df9fc60f7a349c3bb0b8d13ce31686311fa511d62cc85a285ef190c32281f309cd03d601b80f518fa0b640ab8c7518522eec1ce83a30e9e31a211ac39d18d1075e52082b31409062e0a682f881eb190c07a81d7068e08d40c589471399062e16c862d0c66190c322826104b62fbc17d8c1903160b94515423583ae0d1c07a8037029a052c5dc80370c860b6461282611fb2406c111821117a6045c13c82ed2222093c61b41d781ea00dc316863303ae05340a581b318e22ee416c8c2504c248440a182f723a21f020ebc6330c5a0be43218645031628ac279830304b625da0c5c305061a285c4ff811703ca235a07ac47504b609841328249006e0444319878b01ea31c461b815d177230940708f930d163e6c6c38c49068e44ea07ac47504b618cc3c5826104ca0924321814d10ba13cc07a82b30b4615ac349818b05b230620c5c29f046903d623a825b029a18cc3c5885d09e6136c13280f3006e04443218631104203d43bc849f0eb2075c0fb87bb1076066c27d818b1221075e0888b4903ae3daa11ac2350dae3e6c798868b20e22e945fd910f17dd1a4e6178bf30d262eb2279c4f3185e0b945f9483b8c8a190c46c836d1076290a488cbf5175e30c46228c5101c241e20c5c64501e618bc33c83751e6a0d4c02a818b07fa3cdc72b82be8eb318b41c4841f23621d623bcc4db0c8618b412d86330f16053441080f501e618bc31884bb0b3206dc0fb8b491ed6108428d87598c86191433c877906ce0fe43ac40f581e618bc31686430c62182c2d1857b097603d40db8b4903ed21760da8347067d11d632188e30c8611d4422c60b0b5911d61a38633216611d23e0c39d18c913ce17182e117e111d680883470c8611d40d884f30f8201bc2d485ad07123d223e0c62f0c5a190c2cc85a889e70d1c3198e8d063511d6319831c806f044425e803708ea13cc3e0884510ba2f7c09d891097cf190c32290db0c8a43425efc111097a21745ef81ef202a2f9a488c6430c8a24446b74be78c5a18c425a84b7084a03545f3922897bf4054321821103ee04ec076815c90bb18b43218631169207940f1821102762f7c25b8425203921162798475006e190c80d884503ca110c26689cc908b00dc80d84f310891f0627984bd0c8618c457387c110ba21aa422c845099a3662844c4d112c541d630a8c20a07307ec126823289e711d40f881f3006e12f4319864309e6084481c90b289e711d40f381f31b320c342794475897a044423a8160a0e70f8c8d085688f8b0a3c1114475806e044423a87c4a037190c3228961061e2bb23e2c4bd02b6190c32290890f8a2cb409d8d6f90e60c0c182896c88eb00dc25e811108ea41340cc89110a923df462d84bd0222190c82685ad0332244430a85489223190c08b84cb099e244262cc6150b59245e0b786e88a1f07b42a1444784e643ca01bc037088e143c48b8265022212f448b8d6f00ee409462c8c5a9adf19140f987c502b5316678483a118e9245e25e811102c207cc80d474f98b6016c812450f8a1e3c4c13282d91851143e01b8447097a0444317862d0c861914318885902c241cc0f98b2d0962404429e87830b4603d67eb825b246900de01b8265006e) (ReplayFast.packedGroup 6 0x34b403f80df0c2a0d0c19186c903a614ac2284323801e34c4032819b225e1c3469d84150822351469c828786b6417a039c00f1a620b9c14f819b050e01cc69680df0dfd0a1e0078d310d661a0c127800f1a620b9c6a191f9200634bc12bcd3304130a1c3f542018c1a114209ec0d3018e1142067cd2d01da3212007cf7d001d01ce0d981b1184e34a2007c209001e321409b8072801f033c10481b31a5a037c03081c11a8206fc69a800f0336031c03a868b0d1e1b7c09e82411d1a07e46998f830fd210542038279057a35143068d3c827b04dc10440cf8412033c0658bbf007200ec6978d370402090c120865d05d604f473d42098412350c03983231a8a34a412b83619ab20d2e2c182428647436c063801b00f608266948209219234a2104cd2d036a34d40db8d41036234ac10482430482436c2b582df1a8a3e7436c86b2841334b40da81b10416082419142b981a6031c83e807a80e7031c1b0400f818e09240398d29001e0ae4122814f1a7e350c50b85830ff50ae603981371a5101ce12482b900e6003a15cc2490482006c063807b001d01ce03982491a8615f42c18d4504af34e420980c7142e34dc16f83951a7a1cec7828d3480e7092406390fe801f32146a1800f04ae42c2007cd43190a01840cd80c70ad615f42c185811a8a34e4209800f1a5206fc0dc81b31a6a34ac69682a300fe037c1cc86a30d5234dc37087510bca17e403982411d1a07e469987e904f20af2039c0cf01962efc11f825105d604f473d8d2e801f350c2be8d450b0634e42098c8500e6003c6a081b721b101ce6428241040242c2007cd39092a35142b5819b01a6031c16f812f0d6a1c641ce87a7070a34f469d807307320d2c005800f1f3e34dc151829d07ca34d469982b90799436e83c8242a1b3432469650d193660e2a864c1c502520562807c42707253fee0df81428e070a746a280f7083a3fea36cc7030ea21b62806c2ed01da40348078d3ca01b418c69b900d0b0643161ca8d38a01b09648068242a1630944697501381e6404a3bcc0e10ef140961ce8d389fc7148c7b84f7d84b6350a6abc25d1a85069e60d81a71a6a03b4696819f1aae34c47be86d71e6204bc7c5848d092a40948854f7d83f641541198d45083a3f8a6abc2590e7703c40768d2d033e1d3c7be807b0e7634dc00d8d41069a090c24a856b1aad306e0d38d3501da34b40cf824904961d3c6a18d3120c603bc617807b1a6e306c16f801b069a090c2b58de91a7a1cec6a084951aaf355c09741a7834e384469e422f8dae3f147988fb5000f001c7c541a785c603b4696819f1e0a34c40fd824b053e08bc0d386d71a563cc4097848d092a40966a081bd0a722b1a782c0ed0662403c6a14d0185c634a211bd0251e0903b66a18d0101da08dc698825d2002409600e807a846f099411b8d3501da055c50b807b1a7e34dc0a5801d1a52417c0d58d45074234f480d8f009a03340469c4237846e099403480ed00f6005c89442378832409469e41318356018c17380091f6a3f047e2800d046d00260038009026142a61d38c84936b34a41768d34849b0bb40a18107136907f60fe8299049a08c2852c0ef190a03dc850c39d1a79427e20b8d3d1a8609741ce8c849ab7123424a8d5aa12b34b4848cc45222d42360978d28a0f315f46a150598386170c81bc4ff0a51409683181571a6e40761d08d3ea0371234150901b1a863c449078d2ea0371b5c79882e5025d2fc612480f1206e2fc2026c04d17e140062c1910107193f8e2b585f50c16350a7ecc06901de03527e9c39d073e34f429c8d3e9fa303dc7b88d3c9f07020414d8fb49ee30e8c69b4f6b829a0e7c69f4f1d853240046994e7b9e5e442272cc19f029e34a26d1cda31a8138466a18de9872a418c69b4da3892a123c6948d99829e34fa6cbc48f1a5235be0a68d3e9ab7050c6944d5981de43f260dc4111836350268bcc451a79343e1cb8d369a03418c69b8157072e34fa622c39d073632140ab8d3e985f09641b0d1dd00f5017e139805f08420d8215cce8d066e09cc15c4c279f3a34aa42fc08110bd306e20584051a7634f4045873a980f2efc33d4bf582c62fd4642814f1a7e0e5c69b90631a852fd60df8071073e0e641ce8d3f1a6e34f40a684a1083614e443d8521003200b4084837907ca13fa5f9cf1317e3092c69745798ada0d3420983848ae715e42b94bef81360662251c4a31a020e7475744a3872a0e6468b449d894612743204bdf8a9a15c25e1cc21183a0f6c5e14b9b8b52185a59ac01d07192afe7c986d123ad0dde02a864506ed28c615482ad143b190c4714a1980b2049a50bc04f00f5281602a9024913717a444d49cd848a3a3456649b79cb20944675499b9bd239ea496c32103760c6a488c99b043a28da479c63d0b820c82292c5251076035246cc21d136d235e1ce83951a0922ce00d802f06f521de22e8fd0905f0c34417486b81160224816485d88ae130c23c417b9a1e05ea29ac017004e14d4113483b819a032c0458087157d1f162ea90448f8318e431e858e87c7023c1f1466d8cb219b23d2d1691b2d05f66ad8e1102fa368a3b2c17d1ab91d6631c920c8e9f030c82c46eb858e1e920ebc64b125a46ca08cc1e5024243c207ac3b90a2613e2054c273052e03a405440378222190c32280f505b20464182803703ae)) (q (ReplayFast.packedGroup 6 0x2f469c80b9016a00ac5df82df05960bb417786411a5211b40868d2b01fe163c0968c85009a06ae6f48d3c825b0e6469b8f03214103fe121913d049209646978c8500723cb205ec05f01722efc05e8d3b025a351415180ff1a6904b6016802b222a162c2df82cb035503fe012801f001e02f469d841f00be02e4016801900562efc14e80ff1a661714894812d048e1634811824d02b104b605e8d3b083e017c14e8d330b8a00b45df82cb21a102f609681b9017a34d20dcc2cb00be02e40168bbf05460a6c6a28d330b1617040d5c9b3201d02f609682df017202f407c82ed1a5206ac6428f8b0d5a1adc1058427084a35146a0829d0ffa06e2105c02501fd06ae09680b905da0b2c0168025001e06ac69e820b083234cc18b810f08d20e2a0d5c12d01720bbc16581ab017104b605c802b025a091a02fc0b90056017c05dcf7d0481017e05c80bb1a8a0a7469982a31a6a0c5c695802d004a007c00c82cf01f2003c16f82ed1a52043c236805f1a723dec79b8d411a761ff435c8fa51f39017e0168025003e006405c80bb1a8a0a7469982cf054634d418b82ed021e11b419b91e9041a34ec1e9805f0192427c160420d805a009400f8019017202ec6a2829d1a660b3c1518d35062e0bb4087846908da00ac7728d2905be34ac8f4828b01f2003c1d7820d1a8240241fe8d3d072a3cf469b420d89d6125443385e3164102ee05d841d084e06d669e80bf84ae34e205dc0b9003e0094015800f01aa41e42f882b5048502e600f80250056003c69882a10532351469980b9017609dc7f885f2817734c414c8d33053e34d418b802d004a007c00c82cf01720a846a2802b001e2efc2e080bb1a8202fc2349023095a043a05fd05908da14a205dcd31053234cc1508d450b8634ec2d7829f1a6a0c5c69580250172007c8948d2d041a34f405f80bd01f200b429784eb0ffa1af43928705076e14341a8848d11ee34e205ccd31054235142118d3b084e34e41a884291a82007c1068d3d053234cc14f8d35017e02ec05c80f9005a006401282cf062e34ac27587fd0d721af439283b70b5e207c69781fb0cfe00e40da420d85423514007841d1e39082e38182991a61074e0e98bbf0416083424e8d3f005e006c1c680c9074e321412e807a83a700bc1c741ab977e0e8c69b8f2f073a0e9c69c8d431a7e0bf42c1849d071d068603280cf049e0b848018fc51f0606840d58d2d1a5205341d38d3e834f109c0078fd9002e074a003cd3103f634e482a86db1f8a1a0c38c81a71b4634c469c81fb20aa1b5c7988fc508260a8403280ed1a5a0b9c69e80cf068634fc0a78e591a523ed4172800686870e6c69c41a788260a842b6806501da34b42bc83851a6e002c02781a71a820b9c69e80cf07361aa472c8d3e834f03b469681a31f6a035c03d82651a8501360768d2d01ee09941738d410346003c034874f1f92351420a807b003a418c69b8f111a5e18542b581a71a6207ec15083431a721064784838b009a14ac246823120d61b5a1a1c2e71a822fc41cb90551a7e1b6c0a787191a5212542bc41a7801e01a407b82650e9e3f246a282e71a82105403d801d1e2234bc30a8581185e40042d682df201a34e47ad81a71a510c8e13282590b250c561a080cf068e34b40d18f970ef107e669981f904db0a7413642e7883603c41738d3f0a72114430a8d4285cf350c03982b99a72418c687407380e600740e9c5bd1a8501ce53c8073026334c4096c5831a8503fe0078fd880e710941c584ab1a52129c2468a790ad62efc0398d3d025a033c6a1857b0f5a351415080ff026234ac18a8d34837334cc18b8d2a825b01cc69e8409025901ce212838b095601cc096cd4520be350a039c0ed1a5a34a40cf901a801f066c0078d3100e634f4067812d190a03b469681b91a8207040e181bd1a5234d4695910b053e0b9c03f8f9f085a0d0a0dcc0731a7a04b464280ed1a5a14bc20380cf001e34c4032819b057234a40df81b91a6a34ac14f807f01821b3c0e942b980e634f4203812d190a03b469680cf064634e40078d3101a60d6c0dd8d35053e0b9c15c856b072243742468d3b0106354a1adc00f1a6204b46428f131a5e07ec69580731a7a03b4696852f080e0c8c69c819b01a60b94813824b0d661ad43418705046615ac1c890dd091a34ec275850c825b01cc69e80cf064634e40078d3101a60e9c1d18d3f1a6e350c29190330f8e15ac2bd848d094a35046a28d29025a0a8409880ff1a6a06ec695434386861cba0e9c34303a50ae60078d3100e634f4067835b03360a7c1918d3905ce04c43d8848d04920ae21adc0731a7a033c1918d39001e34c4069808300fe02e469d8d2b06b606e40dd8d291a6a04c4246838a819f038407180ce864701cc143cd3d04af0e740dace11190901ce6a18073190a2efc06382650c2a0af47778f4c825b10441438d3880e7003c69880731a6a06fc0dd8d291a5604b47989026825b350c0398d35038635040dd81b51a5a037c0968d39050e34ac03f800f1a6201940cd86911f2634bc12b80c0850f10542068d45050e34ea12bc00f1a620a6412b412d80e634d40dd8d2b00fe06d469680df038635040df8d292216350c0078d31082204b453a8f3105321a446998f93041234ba039cd43001e34c40cd80d3018e0a7c0398d29037207040d98d2b1a82) (q (ReplayFast.packedGroup 6 0x25e206bcd9901ae34f415c80ff8832013459a85bc81af418c69b80d701f2129480e40f9a0c6431469b40d781ae053c15c8d3e81af053c69f80d71a7a01346b240d7a0c60e8469b40bd835a06bc4da40bb9a86096c0e9834a816b350c20e8bbf016a01342bd8c851a720e6405ccf691a6d02d66a1841d0c1217d2039c2df0c2a096c1769093066a34d202fc48f1add002e0d1912e801303dc7e44007801e009400f802d00e634e405c8d2b000e100c208840b080a350469d8d3d09ea0f2c1618792800f00246a0800b016a02e469580731a72001c694805f01f2007c012800f203234f405d8d2d033e0e746428fd9084234ec0418fa2817700246a0801f017234ac80c8d3d00e6311469c40b58012350400580731a72001c69480091a82007c01280b5033e34b483d8d16816b001c69480b51a620b9424680071a52017c07c8f9f0012350405c8d2b003e009400780831a76108427a877f01a902d605a8c85017234ac086802d0032007c012802b177e355c120824313fa15dc6a140b580e634e41ce80091a82002c05c8d2b00e634e40038d2900c6017c07c802d003e0094015800f1a7a41ec20d8d2d01aa067c0788c85016a12342498d3f0a72148427484f51a76020c1a886a30d421c8c01d8039076634dc69783d5039902d60048d41017234ac0398d39000e34a402f80f91f46020c1cc8d3b1a6e13d4781400b803e009400780d7019e035420d8d3c801300ac0048d3100160b7c05d400b801234c400580071a5206b40398d39092a02e4695805f01f202d47e08081062e34ca05ac02b0179002e0048d31005634d405a800b017b041c2b580fe801734d40398d3901f2001c69480b50d2a1ad438c80091a6206b424a80b91a56042c02f802b1f82002c1c2856b048e42ec4374009817a01cc69c81091a8a15b40038d29035a125402f80f9020e00247e04109800e34a40d680731a72125402f80f903723e8c05c8d2b005a02040418d331a76108c2e1817307a504160d686fe80231c4c0088384817304146a280b91a62001c69481a500be009400781b902123f6437f8c84821304146a280731a721074143410580e634e405c8d310ada001c694810505ca041a082c0071a5202e469882e50209041e0398d39000e34a407c801f004a003c06b80cf01aa34f420d84171a82219c69d40b9805603fc01580bb00fe001c69481a500be058c05c80731a72041c69e840501f20b7c7cf410782c6041c05c807f00e634e40038d2900be007c012800f01ee412406a8d41080629d205cc56b00e634e40038d2901f2007c012802b001e035c06781b901aa34f405c841b082e096c1208d411a760b7c4334107800e058c5eb802b1a86096c12082cb05f104160398d390826001c694807f034a03e402f8f9e81732f5c3e0858f0c76043a039c0b900e604c2060c4191a7902f600382e51a5101ce0038d2905ca01ca05cc07305be001c694802b048e0b94698407380e610946a080071a52100c0d684191a7a033c07c805f083e34ec0418f9e80e701cc69e8025001e1e5a039c02d071602e46a0849f1a7e01cc85440b9819e00b41c6856b071611a424680071a52017c07c8bbf035a101c7e0807f001234ac698810b017102d66808007804a001c05a90131a5902d61068d45017a0414695819d000e04b469c802d207a02d46988065020a34ac03f805f004a007c007800701aa035c06086bb025a34e40d48d3b049a042408380f9005a2efc42f8d3302ce13a41e985c50c8212bc6a1857f072504b60d48d3b041a35141268025003e003c00380d501ae04b469a80b51a6201940828d2b00fe042402f802d0ada104c8488d2d033a1aa414f8751041616bc2f341a9841a35142078025003e003c00380d501ae02d46988065020a34ac03f810700be03e41778d3905363ce40d48d40853708346a2840f075e009400f800f000e035406b80b51a620414695810900be03e414d90371a810bbe1068d45016a34c42b682ee841b04140848107177e083417888f30c810bc600382fd0bea003c0968d35004a007c1788f49067d0bf65df8105020e042410682fd1a7615ac2c282ef1a710bf62e18320841b001c0848107177e08342fb42ef849a009400f800f000e035406b812d1a6a02d469881051a56017c07c840b0536350414f819d21290a7e03f87b105be2fd214dc06500fe06a60d480c10d761ff2126c025001e001c05a8d311fb2093c6424007849a02d469881050212033c0dc8d3d0832106c20b8d390a02095c0038c8501be3dac69640079a56033c69e84171a76106c6a084eb08323514003804d0b25001e69880cf1a7a106469c856d12f6097c0038d2e84af093c5f98c84849b0414695824d035206746a08d2d084a106c68b8d38849b093420f84171a7234f41ce839b1b323212126c1051a5601fc02f8403016a34c403280c10d7604b469a80f91a761ff46a084251a7204cc5fa420d8ae6350a105c4fb07a506e600f8025001e035c06780d5083a34f2096c1050662041c18e40bd820e041401684150812104c6a08d3d1a723ce478040b5826602d205cc5870b1a190205ac02b0175017e02f8d45017241e405c802b01fd017e02f80b90056177c151829d1a6a34cc05a80bb017a03fe7be8242817b41dc11e85d1066e36ca05ac0b9005602ec02f829d1a6617141518d350bbe) (ReplayFast.packedGroup 6 0x1eba209c54d0add04b60968eba882348142268540881f0dd41bd805507f9103621a8ed8880f101c505830d149d101e18083051559101644f88fe87bb2e345ca85e11725080620e820087a7196c25b43cd84960b9483886b123f10f1e539811711e90ede59183c701aa05ae28e816a876717d42e343858a823c342a1435b84ea084a0ffc1ff10110d2e072815886870cdc16390b2862b119485541c9843a1d8c37681c90ac90bbe2c4902c818b031417781c3032a0d0c18a834a868705bc3bf431581ee3ff217ec36d06d62ae2062c1c3032a03141a541838c661e2a062c1c3032a10a406282fd02de14a2062c19503320d0c18a80c50852177c33d8f470c0a174c2ea844d0a9212f4088812109b6060c42d886d069f115c3258e948307229c44788570fae060a18ac0c50c863fd418a8605230a175482b434383860d0c1a5c16f1f8d0d0e037806b038610a40b7852905fa2dbc4438314866b036c06c8cc6862b10a481a90df0bed0bf626d8ae685e308fc57042efa2a2411a173c19f1fcd0ae6303867a850f13142828f668173103c05c425784ae0a1c4ac4041806a00fc0208cd6853f41b41c5429b833e21f2143c36912a9095e1b6895481cf167c8f640ad81ce02b2127c259048509360ca8051032508de3d7861f0ac508c67668eb507463482117c25905e9083628b8547083212ca105c5d51fe905d60818174841341b41c741f9847a2b820e9c9b7049e092c66f41cd8ba620020dcc4d50ac906d62ea8273052d06be22e8461178d06b62e88d73159a12e48ed41ab826e0b1c84541a986e612220d3c61d0c3245220d0c559070e163a0b3c08b08424492098c6370c7e0be2096c4a307463432087c54d11d104361d883dd1b35042e26b90b4821317842fd4107858e03fa082c61102b103fe85188371592421207cc1c30a4d03b62ea82730b99035e1e0905a81a300c477286ee819f174c2ed80fc818319cc8f240bf8bb6223205dc60d057d02e61a79112816b17bc2fa84230b99017e04280a115c901361dd85d320ed00461f68964800f0044003804d01e60562008c00701ee34f4008804d190a0e9c69f84a5204900460088d39214a001a008c0070192013464290331fa1003e26384cd14c9001e6a18007002234f40078d310b0602ea007c04d190a093c003806f017e003c02f8d2f017234cc42a86d30dc2030405a8fef1a7502d602f8d2f017234cc05f88550da61b8406080b5000e01bc6a1800f075e03543ee85750af6173c6a285b10fbd03060ff8299010202d40088d3d000e013464280610806109420f84270342350469d8d451a6a09b418a8fe88173004469e8d43009a32143cf8f7080bf004469e800700de02fc0268c85001e017a05ac0111a7a001c03780bf1a860134642800f0492098412d8d2f1a62017e02f868b1f3607f48eb8d331a8a109c7ff405f809a32140678f928023001c03780bf1a860134642800f177e02d430a84191a8a3ffc2288d33053a017c69881ff0022092413082311a5e3e6c01c868b23c634b429f8d3f074a02e2008c00f1a86001c20c805f1a6200447d7405f84b6160c8de40119a8618540038419177e034405a8d45001e01bc7ff8d33053a02fc15e81ff06820134642800f049209841188d2f0f2e3e6c01c80870d1634ac8f186d50181001e05f8d43009a32145df8d3900be06d405a86151a8a001c69882a101a21fac15e8d2f049200e40fd823100223e6c696868b23c50346777844c800f001c02f8d43001e01b412d8fa91ffe43ca003cd43036a18540038ff31a61001e6a181b50c2a017c69c804d190a001c69d80bd073234da05ec3e50899001e69c81b51a86185402f804d190a001c06f8d2d00230134642839f08a214fc69f4007810606d405a8d45054234e42098d430c2a017c05f804d190a001c0078257073e114469f8fd30a7e350469681a30f62004416f8d5a80e73f148a0405f817e34e406b804d190a017c0398251044634ba039c04d190a301c14890b080bf34e40268c85214202fc06b840301a203346a1804d190a003c05a86152012105c6a282bd1a8234ec02f80391a5e0a447fa85ac80bf09e430a805f1a6203b469782091a6616c43c6405f80be1a2c36f86fd0e1e03e43d380731a51017e1a8805f070a1c4438a86e11e621c0407c82df017a01cc84640f984823a340fc4073817a01cc17682a31a69017e0268c85092a34a402f91e31a5903b613c91d703f61b4c37085ad04da3fd41458d3281af03440668d43009a3214007824904c2096c6978d310072035c6a291d70db63e6c38c868b23c634b41ce8d3d2012105c6a08d3b0f4e365c89840d7809a03b464240bf809a321405f8d3101ae34e42b68d4501db02d485040d79a8615ac06b8d3d0c2a10646b2845109b2168a06bc04d190a02fc698856b019e035c21284271a82351415083a31a6e0d4c1c783a71a7e12940828d2881af0134642856b1fc5030606b8d34817f15ac6a1825b017e1abc69e40bf8ad6350c12d800f237a02fc05d80c081af0d1c696406381e208da026cd4304ca03b4696804d1a7a033c06b8d29033e018c07780f91a8a1024789807b1a5e007407f8d39200234c417282a1045e470a07fc04d035503e60268d3d034e03e2026c0d701da056c06b8d2905ce350407f8d39092a099402686150b563c4469784dd1836)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe1225ac5110969143e0528194895b07b48b284ad0a1d20062f680d48ffb17b48e7841f20ed1fee15880d48fd311743f447f9854e03523f0c1870b9d15962b287e0824b049406847ed8b0a1d6234ec69d213506be31d81ae853f18ec31f829e8e2b06ec7d64015802a1c5236fc0150dbd11b600a846c8db3005436c4695802a1a522fdc0150bf5160600a8580876f00541db44ad802a12b23f5c01517b9059e00a81668f2b00543ca47e9802a1fe22f5c0150bd5017e00a805e8fcf00547d547df802a39ea3eec01510e9002600a800881a3005406847db802a27f2292c0150a491f5e00a901e8fab005482747d3802a38ea3e3c0151fad1f0600a8ae4826b005409a44ef802a13ba2c7c0150b1d1efe00a8aaa8f63005482542c3802a0b0a3d6c01511d50b3e00a82ce8f3f00548934793802a44623c6c015225108b600a822c8eeb005483f4743802a411a39dc0152091182600a90188b9700547a440d5802a0352018c0150061165e00a8ee48b1320cc86f80b68af3061c72b45779dde408408a44fd9e42166227bc36f0af1114e00a8009243d0d3e1b7834f05dd112e2ed8ff4888b0dbc2bb834f8c361874416856285df2c048b841738bb6029414b4099802a39840b990ab0782174418b82ef0b96411c222809907f9089613984f701d9086610c83171cc108662e983c101ae172c2ab903483ab42ac31d83c101ae0c5c27e41c98c82061e00a8588830345ec8e491b880df05b436a406d8ce63bea035c3710905005600a87930e7501a61cc8e7e804715543df402180720b9a00fc673233d005600f80150301007e45580150eea12f4010879b0e86007c152802302221e3403487ed0656072442540698f361ccc23f836d11250086332864b10d9007e01088ab002a008c0888775097a1e343ea834f0fa5005630481d510b60754455874300d601a400f801500de049c0ac834700d601b417a8ac280df0754225888511561d0c035806903ca056408881870c3a01ba0c3c8ab099a00843a184790e6e1a1c3f382b3030d07d630c86211d2901be01087430fce216c15988a909a201bc03584531d2a140c7a740238e8601ac03481f302b100863a1830f0492008c00a80210f5a0ab4402888f044a1e7c10c85971ee619ec42b837b03e91eb6124806d00d2005401085ad044e074a304c4db0ee9075626b8608839f437c07e40b383aa02cc0e747a788ae12623d2c3991c891e7e3a1806d00d2005401091e703a512e61b6854d09711e4e27287748f1b13843bac74300d601a40f9815e8ea313a41e54491892237ba3a7c4e109051d0e3a1883d061a22aa3a1c74310460c0441e474380da01ac2518ef516a11cee7ae81808caf195c6f582e11bc51cbe2618f3e86c712446f641e983d20d8a2f2c27506410d2e1b5834a8b1b0a447b9458b86d622821b0c3610873218446b8d1086c3346c75983991d7d0d2e217808f20e50be687d834a85db0cb421c417d82fa16342f3806901de0e2412c807b002e06ac06a417d82fa3c041c580c905d905e60bc87a485db162c1b082590bce185c8e690f3231505fe33c861682fb0964176417982fa05fc0bc8d4885db179c07785e500f6012c176815707d50bb62c682f902b60bb41a442f982960d1c16382f88e4b19145968c7c8e333ad476183951d9910e677e81170c0d025604a84388d3f1dfc2a3407f80fe2a1205cc7230171025634f80948e2b3b9424444918e2a12542488e9e8e2b3a842498ea488db1904236846b00611c4e6098a608e23130c26689708e1f09448f1470581e60d1c15f47038a9206dc2a047018cb23dd237fc0ed0846395a37ecf65197a067c65346ed8baa157c13885c886c309741b046df81123c6a36dc54d0436159a36cc55d0abe17ea350c6a11e311b5608d8190896b119425a46c789822d1a35fc0f708a11af624784911bd51aee1fe90bd07f11ae62608f41060e0ea235bc54d235d1ad6138855f170d0a7e14f85988d67131422d85050e851ac6088810a8d5f10cc30146ad802e3e62354c3a5072e328a351c02d003a049a350ca7910351a5610f822100611a0e06c91428cff0c344a1461193f623ba304c44b1d0d181e8b082dc8497092c81746058ca6294a086c505085e04322fdc11d024600c2290d0210a4117de32288768817102c3ed457d8c5e15f2100c0f7040117c61448f588343196c0d045e781de30ba05dc0f70175179612c88628883175c22045e3840e33a22e2c4d71ea1170632d8c9e8b7f108c36345bd8496361a157c663055d16ae2e88d728b2711746d2458f88ca2c8a13dc67104f5161e1648b308b0b0d4c1ae84888b073c848f883fc8b03171c21380d48aff1dd435f405780ae08a205ec417017913d627a8f1e894718dc905412d825a128c1cf839b072e33fa096c12d0afe0e941d08d0a8aff3a9c1d38cfa825b04b475444df89be15022bec6350c7a08222bcc54d098614022bbc36f099a401a2bac7af1eda1d7c30d91ae8ae71d8c8d7861f0d0913b629984ed08560ebc1fc456f88ae48222b2c42b0c05148e1688ede8a433bbc07e450d8e3e1d6a280c42d1e7d13ae7b686650c3e46ea26ac23f042512e62168d7c8967137c7b184af9e8a410424244ada1de42b2255c12102c1129e2709096870b0e14241449f871e3b0a24ec45723c110b68e48562882b19547ad432f865e) (ReplayFast.packedGroup 6 0x314c1ce8c4c91231ee402e484f967a2c3c25f8b68800f224442780069bd702a402881b49bcf005c6f34de985f6051c1334de780520dec6004a798c363c9a44bc429076520a63398b5c86bf437484d8a7906be43da3d2c89710520e8c3d24de3890620f47d04dc186de477c8bd4db786de44e26d9c55b0475369618d892d067d34b61d3839f1da63c2c764457d8afa34b26d1c4191ec136862148528916b121485a86371169185e8918d650c2d354e0d984ae99e733cc6d08d5299e73a64679839f1d3524ce4998e5a9b430e941cb8cf49b3748ec1ff4d599ab22e0a6ccc36d1b2911ce3c88849228e1d9c2394d97819217d25cbc0e5172d23ae47585f4960f04b4131871895f32be45834d95963636dc58b4d8780f207c40af4d738ce62bda38cc7191ae63acc1cd8eaa9ae70e841cb8ebe9adf03dc15f4d5f82aa0d826add0c10f0d2ade3d7923f1e521d7c1b68ab69ab30f0c5c04abb86d60db455d41a783ea069a67ccea319f20e7474f4d57818e0afa6a9ccf907323a7a6a5cb371fba2d3a6a4c3bf20b535162ae85ce878717845be416b82d60f0c2c74d439dae35065ba8b5d0a0a2d1a4a5c457129534fe21085ce9a7b0e5475c4d3b8ba634a22c9cfb30f05134e269880506a6164a69cc4cf211112ee69c84ba96e33b6c56f842f16e134e60a484b09a6f0e647324d2b8cb61e542cc4ce79a56339a69ac5490a8603dc309841b08992f6e725839d1c8d200e4018bda9a673b1c6dd83991b8134c637f85f4846308c469883a50742346a698cd05074e3aca4abc43112ad328e75a8bdb19463482697cf4d0fc134b67908d2c87870f0c06a4ce199c60e5c67047e1889a10743f380cd0fc134b689185ce9a5734ac67283a51cfd34ae1d383a119c134a605a85c899bb3374735839d1ccd345e02c837a9a230a746884ce799ce3a041d18e8a9a23036c7c24d0f9a1e33941cd8ce29a1f0e7c1d38e82993f327c6734d019a020b941708dec9a03379c73c4cfb99ce3a141ce8e8a9827448c1b2406980d2304a663c347037d07be0f782bc994f3ad46908bdb074635947664ca387463c047664c9f9d020e647424c85848e099a622cd210d063632617c4190d7d309e0df83489837336466d839519ad304e6728ce1072a338a034c06907460e7473e406980d23a0a41cc2e519891e3e21a878e9007200c41c4c078836150a5fac0f705792d7e2f08b3e8f1f1e3c3014afb9e263652504cb5f14122bea5f9c36d245e35f25f8c7910ece0db45f7c5630c4a451a5eec8e7107d1ae6218836907061ae225ac65f09b604ec25a469f92ca03ac34f4ae582422b9252cc45f14b20d5427f4bd7a20a1e543ed4bbf8c92192c53d41a7834e3db25c3c64b098e3db23cec79b0f3a2dbe3b1823696b7158c312847c966b130c1774b318112021414b4b2386ce15920f1c1e317dd2c8626b906696030d9c3b64ae781860afa0bac321125a05d2572c1e70332027c87884a709c246dc2454acd94ae2c0453244ed8a0a13b252cc45f14b247d255bcb0b0d6e2ada084c43502112b262cb826f23b12b0e1c7835d090526de07e826a899b138425644ab89c212aa222c4cd08891816325860483a3038c0e8470f80721c3a3ebc0c90fad1bbe23086ee850f19cc143421181be08421dbc465076d02a62ea80a883af13240eb41d1834607423ecc9b70fb12036728880c8faf03343eb47d59ca21f52011c64f00452aae31b829e95430b0c2a24a8589924182037c1e500dd24ae1958325125529d61928fb093fb0c9453f423b847627f2505c32514dd04160f28104851f0a3c87a41bf9cb606fc0af4a078c9a24e24ffcb4508b62d6a4fec26f0425201e403859690bb045c42e49fb83e60582476c32d064a23b24d9c1610202057a403c26f136517ce20e85f282e305c427f4765900e352c3b28e12936f0c141868a0691630cb419588b0936b070c1a449b3847647624bdc0c90b9525863128566870b14441c24959860a28fa4aac5db1ee50be6792812103ca066417c81928fd319143f4494989ae117403585fb0215250e26d84ac91ff188423b48fd861a27fa303c32d0c0d23de26484cf15d123d63ca859091e70d240ee85ca91df03940cc48eb81920afa234c4ef033104fe234813e9157165c45548e983e60d242a1873b0a91235e0a384a290bf19c44c847118e22217a455c5fb068922a6214922c914f077c0ac485b864a252219ec137067a0bd219dc33b10b5003e0078a770986299a09fc65f027d07de06480d303ed20ce322812103ce13842458549106625a40cc48a1861a2a82449d1d90029223e1968d5e911b42ac5c0413182623dda0b5c46502d5221e0ad815f00963c1a442c15b02be047c03d487d89c23f5243bc159142e122243ac5970c8121ce063921890df01540cc486d8c8a117c3204867907a00c2431c30f131121860a682fa90bf2584263896290b704dc17a4857867a035242ac84b090a120c1b885fa909711842cb85fb06e6122a2acc55b0ab1149e29381bd09fd156631d85590bf6121241bc1df02bd164e2c98836907b3684242483786f2419a194c3291f190496090812480fb117c03e44ab83ce12aa411c2c7066e3bc4374481f861a29fa165c2cb11f901f6322807d1f71206e3388b808c0f115c08b860708f120261828872870b11741c2480589a6419a1c2d16b09a6)) (q (ReplayFast.packedGroup 6 0x17a63cd830d159a29cc47f8a628a130b6423f44efa1da23b45e044c397d22d8418684c2801f0c3400742138c6e18d4241821306ce14221c2c673121d02d62ab85e90b5602d41dd84ee830b0dec68b818483ab021c01480cd03aa300218ec0db20750756650837a82db225c2e340f182aa055c87840b78f06328c4b48c44816b1c440b68030813b02741528724813b027426882f9016a12b426d80b7056603c205bc4d1016a02742568b9709b612f4856916505f20e1415881051cf6046c08f81bb0ff60c5c05b87e1030e487c3a18d3e816b134404e82f9101202d20d2c7af0c4e3c9a05ac09d15ba0cac49a409d89a2069436284cd034a134409081e514721c443779191032602744bd85d302da1f040b4818700620c5c2f580b4834b224c18e84d1095a42b48b281ed0e22136c08a816d067206940c380311b42075218ec4d103ca13444bd831d09a222540b6c16d0236064a44ac4d122e61c444bd81870062177c44a8a2f216e2aca4c5c5d3077610741fc497b81fa134247ec597039121ae60a80091ad602fa018d1d5221a09d401845eb900217aa388c11f03091a4e18787108bd7174c4c585c6863b174c7a1886b063a0ce44bd833910d6174c3d885eb0d250c7686f8633063a0adc0b485d31e8621ac2f586930b9516e601785b88fab0aac3d847c18faa1f02222c44515b1134644f830511fa134439288df065a0a9451344d189a228f247ec725104a26dc11688e9144212f447e4a279ebe268a404c6631011286e3229020834b174c0f9867b069218c40d24a11843a3bca1e3ca9714e60f1c8758a82940f153441847d584ea1f524e1c83b013108961598b9a81330f0407682250c760262222cb6b088a2c424dbc2a511a524de7f68ce8803f0c3400f41a7859a0d6a00fc01f034e2a7a490c2390f1523fe3258b34834f007c5f481a691fb0db447f48e5861a29543268a56834f007c5b0830d034e007c4708a968f3b15642ce8595035e378a0d3c30d003e069c3ce84d311fa2a0a3cec79d003e3a8c4a2479d861a069c00f892109e215d2261c4c311fa2992261c79d0986239449b8a7a924312d44908a731b6e07e455249218ce62a2a2e2c36f08f9134e26985c491fb13242ba48f9860a23f20d3c89f003f0c3c0d38989061e007c0d3832d1181007e18781a712be007c470c4d10ae9007e00f8983034f007c0d38b6709a22b545b382b317060c1452288e114d22df2470cf6f0f421a1c35741a791c2007c49081a711f1234e196832b11a5248619684d11225069e152801f11c212f40d384d113be248410e861f1f750f3e10e83ce9243244c19689df043a023c7938bc50ce646648718b4a91f3134456848e191c2069c196832b11a60154490830505aa237c40e833714d20b1c85982ae91c30a942ba8f5f1385069e47c801f0cc62be447c88e111f224645848117034d23e600f88cb11f124de2a68db7022e289a481c5d5111523e649b832d120623e249bcbc10aea2af416c81a68f3b0dbc47f457586d61e7433286190ae924d65e0821d15b9240e1a7890291ab1ddc5e0401f803e1a260f983ea8c9b0db4344401f803e1c921c2c99701e30c3c1828a07126a24e459a8936803f224c32681f309c221f46bc842b083603c44998805070a0d9c15283051346237c50a801f146919361528a11114a232473289b7069e193419688d4936f39944db917094230c146a48a1b1d4628426a4c30514420a941828a1511be268c1b78117043a2d2644c87d0944f18846e040f181e21132449c2b30e4b0c3c513416b805205aa389c21f1b650d6e2af835a8433156c10c413f805a04fa26ac55b09a91ace2ae8d4880d7118403544698ce64192229cb4908d108ee33986b284330b3411d41d5a2ca114a04cc099034b08640ea407f834a01fa383c6430e4919fe33f87128c7b02243d840a989120174449405584e602a402a8deb003200743b68ea50c7a1c1c8574ea581da1bfc1e54e578baa09cc72b892d100234a256ec9df138611144e549b7a3522322426c4db10991a2626786888eff1dfc902469f84d626dc56e869e8fb7457c22f87da8d3f09ac4db812103ce1384245886f0d3e0662751c4cf06d223fa14fc0c922060a7a04bc09700b9328600b84ef19412b2e04f8aca90df047c4374c07980e1522445d189244e177c445494d861e253274cc6711d313a867b6867123253a6e1868edc9d3313245a14e958bf61db2743c23906b5276633989d89d071eb40188275125a0a02740c671168523fe47f879b0cca186488348ff8e6623fa5dfc4cf1791220e1868bbe908f198c423424391063de41214e7989a239e273dc1ed2349135616484d49c33117426b865f027648a25cbc155172d275e09d815d1c32013c4eb4e7989922cba735c33704ea203417a4e67a1e61ba489f8d7505e9399626788c9865a0cac4644e59886a10c45684e5184ca27ea04ac0dd01290f7e1ef868280ab02a402a81b49c7705840ae81b30285384e1e081cd0766365c20e86ba91ff23fc34244f7931a25bc4af84f712f1384626b90b88257155c095498b877603524c2ca6115520ec4544428f80a60a3a4adc9851316256a690cd2122223632503c64b140d262e4b5897509ee262a562c9d1011e2b125b6cb4116da12fc58a4def8e2226044bb84bf12d937b62cb8344989b0b0c1fe4bb19762) (ReplayFast.packedGroup 6 0x3c15682af0cca1e6c399834f061e0f1a233c6630146139c596823f03aa16e47d38f13194d09be187895a817f08fc00782af01461a4c33287a10d0e0794301842b08ce05cc87887110aca02fc08d826f0f7d119e18784f6878f22f44ba885d12d50d3e15786930cca1e84343800f0bfa0d3c2f084471dfd0d3e15786930cca1e6c399830f117625cc42e89668147210c322800f0146414c51c40a38b1a08fc00782ad003e176c59880a3061e264a051c2af0bb639e4332879b0f421d8c34385fd0c06177c215834f107e17841b38eff08021bb48ea85fb014600521a7c30f131908fe152800e824f1ce45e740f18cba13840358559120208fc42a400f801e228a061c6650f36198c33f857305aa162a052c3810935003e154800f047a2b84007865d047a0b2c0ea80a50186079c8aa8ae501e21c443ca8b031e423cd471140f181860294572837501e2088403b8aca81e3003c05280c322aa197411e82cb03aa1e5447a8b03084e0cf43fc40c3814a003c11e865d054e030c19e8a27136d030e4258897069d0296007865d047a0b2c0ea8663018603c42ed80a520a2049c1dbc4e70e0e3bba093c65d035e24c409285830ef903c6061800f03aa17a432e823d059606bc578812112623fb4078880704cd03c632286950fda1f7a061c00f0cba08f416581d50cc63a6c06185db01e2139c383812720a20eda093c2671ce201dc09382d91b950ede11e865d03aa088434a879516060b1c83640f192aa030e00788971269003e451800f018604ec26d8d8701e2079c8aa82ef841a119c28c80d481e3003c06184b510860e141e380f10c920bbc7b7879b0ec60eda177cbbf227103c61c288ed1ae2133c5f840c391460aa400780c301e2251c572864c81e3003c061915503ce05dc0ea827904922b9427882ef0bb602948788711032a046c1e3849f01e247f445987bf02d2313224fc1e70e2209248aa81771d6a348445982590f7e0cf462642ef801e030c57284f1110628bc486879b0ec620fc17740c39106003c0ea80c3128e1324332879b0e6615bc2c78383093e25141b6872e893f1384035849e8b1f0c344a6456f803e0d6610a88928187220c00781d504f2092406183d50bb60d64042808b1bce30041fe84e106ce10ac26184c91b1a19941ef881489870c3441543598186220c1ac84f1121a1e6c3b183b7078f0db450043b7907e23b4275435986b20e4e110880886b3075400784e100d60e3c45587ad0472087c35a82670bde05ac1b383590992075c88f88a086b335548d987630f0e207c5af85fc82d7120c46b848a8187003c00f821f0442130c270816b0052030c06686ad07261134583416b803e0854441800f09c2165c6f688ab090604741b387bf06b215a43b3875f0f4219940768e9917d21eba007c66311c60924007856f1e4a075413c816b07aa02944238eef18fa2f5407883df17750a0e3198eee82d7003c2b78f25108e05ac41d828282d7003c2b78f25108e04ec32f82a705060edc2c791b102d645b2141c2830cca1e6c3b183c7070a0b54342456f8cc6238c375856e8bd70db462d456f8bd615bc00788430cbe0a9c0d580d523820e145f4886a8bd7003c42188468adf003c421801f042a211c1418724836f36bc26b8e19036e2bea007c00f114513be277801e801f0aa400743c7a1da0bbe52e82ef1ae1003e1e38681001e220c332879b0f421a1c2f585db014a15bc3138b232181189e1868626878f1a04007890d0f361ccc1e346818fc2048432288831d3619943cd87990ec6076c8c986711ac246cc1b38561091211541698680912719943cd876321da162c52e47e18c8a3bbc3f0480980ee2022277c21509dd1936326894483ab075444982ad1145224e0ea86630b59089e0138017044d21ae5f88a0089fb0e2406a41d585520752222c563107e189423b8ab48507192422241d583aa04ec33185a3047a205a0eac2a50552198c14188ff0bb625540ea84f11126079c878811b0e2202942d1865d047a1e5419e897b10d613f4626489392aa099405283d5049209e42738eef17a60f7c5dc4283854a23fc449865d047a0a0c57284f1121a1e6c3b18733067a28bc2b48563236618941538a27061a0b6423d8a6c85070a0c2f4ce9b0bd22432517c36b11c90a0e33188930b3a3a6c11e865d11fe048457881e3145e1c545138807121a3dcc3cd828b05261d8c0cc80a9038a0d9c2b485632366187c18687b305aa297c1418aa6900f08f457886450cba0b2c03b82c7100e2f5a38ac121026e1c5417a4a2f842a087c110801506ce15a43b387a11219078e09081e2944f17543e28801025523fe15288ff1126197411e834f0bb6379c19e897b136f13c4486879b136e301475049b7a3522f224bdc5db025617b43fc490f870a1a121a7c4f1003e0854472834f121d24d6278889511ca0d3e1a78bc8914f04dc45343c7861a0f1a487c4f1178123fe4498955112d212e375821989c201ac11e865d059619142ac8695058e08644258640912f1bac00f8221043e08f432e82cb0c8a1a542cb900a912b007c10a8e9b1781224e33182a90b452026051812306e601721b8c37123aa0efc60947e19d36007c10a88830e4b19943cd876309dd15be1868a9314de15bc53f46278f421a1c3cd876314d629bc591883e83eb3db45e082d903e917ae441800f0cca))) (q (q (ReplayFast.packedGroup 6 0x364476d83d715bd014e0908221043e00541bc85970c8a402a00bcfcb004e3c94322800f002e147c6a080530552168c0ed83dd0bde3b5a029c8291e4a078c09086450cba08f44038715144e19ec145829301520664163831b06ce07141988e21152a2a045308aa9021a2a22013c0271472014c05080b100560342050c12100a61bbc0138a3901421eb400782b31f963c9448b851f1a82034409980b5036d014e0138a39039e014c0b941cf804e048451c800f05663f2c79282b10156259400d801d1d2a147c6a08a69036f168c73982d91b9906a65a98ad7167a10bc1434027804e191429041298a3e35042d1821d1ce5041e2e990ab078205b2061c9dd13821abc4fa4027801e030c013810713f2138c384887106ce2a6c4ec913913dd041e09090c309c627e2061c1211e4a08540618c8f020e35044148d9d1e4e3ca439f861b0c4a15341b38931091612f4051809e820f048449b876c818724dc38440a39dda04a424c8b46804f003c01388c7002e20a44638c8f0f221d9c41a821d21da030c04fc36b15ad009e7e58f25002e147c6a08829106a08741b38e730146168a00bcf2508be041a007c09f001e021c374400f801e027c0d48017004e08a48aa801f1b4e2b9a0d4c1b7013e20bc065915f15e206a43cd81d5098e073a0ead15f0196199432581cf9c32130a0d4c00f04d6243a05bc21d106a14c40d240b5847a1f2a04fc0b50d12027a05ac0b5016e06a41878d38835b08740d241a9801e02d40d488d311a902d605a80b7119502d604f8343016e06a404f800f14d2234c15780b503ea272a05bc00f035a02dc73c41ad801e06a405b88d3016a277c4e98b87178219c410a89f31436007a0d4c9e3013d05ce48a8a3881a3048437781e50e22034411c90f31cd603f205ac32b1ebd027e33188e3001e027c05b81ad04d606a425a81f9070a1e44186876702e6133c05a41b7861a003c4238172835b027c0d4813b09b607e46c381e705dd06a604f800f016e211c1868173953623645e0416b8592248205bc0b710860bc44a440b79e4a197c269801f00fa06da04fc09f09e224347f58a00816b35c492189a6813f02d4362809e816b02dc4a380b5001e1324135830d0c522f0205bc249001e02d404f866302e6138442a823901e2168c0ba821504060c34371806b071e198c2d18883001e0b7c3328e911d2e1e6c80187631f3615a4345836702d602da0bac26700f301e415f40f189c2215411c82c9005619140788559022a1f2c09b8d75058605d41018263035205840f881ad1e7506a627081450a9105d62c3823905921974743829f057d05ce74d8173110619943cd87630cc6168c00780b504d60c340e7890f001e02d41358645058e0d7c10e89b1135226b41c18c6b170d05ce74d800f016a09ac04f865d047a0b2c08a830d1ebe198c4d489ad135619cc5c34125847a19743228489091618fc776814f057e03a407b80c9015210041fd8aab0b76271208ac64508be045480585870bf50456322845f03520b1c5eb40b5813e003c33181210dde04544198e9b024a088c4a3864b02e618a440e894f016a163c2d4838f070639a20b9c8331d36251c188892b1782192c33287a30eba1e6c3a388330cc6110c2eb812102e60d9c498876d08aa13b43e14173925613aa092c09f022a20cc74d8121001e049444186650f361d8c18681cf1d36220c332879b0ec6198c10e89b10a9a20fc5808172824b0484377865d047a16740d78bc70596156c09241159146027c00780111d36003c08a88830cca1e6c3b18175039f2f048768a7482eb0454007809f00220484331830d02ea0d9c2b0876d02e7087416989b1135226b411d89aa822b003c04f8173042a0c345438bc08023048427081e7094e12ac42a848b0c7601e40cc8011022a09d482d41ad900244320bac09f001e08540b988830cca1e6c3b1883f061a08744d8417382421bbc32e80a3047a0dcc16580d10f2a1eb474381148233167444d409f813e003c27888e5153615d204fc09f001e02fc00f80bf09c224dc241848b21c618fc23085fb040605d205fc1e7024223bc255409f813e3a6c05f888306b2003c00f8645039d02fe74d800f0cba02fc10a822300fa16740d6869f178102fe322800f0cc6007c06189470cfe02fc1b581d721be233a061c1210b3a08f41338b97116902fe331844311c219fa051c23d0cba02fa04fc00f013e3a6c0518119128e192c06141198cba08f408c80bf02e612040ea886f029a1c1417a41d58c8a402c1bc41738242425c0b0870510f1046609080e5172e066484b814b1dd902fe0908931091618fc4308905057d028e1358894813f003c4418e9b0cca1e6c3b184ef02420afc7878904801f003c344800f068602fc11f81d5001e05cc0518663013e1a4c273826f0bb60462137c66309ce1a4c1ba8eb5061e095a08ccc7d0cf5027e0f291530c8a046451c812103c6027c14484d50b2e005443b8f1706f22f5c2c282eb0eb105ce007834302e5074e826807b009e10020b9c1d50cc605cc0e983b7003d0946383867a848709441ef41d3847e05cc34981d50cc616e42738fa71e26328a0b9c0bf12aa007a05fcd4d001d028e051823f001e0cdc12140a3814608fc0ea800f055a198c2738467069e079405f82ab04de22140b990f1028e264c89f81d2869f028c3318b2d047e) (ReplayFast.packedGroup 6 0x4400b8ddf09c22b9426985a310ca014c091811d016e00bc10f8fed1186009a05bc59709060d9c3df80b7105244e456b83ef171102de34e81710a261fe2029c4e1068a466c245846110520d9c1e8837900a6371403b8dcb073e329200bc4e10ab2005c0918172802f0a9c6ef8ae510ca13842ac823d068a466c24588b50c7e21e4414836720c6395c19885b702c22aa40e28e208023005400780bf09c2215400882391bbe03c42d1817502d6005c12f81150b46138422f80f5016e438c2fa83dd1daa34b469340f189c221540b580f0817f003c00a80bf1bbe005c64785a3024a04fe414809e824b048c270864521c61a741638379126e144c797817505e609643cf815e817f005c091811d0f2a07e427080bf022b1dfc15f40bf8c8a117c80587da802f13848cd916b068a00446ef801710aa03c42d1823902ea128c1018d75068a18fc31d8d3b1e75005e1a2846109c2122c1bc80771e1e0582008c011017d005600a82b3002a0a9400b40c38b463b3a00bc0c3001e092416f801506820c4c37b8723002e04fc08a870114d217bc1ee884307aa044438086450b46049427482c706be3b242058ecb077a0ee42fd823906761fea09fc0c3002a005c00781150e0204445348843016e04964698124822b005c0618123015e0054380800f04920b7c1a083130df61a44534824908922dc42d18d8b0d06346c19b8147045d030e00a82b3002a0a9400780150e0204fc12482df06820c4c37b8723002e030c1ea86ef0216463c53485a30bde0f741c78ec9022a13a43b6840b06ce434c1f080a8827f00541598015054a0054380800f0186042c12482df06820c4c37d8691002e04fc2d181ad0a3e35046e682d91ce606bc12f8d24835f1a0c7df8d8e835b174c22f90ab078221cc78a86ba827f042c2e9865d047a0cec09585ed0ff5030e00a82a5002a1c0400b8449001e2dc40618a69027e168c6a0851f1d9d030e0078b71089229a42d180c305ae371a013c1230bf61eb411c8de8802b00544aa8026835311841b84027802a0aa40078015004e06a40d687010bde11242d183dd16e23b4a0d6c11d02461b646988578835300540138123023a1e540b9c65d0c8a0b1c3898874804f005415480268253087c11c8ac8822b147c6a140d7843e1ad2013c01512aa009a029c2d91e51009e00a8017001e014c01387010bde112443285a307ba463c6e78ed30f223b6c3b38b8905b243b2029c015002e003c32e823d02660b2c43280d710521e443438053022a04a40b9848882531914110807720a6017208ac00f0266005c43283670b6e2b6c3d986af171d014e06b865d047a0b2c0fc80150baa155c09585ed022a04a4029817388c21a5456440538c8a014a094c5d5003a088403b805d07960a242e64115847a19740fc80150baa04ac2f6855701ae472c07640d7801e04cc00b8865002a1db41b380270b6e2e4a013c64503b5005601386c5002902c685581cd01ae398443981bd0dbd009e00a800f002e009c421826b016204540888701024b20a40d28215025227e208ac00f002e00540588027108609ac377811509c6122c242885506ce0dcc23181730b6e049479441739d0621fa092c2390c7e08541ad80b4822b147c13588291a82168c05487911b9a0d9c3b3848b097a0b64876891b16d20ca455140b18e0202c205ac21d13e502c601380b5016e0444135918f034a08546b780b0816f1b642e98e12816b117c421826b21861bbc24484e3071e0d9c2d180a918d602865678b8c804f19140fc80270b3a06bc05080b70dde12242f18bc6804f197411e82cb022a04cc1358027022220a40d689f8804f04cc32e823d059604540fc8d41105209ac1998817004e04cc0fc80b5024904ce271887081a311242d1809f16e231da00ac701002901f62db8f29227208744f44015802e003c00a807d1fbe028406880a3124e2dd44fc8ae3042a0d2a068c26b013f02a4099809e81430474091864503f216743ca81af014101f600a800f002e09ac03e80c301a204fe0b5845d09ae384409f89d681a309ac41480d102671e443b380a921da08741b589c081a306a45b440c38eda0d9c49b91990152028e49389f9079e2b8a03ec26b0c8a07e42ce81af00fa350405b8215126e028a05bc65d047a0b2c13380770f2a02868058bc680fb197411e82cb0b3a191403e826700ee0ae447a4015802e003c13580150222028405b88290f221a1c0d680c2816f168c0918449016224dc114807d21c600bc9018d5e8163210c2d1826b016202a41b390e302aa0afc064839106c1028608e8123014219141638bd708c219ec74185dc802b112400b800f04d6005410a8937151a38443b6851f1a8220a43c88767016e168c2b48ecf1b1e43b41ed8ad6816f09ac3b68e111a8202d610a80a38eda20a43d787411c2212242458455097a29e40514015802e003c13580150b4602c43c880a90d0e0d9c708876d0252030a058c755185502a641a913913d9005600780170cba08f4165826b0c8a02844148333102e06ac33d85dd050209d4013801481431974322845f1ee617742ab8053858e190200ac48b002a053c44840278f221d9c32283670ac6152c1748481016e27e200bc027054a009c4aa8027002e087c11085970242005478b87dd21aa19140078053055211242d181db07ba17bc14a8ed31d96)) (q (ReplayFast.packedGroup 6 0x1a2405482a9002a377c09480a90022003c58e8119054e04242ed82c704e6423c49686b310ae0b0c1dd840f1fc102a609482c7002a377c008800f024a04ec26d84b52166361c414833110ae19dc054820d0e160db40e28a71064e2722092cddf0249046645b8118825304a432e823d035600540fc8ddf0022003c58e813712f604268c7836d021104de00a8ddf001e004445b8b1d0212187c3108b4715c6370416c8bf2825300540fc8ddf002204960078b1d06da1b1c05f89f8824713040b941198b460dd462e81099e521ebc16c875f0e6a2d6a04cc54d013102de22b84c1108101e62188fcc802b004400a8079016e035e7b1865901a30b1c19b818b07d502de534800f016e0ab422383430b4617bc1ee84e7165a3b5205bca69001e0d0c1598b2d016e0cac4f6809f13a101e603c82b30029027e1b680d080f300541a18015054a003c0088079013e035c0b5836d026d035e05b864316222c6c4e5827b20422c5a05bc4e7165a168c58c8aed161e048c06b409f94d2005203cc00f004e3d8c25e807906da027c41f87690ebe1ce423b86210f5d027e0078027230a0db409b813e80f3005c0078027230a11241ba8079013e02dc89c407988920dd44e38b0d016e20d2013c44906ea139c0134015801e01e400a88c70552323a05fc21d01e901e60078015118e2dd403c80bf06da045205fc00f002a02fc46381f9171902fe05f836d00f102fe00a82a9017d03462a68500817f004400a8079118e003c05f80d116ea045409440d18cba08f408c40bf965a463c078407980220054463812480bb0c9455840158022017400a836d017d005603c8f5d0029026610e8f26802b026402e801500220344084836d15fe2bbc21a8b1100460a1c57b89c3162d042602e836d00222c6a068c05d06da004402e809915fe1c5c06889c7043a10d46ce91a68047008c08440d19396087406890ec81af2cb42738afd15da2c3c1c18435194e3b0c7848ecc8133039c03cc05d0022003c1b68b1c80bb01747ae80790022017400a809901ce035a04cc6430a4223c203cc05d1eba005402e807901ce05c409b85b7032244e433984b9163e026459541919652061e2608f4117e205d639b861f1c2905ce22b864f0c5505c67ae813702d704fc25c8b2e827f2ca44ed821d17e504de09387af0e6a1e443b385630c4a2f3a05acf210b060ffa03cc05d002a004403c80b5026e2bfc21a85b702d604ec26e8b11021e44e458b85df1ae604fc0e6416b886a2c44577883f098a0b4476c413f8aba1a8209bcb0d0a9a158c3b387910b6e19cc589809915e502d658d80b515fd034621a84a8816b1cac4e5407981ce0176008800f00f2017405a80d1064a2a52094c7f7109e03d6239861f0c4220b42b340798022003c07a812516ea049c2658078824b003c58e40f581ea0054008800f024a2dd400881270f221d9c5f781f91659049e30f8621085a2f3a092c23d15fa10d42cd89c9024a0a0c3c5412595fa2bb41438af50b6e026458a412387060f447614115899603c441f8621024e1da207ac00f172903c642482d908e502d61928a7080bb0c9455640158022005c00a40238ea6008a00ac05d0022005405a80e71eba035e05f80d70972034459740d781a20c9454740d1886a46ac8d340bf864a29ca05aca0b1eba27f416a8bf2802b0174008801501ce3d742248375013e02dc05a8f28816f396462940b58f5e1cd43c886870e521d9c89c85b70ac6152c31280b51412175405b82d908f902de4458ab4816b158c312854b08ee11144818b0a813f11241ba809f18a61b945b9409f8f221ebc3b38735107e2cec7a08b0c812f43048d3405d8022003c45b837508922dc402e85a31d6501760078011047a017457084e680f31e443d787670e6a20fc85f8b0e802b003c008801500ba01e454d80d104b619b203cc05d15c2005c54d80790cda2cb463f80a880f33d8c2d1405d88920dd40fc8871004f22dc5968b711d5d00560088015047a003c01384dd191e0342013c4e723da139c32c8643047a12f412e801715360b1c104802680a7397472f839d1835009e2248375176244e43c88bf10ece1f444e3401580222b8427391ed0022139c00a814f09463ba45a840158022139c33382cb0b3e190c013826b0f72355c13082c705f621840a4801706ea0174104844917620dd4794801522720d6c0c381c9119a11b47738006804f01e4008802715c247b427340278022098457084e70cce167c47580270c7618fc251887910c2052415f80c901d203f48f58a9d03220c5c2e7402780222b8427383750c860b2c16380fd05f6072415f8149012d005e1b6836b1579005655b85b70169004600a868900221b1400882a9002a00442708645001e134c00b8239047a027c02986370c7e117c2308597041217ec03b88a7016e009a029c00f002a004404f801709c2378c12c80530fd602de21f8782813f096c00b4053826e20da013c529240a035200bc4d3002e009c270845f094604dc0a287aa804f009c41984e11bbe219415a833d01aa36d409f402789c219743ce40179bbe20cc43284e1068a466c2458461105224dc1bc807704ce167404f4011802a003c00880170726138403587ad10aa035c0b58239043e377c10c85ef07ba168c1c78ec91daa099c0948345004e051c1098e0f09262d0200bc00f002a) (q (ReplayFast.packedGroup 6 0x1a2134c8211775094e5da87b719f908e612d8c8c833b05dc7c486c901c606340ce8c951936327412d9081054232320cecf890d961a5c07180931bfe0f5c13e831719dd037e0bb824901be32ec6588cb3195e020c0718cb904c2096c6558cad03f60a8482a856d04561b4c36b86fd0d2e1b3c0c680b3190e10bc77c40df82ee092406f8253073a08e401c870f1fce0844346819d085e1a5c6e88093031a351a129c2491c1237ec703826104b637746f2870f03f61b4482a423f874e0e7c74e423d9a1e33ea11cc39d1bb60984700422f9fce00e473642299f121b34347870f1cd107d620d81f5215a1afa0fac1c30e7645940fa40c590a60312110d1730ff5087e3a180850189086e0c68c96841b0794212820c84331284109d0410209083e0f2808b084208364da87fa8413244421a8a4f013a29020fcc4e90a3d07d604380cd0eea113a0f8c223185207be3de8987042e27920f5c4e5230219bc32a85a683c7139425641e199ba40141d3839b19b1075e00281d5813a227a0e7c08501160ff20e6cd41013a352a0e4c005113d06f61189069100506de00287d8835f153c775820f0e9106b67908d6507a20fe20d5c303147506962bd912282d72a145c840818102461a09dc6bd092104a667a839b19ed04964c4813b12dd044e81c80d9210e1b4a073c41d0be9035e3cb859881a310a4353400581ce001409480d701ce0014089865d01a1035e07380050252039c06b8005022647b415685a68227218c5c240e781ce035c152816a81cf00140738f5d1709039e00280e7118e2a4407382ad01ad039e06b80050356039c09281a5000a1124596802709ce044c32586650f361ccc584916715a9044e1ba8b2715d207ac56040e7824a06940738005022504960028701024a2a420d5c2a51bbe2a420d2c005024a2a4422580d6824b0a9406bc005024a48c434480d6832303bc50b414da1ee39dc1c7835d09f1049606b8ddf0249044e59b8b8316122b5435c8b7c81af05340028863029a035c00282b32461035e06b80051705035e06b830f0225035e06b800516ca044c06b8005086a09242fc85ad0446279410b832b18564332089c113000a2d9a089c0051312044c0a6816b800a48c20a6c0d7024b00145c241138686035c0028a69166e13142fc85a30226279c273832b18fe2e1c5c24113886a279c195812516fa19142fc85a307062e145c38c6b058e0d7a06bc00501ae044c094d22b153d044e7ae8112822b107c2c04113800a035c3808b67118e196432180050226039c5c18005135e10d408a90cf153e2cdc5be8b09058e0e0c6bd82090f1e318c48c850308921f2440d4113800a231c5c18005086a044a092cb37050e2d3a08ac4cb15d5044e05689af219902b63398b4e81474134039c155033101162188b628023246408b8b08801f1efc1fe40058022001447186890022001447189e3008a0014008800f055a061c3de8073068643cc0a68269142227e2039c1870f7a088c87986c507d609a47b980ad247e17440518ef313e1011603989e3008a01ce002801111c50116039800f000a0114092801106860cdc2238113022a086c8a58f27247e189448f8b6d111e2c5208ac8bf022a25b46f7918312ed01ce0078005008a01cc092c447231d01ce0028011001e01cc8a581a51e5204441b3876d066e044e733865d104501ce0028011001e086c4ca404580220aec094800502d60494007800500e60d0400887bd05be01140c84073922e20a2022cd9d02ee06943c88f271e52011437385510aa615340898b950f0e1b7413f8603050a1fcc1d1869900e6094a089c3130fc61f944b686f7022619f20c8c005001e27e20b5c129001e00140c380110f7a0d0c879814d04d205aa0c3c32d11a105ae3de8ef313f105363118b75168e2c7449384bf0c0d04a600882bb001e004400287bd044643cc0a681290be228e20a6cd770cba16942f783dd1ce904a609485a514362dc42248e6c82530b1c32e855710da208a08ac32d122e22fa002cddf022a004438081291eae3d7400282ad029a05ac1b6830b151e29dc36d91c91af905ae4bf84b912e105360a68962800b061c0b5800502523d747ab830b15060db41858d7d0e6e1d9c36d8aa4830f05ac0028701035905ae09482ad0229001638081291eae3d7432c8f5b097a064400882df06da430438d873f0ede25e44c684570706193c24b854d1db20eac24d84130ae2142c21b82a1000904ee4bc80b7132104a67ae87010022035c094813b043605aa09dc85b12c625c41b68186825306ac0d7813b099604a20d7c1ab035b0c2c53941ab80220644265895306da0c94093c12701e10646008896e8317086c5f940d181a23d8a0b8c127228d05361858a6682770c2c557412986da46ac21a871b1f9e0eb208ac12902761c040c58f5d1eae19647ad84bd002206440b8830b029a29cc1b68bf314f60cac08a4191925604dc4b7418b80220aea0b5c16b02e30c2c5338bf314ed05ae4b18bf312e105364d38bf3135104fe6cd8448827700443bb412982520faa09bc36d01e904a60088f63029a04dc1a38f57025104de00881ee8263244c08b8afe82531964321813105e90496007832b13f1046637890ec821307841a440a98ba603241dd843b0d75017622d8468802b0dac29186b680231bac00a8689001e00546ef805d002a) (ReplayFast.packedGroup 6 0xa2c0df81111eb618d431b8415058a0a1c0ce848515fe041e58d8b090046153458b823b020e2bda0cec287051606741578afe833b044414f8f63218e10547ad8637037e19bc24383d11e2e067471d814b04ba098c1c182d91ca60b946ed42af9612005455e42ab957200545824287853e044414342a78222176214fc28b037e3d6c0888637090a0a56181896e8517044408b828b0cde431c485815b82b616840d0428b822e06fc337828b0b420c0c0d088c0851704440ad847109720042143ce510cdd06868638f6303ca455c61380ef0341084e181899282f741340bd41bf9eb6044431b8415218e3d8c5168a49037e29142428a2104261b0450a41bf9eb604447b18637037e237c08b8485144106fe088815b9eb618e433790c71ec6455c0f281bf02b6067413280ef21f6006436a82bd0a1e44ac190419d9ec606741a44285996a347c24a8d0c81972a1473c81c91af221f411680cb22be3fda141c2a513c1016e02d8fb88503345c0ac427f971a001404e81b684df267404e89a0804b00ac0128855202d09ae01791d504ed01e61b580788103019404042698c9636aa129c00508090946002846e825304a4451404d8bda0132125c00517cd08fe0028f5484731074454423389b208be2728ddf0a92150c4998f07110e00640e08142845712e457f422984520014910893a84530014181830b140508863c485fc843f2b14484421b97760866634839918b5085e7238e43073233420e1c1c31341084e6be91c90d6d083e44f89850afe18441d88a4a841b001430842098fea24a410e893c83ff1ddc4c4821713cd07d633488e283870874521406b80d6219a0c4c8010311044e089877a8357001420341a1a18e01ec00c804b033b3fec0ad41618356260209dc5270a3d04be5f5867a8253001404e89968227001404e40e38606001452940bd87ca3c0c05e84491fda0dd478b91c521c1037e8228800818b17bc7718d288183164c118408399f208fc094406991ba045c50f404382760d8a006c00511f24574515400385660ac40f2800522e60834006826504b60d2410f8003126626cc0b08f5d023e34ac2d14003856207941a4821f03860acc0fa800522e60834006826504b609840018219008639147248ccb1c6238a46ea80e105420b944284043801a09940f282a50692070c002821902b2048415982b103ea45cc106821f1042000c3d2825b04c205dc021839d1bae39347158e3505ca0dd401c856d07aa044c77b8d668087003413281e50692070c002821902b204848b987fb08060acc15881f5041a087c41080030f4a083c12d826102ee09246698ccd19863314654837506a207ec82a82a10ada0f54369824b0cf61c8c34b8cbd07ee0ed464483170b620cd477c400d85660ac40f281f5000645cc106800d1c8e392c5ed839b19a2393c12c8f13029e05540218e371c5a37646d883cd1c79003615881e5043e0d22001c2b303ca083c001826504b200348b98069085240d406287f10ff6196c85686370e9a147a034c2b3056207940fa800304ca003415280690e32020c0728a3906e9020e001826505660ac40f281f500d212b40418c750a41020e159800d095a03041cd80828183038c290408385660ac40f281f504ca096400680c11e26020c38c84ad0cde0a9463e80050cf608241fb82e50332051c70540c19d123a3c1cd8e90810739c4736839b1cd101a60f280030692010e15982b103ca07d403b8265001a3c4c152820f064601a412c8083172e05540cc814f02c6140c12491eb062e030433d8c6917d631bc5fe8c291872310c64183510ada03ec02181fe818319e41fb85d3019e15dc27080c11d9234f476940c19b2a2d3c0cb80c0810707947ca808302aa064a041c1e502b61c6408d812111663cac1ba8357095a06541fb9099096e0942034d15703860882001c003001b45cc1064003a2ae070c15982b103ca07d400291730ff61d0c001821304323c9428b8783025a208429083748007455c0e1800522e61fec20182b10e860acc0f281f5041e05dc15282490682056406f819f001a0b9c0018039006a00ec7ed82e500d2020c09782291f023a22097c26104b6394a071c82118d1020e6c28c611dee3a9a034c39d00d23e041308e8e80d30e74124822f04b63952006c34103ca083c15982b103ea455c00291730e86070c3fd840302b2037c0cf8121023e046c7e1815f054a09240068d1d1a1634545db808300d2336c0718ce504b60d844598c851e5646140d084e70a563bdc0ca8317192e344467840e3833e07ec150856d045640bc06d821b198101a61308d1a801b0d040f2820f05660ac40fa9157000a45cc3a181c30ff6100c0ac80df033e3f0c0bb824901c63e2436686c91f4a3f14034819d001a08e412a825b19bd0036172812f1f160e0c0068232847333541308cea833b344c6848cd921020a847c08ce280d30d040bb81e5041e0acc15881f522ae00148b9874303861fec201815901be067c7c486c901c604847e182a500d2344c684908105420a746718ced04b63b8c8f48361009a0dd2034c34102ee079410782b3056207d48ab91730e86070c3fd840302b2037c0cf8f890d9a3e9436480e3023e3f0c0348239033a456a11cc003007e3e2c64d82e5047101a61598269072a0a9415880ab04a6020c386867b07ee10e4683825b0542))))) (q (q (q (ReplayFast.packedGroup 6 0x60e09481ee80b301640af8a310c86191492388e31522099c3da8fa70bd501f61d18c5a80b3057c30a8a1d04c2182c24686430c8a09145c6807d174e306483a8c2d006e15b41d18bd9183e307402c8f3480fb190c0c182451462057c30a8a1d0c161ffc0e1807d05321fac19f908312a231241708c3680fb190c6478b8d091a18bc31686450cf212f403e90f9094a43748d885c7167208cc3d48b1d17e220c422c8b4e80fb190c6478b8d0c5e19e415582b9053a0e8c1ce85c7173201f454842b9986a31e42b68c6085572ea45d9856d17790a7632283a3073a312c01b83551a2e2f82122c64303ae2a420c1c18302bf091415980050c66057a122c00504890a6680a8a0c852b1f542ab86fe850f2964498423d8112022c82d423b859a1792119c54d0aaa2dfa117c30504dd084e4528f6c80b70a6414e8e3880af1914791805b00ae121a009c62f08e90006000801283173fec0ac40e3849204a40718213060600147ae820b148a28840c58a2c84270c0c1858005141d082e2718014841339bc16c8dc883ff07fc4be8005060628d20ffcb4f04122d748c28b5503fe08245ae80151eba138c59284b915ed082600288c483ff2a2c00291c683c304a449f41a1858a0bb20ceca9106da491a0bdc59d0b420acc0db415f9dc6369209bc33902d2064c0ca87cf225a0c7a000c137061a00020adc5d30776262c2e34137826e0014000809d060a206209bc001000a0c14407412587d203aa091c0051dc5041e2728014800322b40008ff482030d4c1bf40ff855a0a942d6405380a6306c1d18d3681330cac04c40b78c0a2d1a058c9d1013a273a025c45f1fed008e7178d5d07b238ca00ad0c7002a008c0588213168a012c05b84c1098a2bfc143817a816f008c00a80b1058a012c09b8f5b0c6a18dc20a90c7016e03fc87b819d15fe041c15540ff802a008c025866f016e2c1409b838301620b1407f8f5b0c6a18dc20a8ea905fa041c57f826502f502de09b80b1058a03fc05b8015020102de2a6836d18ae048a058c01500463d8c528404b81fe435a00ac66f002a16844c480151ec60c0c52240159eb618dc07f822f0cde04dc31a90c71ec602dc1568015016236a43b48739060628b46be804a81630c0c4d1401582b61684162854d12f2260c00a823b12be02c44be40b79eb618dc07f866f0b42431c05b8483024902de7b18f5b0c6e03fc8638303149a28b405b804a81ff19bc20a90c701fe168483183d116f6088c7fa860f03fe078207fc0ff0203008c5c140ff80463d8c07f8a51055a04020adc5a1128104067b190c70cde03fc2d09063082a0f4411182090c2a078207fc3670cde0c0c07f85a1034219bc2d08b7b116204dc32190df10be44e207fc2c5026e15341b3802302b63d6c32386390c6e431c08085670ed61bd416e832d01fe1d82080c0230606264c10e82a513ed03fe49289ff095a03fa011c66f0046418c1198101058a008c1b3813702b6431c11e81e502be1314485832d166e153408c821d1c2e274c1058e8082bf04040af823d03ca056c09b82c50606244c4c1832d16ce046410e82a513bd08f68638f63184d08ce8638f630466309c119815f0202008c1b38137218e071411e8303130625e421a840d0a1a14da11ec1dd026e10548638f630c8600940a1823d04b619ba11ec3d106ce17e433d82b5052a08f215ac3f108910a561728dfd196a0e0c2b6839d021e2cda012c0251e2d08ce3379063004508ae17282471d0905ee8638f63033a07cc499415f804619bc8638f63033a07cc83189328203431c7b18a2d00460d9c09b8a450a9a158c3b48721020228f4262840c82033d8c41288e8804704dc7ad8637218e3d8c0118a2d148a12e4025c4831441008e7ad863700960b1409b815b0c6a10548638f6300462cdc2a6848315de132c1b688e70ac5008e2fc8435098a0e0c01181011d760e3c1c8829f005a034c745814305ca380a080c383098a14ac6b2813d08923aa456384831d82041c282836d111a2d3a025cf631eb604dc18181010c6e431c241815f009612b41438979052a2304260817a8097012c1438f7e82bf2cbc1158b66820317e409b815b082a19bc8638f63046604041c78391005a034c0a1815d056a057a080c2b905860b1c15d82e10ada33cc7fd81011b721aa46e142c784b6169a161c2c30576096c12242c385ca15b46fe8caf074a37c215dcc9f19c20e941cf8e7c8467105433790c7034a365c096841d0466114215cc2b905763b1475b83991a450aee15d8ead073e341a15dc397074a344a15cc38f1aca0e4414f802d01a6339c0a182e51bf238341d08e08856b079486b86a2853f0e3c0178246850f099433741379eb618dc119829f082a431c15a828706562cfc5be8b6b043a131409b848316210ad620a898d1ec610541818a48853f0a7c1b3815b082a3d8c15c82b516f90ae620a832b13dd0ad615a87d113dd0ad615a821d13dd0ad63b586f505ba0b14524429f854a0a7a157c32d0b6d0a9e0f28c26853f19bc20a8b7b0b4d08be33785a1218e07cc117428b94920c0c4c64287854a27ba119c19d218e3d8c0f989330cde0994119419d83e6105433790c71ec6151c7c78c2682f707cc8bf89fb21f605ea0adc2a7033a044420a866f02b606fe48e811716210676863819d05163d6c0888637090a2bba0cec29f1aa2) (ReplayFast.packedGroup 6 0x31d45ea904d046a2eec502807c80cf09e4033406384f2018c042806784be019a042c063010a01643218645015216b42d480bb04f2018c80880590c86191409481ef184a238c4748b2c8177139c317862d0c8600144718e8d11f645f415b80d10c7902a613c806300cf04a40914063810a09e4033808d00c6035c63480bb06ce02a206bd01100b219e405a8f011e421e5c6b2802f1e9a16ac13b40a980b2190c33c825b0c2a168c06b8f4d016a0ffc2df882080c7019c04680590c86191433c806318ea31a405a837518b60e8c45b83a11776007c5cb8c7c80c7019c04680590c86191433c825b04ca02a42008063176e2ebc1d083db116e2ee4106801f0197139c001830880c7016431786430c8a19e4318803d10d23c840d285c704ee00bc1c790290716167427c80c9057e23ec00284e700c631ea054c08d2022016432186450cf20dd41ea80b507fa2ecc6308c1f18660d5406c83a7000a3e4c68b837b18ca1a2c3468be10036139c7cd86970e5a09dc5ac85bd181a02a43c68c4680cf092404686450cf20e04033807101b20e641ce80bb046a3144610825b06ea30d41fe8f9306aa1a2c1bd8f9b003635a409c40bba02203dc06f80bb18b5019e0338381011a016432186450cf2032c119803f01ea2eec05d825918b630e41cb834d03f6000663e84e702aa14e429f814f025e320460b8bfd034603ec24a800081eb03dc80880df8c2a0afc410800904020ce48be40cb8702191433c800f04ca2edc1ca8baf06ea0ff41aa8d1706f62e8400d803704ee0e0c2e1817b1041003e322867918ea2eec1ca8c5b06ea405c459804f001d02ee07b90110c5e191433c837511660f9413b85c701be02b600480bb04021ec4084408580b219e4046864502c20dd405a81cd010a0644056839d019609f4614825f1841032e621825f187d02b65d5827d174d02160468161015a190c5c280ad010a0d9c321918f1069021633c864506ea0d9c31786430b9a0f044148835010902b600280590cf219141ba82790c5e489406585c90d6617341e084231a2e114c26888f7015a084a065c00500b21914912837506ce18cc33c80cb113e0754159823f0cca1e6c3d087330d0e180c215843507fa03d41aa88fb09ea0c820b0c08d00b219e40b08197016a07d40e6419784f2016431786430c8a19e445b81d7039a3c842e680cb000a0754912881b032e3db20fac161011a19e41cc81d7080208cc13e8c4303ea2eaa119cc29174e07d6132825e83af0e5c1cc82790c86191445b801f03ae09f46128b97174d075e6208b971755073660f827d1879058660e827d187504e661a82b923ae31e207fc12314620b0207ac64515fe3cfc59340df81a603243178679001207d2031c6430399016607f813901ea099412d80df20220164246862f0c5a18c4069838901a2018c25d8037174104e6119817f202203d415887b081ff05fc80880f502720acc06f8005091a191433c80ff11962eec0eb8c7d0d7e055401b812e81ff190c3228085163a0db407a80df00b219145dd8c5b04b201dc2e0837a81eb037c07186430252092c4c3836d01ea2eec0c88c5a81eb05fc11983470496190c0718129130e0db432280ff04be24bc0f78ffd065628cc07a40df81be092c32180e30252261c1b6817f04660d1c002848d0c8a09141c08267006e3ff40b08a3308fe1cdc3b3871f0fa20ea449784351462264a133c059048a0e1c1c480df0496190c0718129130e0db4119817f068e01c4808864501ee097c82e828118b5091606f8233202205fc02c862f048a097c39d909d109a080212fc64318b1091606f824b0c86038c094898706da05fc038848d006e08d407f892f03de0cac5a440df84664044002817f00b21234317862d0c66191433c863105660a94158813906721e4c1c481d704b6208403180d101be108c01b84bb01fa1aec1ba8d32846740440bf834903ba03cc02c84fd02fe18b41a480e3000a0164317864309e61f1c21e85991042096c07f89cd025224bc4c78881130d07c609481ef1841074e33c81d283af0164317862d0cf20e243fe8595213a17cc2f3823482ff190c129416d8c8616d20afc1e702831a8c68b40d78c8a19e407b8063019a379c22640638c5e18b400480d680b3016432185a300c5048e32181f08113190c2f783dd1905018e0448b9d0c86018c5c6825302460a94321809913f104e626d88e88247038c32189948113018c042c6431709018e3218063000a09fc4ac40638c5e016403186791a5202142df8c83024630e42b690dd18d1021602c862f0cf2018c316863102da0ecc2e380e7084e40ac258814f0469018e02c85ef1906190c031808504fe2dda042c08507862de2042c64304fd018e03185e102262e0a031c1d717010166518814100b2022404285351852310c5ea827d101501660a0862d027201640bf806302bd05fe3f580638fae05fc81540598272050402c80ef0c5a18c403187eb04661f5c35241f58fce171a031c059029e04e40a0805901de18b4318903100c612c43eb815f8b9607d20a0c0590c86050209cc0590c8604e40a0c2650b5104e602c80ef146204e47f280d30f6223ca09cc2b3048a057c02c814104be28c43218139185230e45fe82e5038505063168633028105fe3cb842702fd08ce252879720610166518864300b20acc11185a91852)) (q (ReplayFast.packedGroup 6 0x190c422400f8026002402c8643224616a46348bbb209a003c30680e68027002402c86430026007c2d48bbb190603bc03d801b003a093c1c78c3918d215b40948b8c803f002400f825b006d007e00980590c5e19e400f8265007a3c8430b85c70092022201ec01f04ca004c000864318d2320c61c856d036e09fc141401f8092004c00480590c8619e45c6801f035a0aaa009c0090002016431686430cf215ac01e80470492098412d82650b3a004c5de8ba717523c840fd91d7176a1b4c370826d1756012400f80b5140a0a241fc826b1e01012600280010c86227c152822e808f00f400480590c5a190c33c825f0b5a28c4111804902560344111864301de064482681d3008d012601e86430b5a28c4024804f800a179a024c2230012035a01ec0090c5e18b42c8843d007a01245dd401f8012190c322801e809303bc03d801d02f900f6004803784b22eea00fc375116e2eba004c009009e0a940bf40098012016433c8f21003e02d450283f91e02023402787b50091007e027824900b20024790862f0c86191433c8375006e098412d81a50fde171c00f8c4f000a014c2b585a3029a0894107401f8c8a0dd400480370fde00f402c804f04c2190c1d188b718e2007c00280cb113d014e6288c1d1862317c0708abe806f19141ba8009006e368c02940378c8a0dd402d804f00b2002479080010c8619e451882b30c2e16ac01b81c9191e27244e8918f0939013e00480590c5e18b402780f704be3c046b28419005e018c226860d0b22001412040638c8a01643218009009e47c412f805b18fa139c07b8f2108820af40048059009e3c0412f86431e4219148f8805b18fa139c2208679016a17c431785cd005e10646b280f7202218b409480ff000a1f4c1208c150b21013e02c80091e4219e402780d90169013e027864506ea014e03e8c74809f01640048f210c86191433c85ad0b5228c42d58223015202d41ba8047806e060c5e14037800201643218645137227044de89bf04d226ea004c00100b2190c3228009006e011c6308869074e0dd46348c6507aa16b427385f91462182c295822318da307c05d840900720252023c037001200043218645073a0e6463a8c510b5a0dd451883d5044602ec1218c20806f002412f80e3006d002600090110c86092401b826104b6013c60f8c3300a618542d188210ad600241008f4d03be0f5460683df0e1e011c5e6868b05123e6c0fe8c3c80a7092401b8261009e307c12d8c33000a00e400080590c8a19e4630886901c20dd480b807507aa1a2c1ef86ab1f362f342de82d906ee311c5f0840f1ff61a8c0c68bf9204e300a027c249006e096c130800100b2190c3228679073a0e7c1cc80531842314461a8c7100720dd480b800509ce0f541ef852b009e0ddc207806502862fec172806305ee054c0f38a9117c61344034406397f601c43228c0f02b2018c14d40658a56001403886450336077c6078545104e048c031c1770d45014e1cc839f073a092401b82610002404432186450c2a20842ef80091e9a0f541ef8047054a2a440d592471ab6180201bc0710002191410c837507aa08d41f983df17a9000602c862f0c5a191413c80010f6a088c7898fa704c20954480838f0435000613c805900c6019c12480370002011c7808f2123e2359400e856b00922e7c5d38baf176a03ac1ea8bbb04b606945d48bbd04d6475c5d580b90da5012602c80471e0200748f880f70492190c32280530092016c63e84e70a7214fc5ea8c81182e029c53e81a302ee35bc1a08fe680b70e9462d404980b235942b58f01003a106407b867904b618540d287ef185e09ac05a80a702ee14ac07b82492022016c6b790ad03da1fec82e81bb0091016e07b821106820afa029c03b00723072024cc0b1812016c5f6902f17fd011e00080f72022037c5ea896904350006132825900a600045ea80490249000602c86430c8a19e46148bd5187231a4637896900ca07ec1a88c5b072e011c000405384b2099407b901100b218bc31684191aca02b42c8403780ce00dc029826518e9014e01b806300ce013c13c80f5176e31841cf8c7518e2096c029403780c6019c0278279006e03d411a806704f2018c027803701ea096c07d80538c8a016432184e7097a019c13c8063009e03d4074800502122b4c05390bd0032014c09188fb043a2a42091c53b13a90426033827900c6013c07a80e900b218bc31686430c8a0c24281800320de491c548800d0b32115c1b6881304fd03ee07480590c8619140969017217a001471d82a7031e1524499852d113903d607480590cf23c8450283f901561ee400e8051071e40a402c86430c8a0c24273823110b2167415f403780b219e47db80e5006e3c8406cca0507f100de12c82650c5e18b42ca8c6904ca016432186450cf20e6c63e84e702aa0c240978003006e02161c181b6809f0164322867917a202145e58375016a0ff45e68355073a0dec0278b9e810b0e8c5ea8265173d019e03182790c861914033808501b203bc831904d03a62f2c5e888b70742007c5cb8bd281b309e403180670176035e32180d183062e9a05dc0590c8a19e40548bd1073a0e8c5e68bcb016a0dd2054c64303e2190c1ce83a3074e02a40c18c1e815303a402c86430c8a19e47908a0507f2315405587b909ce00748148308810b) (ReplayFast.packedGroup 6 0x18c159814f026e0ac41a489150ff6469418b8199078a351408885df00cd020601b80d71e4a016402e80fd000a45cc0f282b30682026c0bb81350f82157c13a833901b20df400187fb0806049422481231c823ac47498d81034609f406d81cb1cbe1b247c080811cfd03668b987c106f60ac43d8815b0155018e0b780630476093409a40d780ba00dc07e805300b2049405640cd819a150a068c1b70a81033660381cc816f035c21a80d8815b16b42248183044639b204dc05d0119019e09580cb0bfa1e1c3998b330161018e0ce81bb0385017601b817b00b202ec05a814f0196018c02e809b01a2019c07f80ad03363c940e1812b075e0c943c040ad80ba026c03380ff009203440318059017602d405c80ad0386072421080f90a0e0c7c1468194815b053c22a8089016212fc1928e1c81370174031805901f607a404d80ad0112009a056c1e9038607240b38421032a1ec4144831e8137066c05681c880bb018c02c80bb013a032c05a814f0ce6026c048854f0762033406886e901660b1402e8f25016204ac22c878124821c9c3af873505b6386a02ec1d3017202dc02e40cd81760ec40a7867301760c9491b87810e8a04ac7708f250171026e03180cd04e60c7c0cb825280c7016406680fb02d205bc03182730aae17540c486ff0b9a026c3a881b50ff216e2031c16f02c6016405d80b5029e024407a8f2500c503d605d80b1025606ba066c10301ea05bc097814f07aa05ec065809d022a024408980cd021e0ebc0eb812a81eb03d4048817b022b053c02c80bb0baa04bc2a680b501961abc3c387630ac63dcc09540f581ea040e02c80ba81eb0ec40bd80cc80c7018c05c40cd8b5e053c097854d0196027408985b2815b06a40d58524813b032c21980b4812b040c7c8404b81a603240668114807b00f4009809d007a07cc8be82b10672012c07d8aa0807b05b40978095054a053c094867500790256152814f0a9a001401b816b029a02b404a80f5037105ae1528047058a046608c8109843a023204ec12f029e011c0c190ed0ed61bd40718183013a0cac16e82c50321012e08380fb0f6206dc28b810701f608b408381090096000c05480b102d6223a07ac0ad011e03d2025c67301f606dc0d687fa808f041c023804b00b7045c0544047808e02c2027c1a51099012e025884d000a04445ab81ed0096151401f804907ea0394082404b8006044402581db16ad012e088804b03da064c3048f53097a016c272814e809707b40278544808f35e4088916b10fa0d14023804a83b70124074829305790766654839d1ba9075e04481c283ab022424241d3816a141405c41af88b206ba0e6c4e90a51072627d81fe838713fc0ff41c1878207fa0ddc3c903fd06de28981fe835b14540ff41ab8a3607fa0d4c51d03fd069628881fe82df05bc0ff419d88d607fa0cdc46503fd065e3e28294832300140f0418f8aba06a209bc1d9026d0436014810c83131f140c440f781c603da0c2c18506e906361498048830f001470f4031847a00c20bfcf4b05ba05f610e814e82f70ab4129416d81c6037a0b0c45d09ae47ea086c02f1291018e048836b021a07fc22f816f050d00de01b8062829f00dc5c240b7806e02da0a6c037038504e601b821e825f00dc5c640a1806e0282095c0371575009e01b8026825300dc0c34125806e2dc2091c037116d046e01b86c6822700dc1ee4109806e0bfa07fc037231d03ee01b88ae81ef00dc18940f5806e284a075c0371245037e01b899481b300dc4fa40d7806e2772068c0371561032e01b8b94817700dc57140b9806e2d1a05ac03716e902ce01b8a52816300dc58e40ad806e2682054c037124d027601b892e812b00dc46e4091806e2e4a046c03713f1022622f81fe810b0c540ff4037800a00da03ec4f903fd01e68fa81fe807f13341528013007e038c12b403f899a004c1ba82a503c607b4295827902ee0d0415685ad1c8602cc02486cb0d2e0a4c6c180db012200fc01a8e631e263412031cb8501c6018c12984ad099a250c0098067054a12f44ae898f12da252c4bb4063970a01f425e805b04a62e1400280e3007a018c3de895d00f2264a01ec063007901f625682528003000447e406980020f9a033c00103b501960008d3480c700042bb405b8002162202cc0010a41014e00090de809f00043094049800219ea01bc0370391011e6bc81c109c245fa01ec001056612b485689430562000c5cb88fb1cf6041418b811f023619ec69785dc806f02745a6401f8002410a009c0011ddd003e1b789610b890036089874a8013038c4c940018026190c000800904b62112004c0010012013c5dd40018026000402c8643001e007c891803718d2001400682a501620e0c13f89e0801b01643218085001900de00986430c16168a00fc00f00260024000901100b2190c322801f04c209942ce8ba71752001401b82a5056209bc17282e1174a2eb481f8cc70e8623ec27340378026177c02c86430c8a06ac5489247001a115c1b684c105b2088423d401f801e004c004901100b218bc31686430c8a16544808bbb1872109c01683531fb2316c00f8037054a067201bc00500122eec077800100b2190c15f826f03ba0b941a48ffb17f9007e002800114620acc44f816c801f002402c862f0c5a003c00f8901177600747bf401f8026))) (q (q (ReplayFast.packedGroup 6 0x249201ac047000600c409840339e7e35fc1b688b8805305e46a787650b7a0b8436b86fb01ed008e10e89eb140e267a010c36d17b9000e0f2803300aa013422480210006088c00082911fe9000e00080211e260154147804d1eba038c002834902ee00c400a8341230a0ac41528261000604140a491a5062e03f42be8d93042e10e468d802900463612014c39d1b16008e01a8044804300cc01182a503b6000400a8023005206640a4803300aa00fc152817701c600c41ba844906820082014c00100460a9405180148047000402a8015004603940394023800a0004019834900aa01440838f5d00462fd4018837502ee0d040378ffb01c600864c9825700520082011c03300aa0134224834900a200c41ba800100063d740269185049205dc00a8341000a04140a480230072010401d80451822359c715911105aa08748668b82808b3f9c17381a31c0901060028d19192e336c6598ccf0346010406d81cb1bfe1b3413e86f919e203dc77182e519c900e6002804d06820e8c01c87f31912322c64d8c99190e096c2978c8d05ca244201cc6990d361be436780f700723344654825b107100e60e88f89033e32da011c3410042008c6488cd71a06332402081a30a5e37fc18e821d0089008e0118039006a35b2011c0e1073a001403a868d0d221a5c36786fb01ee015c6e98e3f1ac60b9473b829f0046024a02bc2e70ef237da010ccff1c8237d40108e5e80a303a4055801900a200140008f5d03150156000810700b100ce00082ad020e00ca026c1070001012e0008435002a12f41b6809680933d74000403d8fce0152018c20b000100a621a8956804f32bc1718cf4803b3d6c000400f810e018a000c00104a5003638d871d16dd0006000800f0092003404484e110fa07cc24183f100c900360078001002613840f9805722f900060188027025201ac000800f0026053c00680b50172032c046821d098a10d44408d9d01221d5c026853303a600a2006c14f004e01ac05d808d013a02a410e808f06d641ca000c00d055a02340a78001012219c404c812e801b00f40008113004e02440b6812f029e0a943388129247e003413d80b70bfd0006000800f00260e3c02585d30ba200f42d18449024a0072025cf73001d00a60098089038204ec0e08054803b028475f40018092003c00080670aba1384009818f005211841b2816d003a04bc2e885d5056a04942d189151b163afc51c805a8053003c00990f70722359402a804b03a6174403b4001801e1184241800f005208b4002800f029e0d9c230909700ce157400e802d005200bc09780130cc20004076883f0ece01b40e18055063204ec2148d4480db04a4339879080cf003c23083550e9e019c00983bf037607e40e9806d055a01de09280c280db0d54007846112621d3c0338013077e06ec0fc81d31cee007409780af00d6049475e805b1b1101ae159816c80cf0efc00784490ba23dca02dc38302710156044807c801f00c4002808d00b602c405982c5001e02e408d805480b7009c05440579ff2033202ac17d0c0d014e79f83071db1013e22a807c8063094c07182a501bd007e0098a72801f009c002801301660b1400f814f017602c4094810900a60dbc16e88990de61ce4007401f803e032c0028253011a013c02a8030809f0154339804f011a02d433880910c4219cc0948013016202a4408843508f245e439b85030e52021405d836907c50156009805380b602c2018c031025205fc3d74031858a02ca009c66b04a600c415284d708ba121400985b9044e19ac01882ad0b5a135c792814f0bf6081c10282030bee3c4c0de836706fe014c2ed80910b92039c06040318cd6004c10a814f08ba01dc26b80570cb604bc2a68f270d62019a009c0f5002610ac43e803080a701b42db40318cd6014c0098125085600c42ed81cf1e4a053c590810b129202d41b380ad086a024415780ea806303d40298013085619ac0a7887d016e2c841b3883501fe19ac02984d7002610ac22e8125164204342e990b5107a00940e786d9006201aa029c6c500a5004e02a80131642022e1f8804880ab004c02a844900a719ac0bd814f011601dc0a785b700a6024202ac0f5100a1ab4116401380aa004c04d40ad8bb62cc413886d9052e0fb42e6409b80aa1b1402a866b02162c841b3814f00ee16dc04885d3039e1b644a484d7004a117441e810d0063174c00282cf0062069c3f480c480ab2c8479280550cd601b619680a880ab03d443e83670cd6026c02a806d0b4605ec06b406d81b2058202ac66b1e4a0d9c0a785b70122140c05686731e52385c89c8625025e01b41d785ab00aa433400640ad8d5a3c9433581a9035601542e587fb015903d6335825281b3040408540d7829e04bc89c81091845026e335845d1cda135c0858b211d9a04041b38ebf073e346c0a383d3029e04bc2a68c7705aa385a045c36b017502060d88f9080ef009c09440678c46046202ec05d19260e9c6c2405d87360e7c64b4037806e38941d38cbe806f0e6c1cf8cc0804f094c01b8059004e00dc02e803380a603f2013c03700ba001401982f9004d018e04581c28067035c1248037000a0d040bb8f250566079402c806300320074019811f00ee05640c281250892048c43d8e411d621f3467f40638102017401b80fd01ae3c9402c917303ca) (ReplayFast.packedGroup 6 0x120c004836d021e018c2f0807d03822d0a047cb3f08560d9c1f88001021e0ecc2f08b42811b01ac5f280710c6e3e1c26080070116120a043c4c1000d018e3398b3f010a018c89c408580a60c04512402f80a60c04514401b805e0e3400d407b860228b2030c05b00c20e3c01686a31c75006e4598077003604b403d812d04ca1c62019c5ef072a0e840198ec481030204068407781de0014063805b01e6396a03ac505004501ce1808a22809b01441b683690099000605e800080e346040004003800647da037c00303ed01b6259800080d73544000406990e20002033c0030f09019600187ba80c7000c5f440619ec6000202dd0c700010166272800080af137400040558cde0002029c003150501460018a72809b000c52d404b80060cfa023c003153101160018a0e807b000c557403b80062a7a01cc4e30001007e00f8301000200a401c801f000a001c00984e302660c94516801514920e0c6318ebb098a008c5229181227218dc8534039803e0c0402384c10072115c01d85f9003e038c0028045007900e60009185008e13040028a4900722912023c005145a000401d801f064a136426e8023099631cc866403b81c6001401d8047009224e2023c001000a00ec02380490b420aa4512899906da31dc41a40478002001401d8f5d145100ee002803b14a20aa4260801f064a001452289a306da02fa022c93d06da0c940b84041800a0c0451f403986da014a00fc0030002008400f84dd00722a0a010c001000619544448250803f000420a8003003e31cc5528a9f00422a0c1c18ebb07a20054757836d14e50086001801314e60db401082d701e1007e000800300821954438918104521314265801f1505010600080030082004c26c8a730996008a020c0410006000454184c114e61314002839f0706124c54791811e661c0c31b84af090a054465940418002000c54184c114e60054002803f09be1c0c2578dfb141e000c00282e30d863a7201fc4c5004500f6000800303d608a201cc001000612f42718a73153e0db479f87370e3e3b6401ac003154900ce6cc8d588063034c064841b007900a600182508047000c0c3401580260f44561400da4260002005c4d900010026001800114e6001426c9136800f000c002877280070004018804d000e07140018aff002a12f400484350a6e432c3ad4009806200fc58d8003800200547ae804d097a000c004802300160da41b68b6715aa112c0064023809a2cbc0258b3680173cfc0058736801301340048b6b00962df2005c71f0ece20fc76c843516cd000e0008015000e054c0ab81c5007e3d7400280330492002400184bd007224945288b8b17062d1419682c50ca20db42a6818108ae0bb4315919d043a0f7c5d140078002001c005836d06d2010401982a51eba0036018800300222cdc56a90eb0e72279c0b28001148e206a005c00700660a94018800b13962c24000800900622c4413d8017148e2c5a005c031007e2c6a003c03f0062001c58d80010062001c7ae8aef0002010421a8007006200cc15280031192002400a84bd16223b640068b08800f0004020803f1eba000c0038925000610d448580010012000c00a84bd00a62472003c001000e00cc1528005002a12f477e82ed0e6a188c162832f1345001e000804100660a9401f8f5d0012000c00a84bd000e233428487370ece1c7c0058383075210d4492400b907e241a003c001002a12f477e87370e3e1cc408b804100660a9401f80050012011401a86190c3a191c3348007086a008c5c1400780020854020803f1eba00cc0268015097a0eb403880610052001c6e98df5038e1c3c09e84490d162b1c12d820100d237dc6f08df91be60a840054007800200fc7ae8005009a00540a490fb1b76001c22483f51fe900a60008033054a3d74002800300620d0480b8a1902b20ac412d90fb1ff642f40144045808a000400a84bd1dfa1cdc38f876700823d7400483a900a200043998757002a12f424a8532808b010401982a5007e10d44fb821d170500d60008015097a3bf4398873d008200fc7ae80310012000c0228047006a10d40ac86a3071e076429787a71689011e0008015097a3bf439b871f0ece1ce401982a51eba00c40048003075a0ea4038804702b22cfc351883f1a2e273c5fb8164808b000400a84bd1dfa1cdc38f876700660a947ae8009029201141d4804700a32cfc41f8b36808f00241c189ef043a2df2022c001002a12f477e87310e7a045c020803f1eba002421a8b45008e115c0524041800201340188aff1eba002400a84bd008100fe1598032806b000400a81551eba00cc01a803f05660112023c04707062e2a023cd9f0a5e36b2022c033054a01140238367170600040028003002a12f401889f714a22c6c492821d0341011e0228b8300622c6c1b68dbe808b0004018804d0012005425e843515fe01065b58b67013e2cba01fc265006500d60198035086a0acc01c403380023d74071897901c600c44b7803f01c6000c01980010e621cf439b877108ae00ec32982df01c6002400a84bd05160e0c24d82e517be262201fc00101c600fa01dc0e3000a2502019c001002a12f40194009800246147ab80090002461401880e300760104025896e808300040719185007f041c4c1403b8002461407189888073000c0188b1b022e)) (q (ReplayFast.packedGroup 5 0x2c0038011009a005c4d2401186d210bc57f400f86ce033c1fc4007801601ac003800d804610d452883010079001e00680010016002403581c5003e14f420b8007004614dc3ab87331f7a013c23b400d8012021c02480628017003402a800b0002000c0698011028600ac00c802d10190036004815f02a2007431c86370002034c034806b03ce0184096853d082e01f404a801a80130014004800d0c6e121424181510049002600280090002000c00a800f0026015401381d502ba07e412e80631a02123c4cd4027824201ba012c00100120574069800d0c720094090801b01023e44018401b8002034c0334015800a003c034801300da2922007c069002a004c00084030192003c00d842b074e009c00280630006002401f800d03ce08e431b8485090620f401281510102020c6578d13006e0a8c03f80dd00ba0634053402780aa003c00d83a700d2005400082df0006002432b825d004d006e007805500d20054009800100d6007c29e801b05be000c004865704ba091c01383a500c6010c01f82e308763fb46f8401b800a01ac5288001003e00c43398005005e0112007c069002a0004069806b18ce0014004801b001e0114528802f864a4332007c05500d2005400280010012003c090801184ca0572007c42b000a034c004801b1bfa000c74f840300de01c411c86371d8a0d141518151023a343404080e100fe389a000c06b000a0004004801103be01c46c386370906003c00981cd245a022c208401180aa01a40008015002600bc002806b17ca141c00f80111d82010403a8b4500a610d40394041811201e484b807700c90046004801500260e74031828502a2098c0ea8075041100260098d5280030124017800500d201ac1c88009008200442158be50a7a079c0ef80710c6e018c00383830036011c1b68ea90752000438d8ed100f9011e6338457111e236a00dcdfd05c6012c74f4011808201ac0348005005e00241c8801b00da37f4115806b00d201540028041003e00bc0048391008e079c132801080db0e0c031404794a210d457f8a23013e28da020c02f00d22cfc020800706da3cfc39b87350ece00d41928236802305740a0812c80130e440a581450366050c012812d17ca079c0048dbd00c63aa41c181be80130024003836d00220e0c020c041008d00460088dc2805f001401781b300d90026042836d001101b603d848d098200fc0368006805f0014017807b091a1304003803f03be01c46c3922d0c6e0734007c00f01a901ee03180130016008c265800680c701ec029402f800a01a4035842b17ca14f47c3800b03ce01c431b8635011a2cfc0178085011e) (q (ReplayFast.packedGroup 3 0x2e01184bd0072015c0058aee8013000401c8009000212f40068a45013e2882006c301000d002e1b681268013001c01083011491001e000800700ae014a003c021000212f4022803500760b142a6803900a2115c1b6847702ea05ca001c059000300a4002805b0002099402a40018006007c000806b000e04f472d4007800224cc2a1400380d610ac0008549000a0032000c005000201a4035800706ce000c2f780e71316004400f4003800e0d9c000800b00de000c0358009082e112471180fd0892105c06485d30b8e475409f855f00bd00260038001001601bc004806900d6007c008800f21ba0eec01940118012) (ReplayFast.packedGroup 0 0xa001c1928003000200240058057166d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31831 : (runProg 6 (evenMask 217) (s31831,get4 s31831 0) p31831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h36 h46 h52 h54 h63 h64 h76 h87 h88 h93 h94 h100 h110 h114 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31831 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4242,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z5435,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1976 u110 110),Z6247,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R Z2903 u24 24) u52 52) u64 64),(R Z7276 u52 52),(R (R (R Z2903 u24 24) u52 52) u64 64),(R (R (R Z2903 u24 24) u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4659,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1100 u24 24) u54 54),Z5623,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2164,(R Z6702 u52 52),Z2164,Z2164⟩,⟨Z3323,Z7608,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z415 65),Z5019,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R u26 Z1395 26) 28),(R Z5774 u114 114),(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,⟨(R Z2347 u125 125),Z6859,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3610⟩,⟨⟨(R Z675 u46 46),Z5176,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1765,(R (R (R Z5859 u63 63) u114 114) u127 127),Z1765,Z1765⟩,⟨Z2648,Z7011,Z2648,Z2648⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4362,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,(R (R Z5472 u63 63) u127 127),Z902,Z902⟩,⟨(R u71 Z2018 71),Z6382,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2943 57),Z7337,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z291,Z4714,Z291,Z291⟩,⟨(R u7 Z1148 7),Z5643,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2222,Z6740,Z2222,Z2222⟩,⟨Z3382,Z7779,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5053 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5792,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2449,(R Z6879 u52 52),Z2449,Z2449⟩,Z3658⟩,⟨⟨(R u7 Z713 7),Z5220,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1829 36),Z5958,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2710,Z7064,Z2710,Z2710⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4539,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u87 87),(R Z5496 u114 114),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2070,Z6478,Z2070,Z2070⟩,⟨(R (R u121 Z2964 121) u125 125),Z7463,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4920 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u88 (R Z1233 u87 87) 88),(R Z5719 u114 114),(R u88 (R Z1233 u87 87) 88),(R u88 (R Z1233 u87 87) 88)⟩,⟨(R u36 Z2244 36),Z6774,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3454,Z7827,Z3454,Z3454⟩⟩,⟨⟨Z538,(R (R Z5101 u63 63) u127 127),Z538,Z538⟩,⟨Z1606,Z5812,Z1606,Z1606⟩,⟨(R (R Z2501 u110 110) u128 128),Z6898,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3719⟩,⟨⟨(R u71 Z749 71),Z5266,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1905,Z6034,Z1905,Z1905⟩,⟨Z2758,Z7153,Z2758,Z2758⟩,Z4086⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4599 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u88 Z1009 88),Z5606,(R u88 Z1009 88),(R u88 Z1009 88)⟩,⟨(R u121 Z2117 121),Z6634,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3069 u127 127),Z7543,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4980,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1346 28),(R (R Z5751 u63 63) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u76 Z2281 76),Z6810,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3519⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5148,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u65 Z1703 65),(R Z5839 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2570,Z6937,Z2570,Z2570⟩,Z3775⟩,⟨⟨Z794,(R Z5298 u114 114),Z794,Z794⟩,⟨(R (R Z1949 u46 46) u54 54),Z6142,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2826,Z7219,Z2826,Z2826⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4251 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z5439,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1987 7),Z6298,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2910,Z7286,Z2910,Z2910⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4679 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u88 Z1105 88),Z5630,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z2187 u110 110),Z6716,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3337,(R Z7616 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z428 65),Z5027,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1401 28),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2405,Z6863,Z2405,Z2405⟩,Z3616⟩,⟨⟨Z679,(R (R (R Z5182 u63 63) u114 114) u127 127),Z679,Z679⟩,⟨Z1808,Z5866,Z1808,Z1808⟩,⟨Z2656,Z7028,Z2656,Z2656⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4434,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z5478,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u71 Z2023 71),(R Z6394 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),Z7404,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z295,(R (R Z4726 u63 63) u127 127),Z295,Z295⟩,⟨(R u88 Z1221 88),Z5648,(R u88 Z1221 88),(R u88 Z1221 88)⟩,⟨Z2232,Z6749,Z2232,Z2232⟩,⟨Z3388,Z7799,Z3388,Z3388⟩⟩,⟨⟨Z493,Z5058,Z493,Z493⟩,⟨(R u62 Z1516 62),Z5797,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2453 u127 127),Z6884,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3675⟩,⟨⟨(R u7 Z720 7),Z5238,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5978,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R Z2716 u100 100) u114 114),Z7073,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4562,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,(R (R Z5502 u63 63) u127 127),Z970,Z970⟩,⟨(R Z2077 u100 100),Z6586,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3020 57),Z7473,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4927,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),Z5728,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2250 36),Z6785,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3469,(R Z7832 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z576 76),Z5120,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5819,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6918,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3737⟩,⟨⟨Z774,Z5275,Z774,Z774⟩,⟨Z1914,Z6066,Z1914,Z1914⟩,⟨(R Z2767 u125 125),Z7167,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4111⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4610,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R Z5611 u114 114),Z1023,Z1023⟩,⟨(R u121 Z2125 121),(R Z6646 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7550 u52 52),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4984,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1379,(R Z5755 u114 114),Z1379,Z1379⟩,⟨Z2295,Z6815,Z2295,Z2295⟩,Z3533⟩,⟨⟨(R u93 Z628 93),Z5153,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u36 Z1723 36),Z5845,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6942,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3782⟩,⟨⟨Z798,Z5303,Z798,Z798⟩,⟨Z1954,Z6159,Z1954,Z1954⟩,⟨Z2852,Z7224,Z2852,Z2852⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4330,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z5458 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),Z6331,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u88 Z2917 88),Z7293,(R u88 Z2917 88),(R u88 Z2917 88)⟩⟩,⟨⟨Z268,(R Z4688 u114 114),Z268,Z268⟩,⟨(R u88 Z1115 88),Z5634,(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2196,Z6723,Z2196,Z2196⟩,⟨Z3355,(R Z7628 u52 52),Z3355,Z3355⟩⟩,⟨⟨Z440,Z5040,Z440,Z440⟩,⟨(R u28 Z1412 28),(R (R Z5782 u63 63) u127 127),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2428,(R Z6867 u52 52),Z2428,Z2428⟩,Z3644⟩,⟨⟨(R Z699 u94 94),(R (R Z5189 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1816 u100 100),(R (R Z5870 u63 63) u127 127),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2661,(R Z7036 u52 52),Z2661,Z2661⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4446 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z940,Z5484,Z940,Z940⟩,⟨(R u36 Z2042 36),Z6418,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2952 121),Z7416,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4904,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u88 Z1225 88),(R (R Z5652 u63 63) u127 127),(R u88 Z1225 88),(R u88 Z1225 88)⟩,⟨Z2236,Z6758,Z2236,Z2236⟩,⟨Z3427,Z7809,Z3427,Z3427⟩⟩,⟨⟨Z519,(R (R Z5072 u63 63) u127 127),Z519,Z519⟩,⟨Z1553,(R Z5802 u114 114),Z1553,Z1553⟩,⟨Z2472,Z6888,Z2472,Z2472⟩,Z3707⟩,⟨⟨(R u71 Z733 71),Z5242,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1879,Z5999,Z1879,Z1879⟩,⟨Z2735,(R Z7080 u52 52),Z2735,Z2735⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4570,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z984 28),(R (R Z5507 u63 63) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2081 u100 100),Z6610,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3033 57),Z7493,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4935,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 (R u26 Z1289 26) 28),(R (R Z5737 u63 63) u127 127),(R u28 (R u26 Z1289 26) 28),(R u28 (R u26 Z1289 26) 28)⟩,⟨(R u36 Z2259 36),(R Z6791 u52 52),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3498,Z7847,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z583 76),Z5125,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u1 Z1672 1),Z5828,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2515 57),Z6924,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3756⟩,⟨⟨Z782,Z5283,Z782,Z782⟩,⟨Z1922,Z6082,Z1922,Z1922⟩,⟨(R u126 Z2800 126),Z7181,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4130⟩⟩,⟨⟨⟨Z141,(R Z4627 u114 114),Z141,Z141⟩,⟨Z1056,Z5615,Z1056,Z1056⟩,⟨Z2136,Z6674,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7562 u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4988,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1386,Z5764,Z1386,Z1386⟩,⟨(R Z2320 u46 46),Z6824,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3568⟩,⟨⟨(R u93 Z641 93),Z5158,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1743,Z5850,Z1743,Z1743⟩,⟨(R Z2637 u52 52),Z6953,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3789⟩,⟨⟨(R u76 Z802 76),Z5308,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1962,Z6182,Z1962,Z1962⟩,⟨(R Z2874 u87 87),Z7265,(R Z2874 u87 87),(R Z2874 u87 87)⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4347 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z877,Z5466,Z877,Z877⟩,⟨(R u71 Z2010 71),Z6350,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2938 57),Z7299,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z286,Z4698,Z286,Z286⟩,⟨(R u7 Z1141 7),(R Z5638 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,Z6728,Z2212,Z2212⟩,⟨Z3375,Z7769,Z3375,Z3375⟩⟩,⟨⟨(R u26 Z460 26),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u93 Z1490 93),Z5786,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2434,Z6875,Z2434,Z2434⟩,Z3651⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5213,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u36 Z1822 36),Z5927,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2665,Z7055,Z2665,Z2665⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4458,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z945,Z5490,Z945,Z945⟩,⟨Z2054,(R Z6442 u52 52),Z2054,Z2054⟩,⟨(R u121 Z2957 121),Z7422,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4915 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u88 (R Z1229 u87 87) 88),Z5714,(R u88 (R Z1229 u87 87) 88),(R u88 (R Z1229 u87 87) 88)⟩,⟨Z2240,(R Z6762 u52 52),Z2240,Z2240⟩,⟨Z3445,(R Z7817 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z526 76),Z5093,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u93 Z1582 93),Z5807,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2485,Z6894,Z2485,Z2485⟩,Z3713⟩,⟨⟨(R u71 Z742 71),Z5258,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1899,Z6014,Z1899,Z1899⟩,⟨(R Z2744 u54 54),Z7145,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4584,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1002 88),Z5601,(R u88 Z1002 88),(R u88 Z1002 88)⟩,⟨(R u57 Z2089 57),Z6618,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),(R Z7499 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4958,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R (R Z5746 u63 63) u127 127),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2274,Z6799,Z2274,Z2274⟩,Z3505⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5142 u114 114),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u65 Z1695 65),(R (R Z5834 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z6931,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3760⟩,⟨⟨Z787,(R (R Z5291 u63 63) u127 127),Z787,Z787⟩,⟨Z1931,Z6114,Z1931,Z1931⟩,⟨(R u126 Z2813 126),(R Z7200 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4650 u114 114),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1076,(R Z5619 u114 114),Z1076,Z1076⟩,⟨(R (R Z2159 u46 46) u58 58),Z6686,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z7601,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z387,(R (R Z5011 u63 63) u127 127),Z387,Z387⟩,⟨(R Z1390 u92 92),(R Z5768 u114 114),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6852,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3583⟩,⟨⟨Z653,(R (R Z5164 u63 63) u127 127),Z653,Z653⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5854 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2644,Z6976,Z2644,Z2644⟩,Z3806⟩,⟨⟨Z811,(R (R Z5312 u63 63) u127 127),Z811,Z811⟩,⟨(R Z1971 u110 110),Z6206,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2878,Z7271,Z2878,Z2878⟩,(R Z4231 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4243,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z5436,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1977,Z6266,Z1977,Z1977⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),Z7283,(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4662,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u54 54),(R (R Z5624 u63 63) u127 127),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z2183 u110 110),(R Z6710 u52 52),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3326,Z7613,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5020 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 (R u26 Z1396 26) 28),(R Z5775 u114 114),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨Z2401,Z6860,Z2401,Z2401⟩,Z3611⟩,⟨⟨(R Z676 u46 46),(R (R Z5177 u63 63) u127 127),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u36 Z1773 36),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2649,(R Z7014 u52 52),Z2649,Z2649⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4366 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z912 u90 90) u114 114),Z5474,(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨(R u71 Z2019 71),Z6383,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2944 57),Z7338,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z292,(R (R Z4718 u63 63) u127 127),Z292,Z292⟩,⟨(R u7 Z1149 7),Z5645,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2223,Z6741,Z2223,Z2223⟩,⟨Z3384,Z7787,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z481 76),Z5054,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5794,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2450 u127 127),Z6880,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3663⟩,⟨⟨(R u7 Z714 7),(R (R Z5221 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1831 36),Z5959,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7068,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4542,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z966 u87 87),(R Z5497 u114 114),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2071,(R Z6486 u52 52),Z2071,Z2071⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7466 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4922,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,Z5721,Z1235,Z1235⟩,⟨Z2245,Z6779,Z2245,Z2245⟩,⟨Z3455,(R Z7828 u52 52),Z3455,Z3455⟩⟩,⟨⟨Z545,Z5116,Z545,Z545⟩,⟨(R u28 Z1612 28),(R (R Z5813 u63 63) u127 127),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6899 u52 52),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3722⟩,⟨⟨(R u71 Z751 71),(R (R Z5267 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1908,Z6046,Z1908,Z1908⟩,⟨Z2761,Z7154,Z2761,Z2761⟩,Z4094⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4602,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1012,(R (R Z5607 u63 63) u127 127),Z1012,Z1012⟩,⟨(R u121 Z2119 121),Z6635,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R Z7544 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z343 7),Z4981,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1347 28),(R (R Z5752 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u76 Z2284 76),Z6811,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3524⟩,⟨⟨Z599,Z5150,Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z5840 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6938,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3776⟩,⟨⟨(R u76 Z795 76),(R Z5299 u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6150,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2838,Z7220,Z2838,Z2838⟩,Z4181⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4252 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z5440,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1990 7),Z6302,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u88 Z2911 88),(R Z7288 u52 52),(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4682 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u88 Z1106 88),(R (R Z5631 u63 63) u127 127),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z2188 u110 110),Z6717,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3351,Z7623,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5028 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 (R u26 Z1405 26) 28),Z5779,(R u28 (R u26 Z1405 26) 28),(R u28 (R u26 Z1405 26) 28)⟩,⟨Z2408,Z6864,Z2408,Z2408⟩,Z3619⟩,⟨⟨Z680,Z5184,Z680,Z680⟩,⟨(R Z1813 u100 100),(R (R Z5867 u63 63) u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2658,(R Z7029 u52 52),Z2658,Z2658⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4436,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z916 u90 90) u114 114),Z5479,(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z2030,(R Z6395 u52 52),Z2030,Z2030⟩,⟨(R (R u57 Z2948 57) u58 58),Z7406,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z296,(R (R Z4730 u63 63) u127 127),Z296,Z296⟩,⟨(R u88 Z1222 88),(R (R Z5649 u63 63) u127 127),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2233,Z6750,Z2233,Z2233⟩,⟨Z3422,(R Z7801 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R Z514 u12 12),Z5060,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 (R u26 Z1518 26) 62),Z5798,(R u62 (R u26 Z1518 26) 62),(R u62 (R u26 Z1518 26) 62)⟩,⟨Z2454,Z6885,Z2454,Z2454⟩,Z3677⟩,⟨⟨(R u7 Z722 7),Z5239,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5982,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R Z2717 u100 100),Z7074,(R Z2717 u100 100),(R Z2717 u100 100)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4566 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z972 28),Z5504,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z2078 u100 100),Z6602,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3021 57),(R Z7481 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4931 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),Z5730,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2253 36),Z6786,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3470,(R Z7842 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z577 76),(R Z5121 u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1659,(R (R Z5822 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2507,Z6919,Z2507,Z2507⟩,Z3738⟩,⟨⟨(R Z779 u12 12),(R (R Z5276 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1919,Z6070,Z1919,Z1919⟩,⟨(R Z2769 u125 125),(R Z7168 u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4114⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4614,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1044 u29 29),Z5612,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2126 121),(R Z6647 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7557,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4985 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1381,Z5757,Z1381,Z1381⟩,⟨Z2310,(R Z6816 u52 52),Z2310,Z2310⟩,Z3534⟩,⟨⟨Z629,Z5154,Z629,Z629⟩,⟨(R u36 Z1724 36),(R (R Z5846 u63 63) u127 127),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2613,Z6947,Z2613,Z2613⟩,Z3783⟩,⟨⟨Z799,Z5304,Z799,Z799⟩,⟨Z1956,(R Z6162 u52 52),Z1956,Z1956⟩,⟨Z2854,Z7258,Z2854,Z2854⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4334,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,Z5462,Z859,Z859⟩,⟨(R u7 Z1996 7),Z6334,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u88 Z2920 88),Z7294,(R u88 Z2920 88),(R u88 Z2920 88)⟩⟩,⟨⟨Z269,(R (R (R Z4690 u63 63) u114 114) u127 127),Z269,Z269⟩,⟨(R u88 Z1118 88),Z5635,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2198,Z6724,Z2198,Z2198⟩,⟨Z3357,Z7662,Z3357,Z3357⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z5041 u63 63) u127 127),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5783,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2429,Z6868,Z2429,Z2429⟩,Z3645⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5191 u63 63) u127 127),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1817,(R (R Z5871 u63 63) u127 127),Z1817,Z1817⟩,⟨Z2662,Z7040,Z2662,Z2662⟩,Z3837⟩⟩,⟨⟨⟨Z35,Z4450,Z35,Z35⟩,⟨Z941,Z5486,Z941,Z941⟩,⟨Z2044,Z6422,Z2044,Z2044⟩,⟨(R u121 Z2953 121),Z7417,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4906,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u88 Z1226 88),(R Z5711 u114 114),(R u88 Z1226 88),(R u88 Z1226 88)⟩,⟨Z2237,Z6759,Z2237,Z2237⟩,⟨Z3428,(R Z7810 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z522 76),Z5089,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1574 u29 29),(R Z5803 u114 114),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6889,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3708⟩,⟨⟨(R u71 Z736 71),Z5243,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1893,Z6002,Z1893,Z1893⟩,⟨(R Z2740 u54 54),(R Z7093 u52 52),(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4575,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z993 u24 24) u52 52),(R (R Z5508 u63 63) u127 127),(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨(R Z2082 u100 100),Z6611,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3034 57),Z7494,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4936 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 (R u26 Z1290 26) 28),(R Z5741 u114 114),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨Z2269,Z6792,Z2269,Z2269⟩,⟨Z3500,(R Z7848 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5126 u63 63) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1689 65),Z5830,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2516 57),Z6925,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3757⟩,⟨⟨(R Z783 u12 12),(R (R Z5284 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1923,Z6086,Z1923,Z1923⟩,⟨(R u126 Z2806 126),Z7194,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4150⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4635,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u93 Z1058 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2145,Z6675,Z2145,Z2145⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7564 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z4989,(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1387,Z5765,Z1387,Z1387⟩,⟨Z2332,Z6848,Z2332,Z2332⟩,Z3569⟩,⟨⟨(R u93 Z644 93),Z5160,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1756,(R (R Z5851 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2640,Z6955,Z2640,Z2640⟩,Z3801⟩,⟨⟨(R u76 Z803 76),(R (R Z5309 u63 63) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1963,Z6198,Z1963,Z1963⟩,⟨(R (R Z2875 u87 87) u127 127),Z7266,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4350,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z879 26),(R Z5467 u114 114),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u71 Z2012 71),Z6366,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),Z7303,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z287,(R (R Z4706 u63 63) u127 127),Z287,Z287⟩,⟨(R u7 Z1143 7),(R Z5639 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2213,(R Z6729 u52 52),Z2213,Z2213⟩,⟨Z3376,Z7772,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z467 76),Z5049,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5787 u63 63) u127 127),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2438,(R Z6876 u52 52),Z2438,Z2438⟩,Z3653⟩,⟨⟨Z705,Z5215,Z705,Z705⟩,⟨(R u36 Z1823 36),Z5935,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2697,Z7056,Z2697,Z2697⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4462,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z947,Z5492,Z947,Z947⟩,⟨Z2058,Z6462,Z2058,Z2058⟩,⟨(R u121 Z2961 121),Z7428,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4916,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u88 (R Z1230 u87 87) 88),Z5715,(R u88 (R Z1230 u87 87) 88),(R u88 (R Z1230 u87 87) 88)⟩,⟨Z2241,Z6763,Z2241,Z2241⟩,⟨Z3446,Z7823,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z529 76),Z5095,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1585,Z5808,Z1585,Z1585⟩,⟨Z2487,Z6895,Z2487,Z2487⟩,Z3715⟩,⟨⟨(R u71 Z745 71),Z5259,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1900,(R Z6022 u52 52),Z1900,Z1900⟩,⟨Z2749,Z7147,Z2749,Z2749⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4586 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1003 88),(R Z5602 u114 114),(R u88 Z1003 88),(R u88 Z1003 88)⟩,⟨(R u57 Z2095 57),(R Z6622 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3058 121),Z7506,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4960 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u26 Z1305 26),Z5748,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u76 Z2275 76),Z6801,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3506⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5145,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u65 Z1698 65),(R (R Z5836 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z6932,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3761⟩,⟨⟨Z788,Z5293,Z788,Z788⟩,⟨Z1937,Z6118,Z1937,Z1937⟩,⟨(R u126 Z2818 126),Z7208,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4170⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4651 u114 114),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1081,Z5620,Z1081,Z1081⟩,⟨(R Z2160 u58 58),Z6690,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7602,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z5014,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1391 u92 92),Z5770,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6856,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3585⟩,⟨⟨Z654,Z5167,Z654,Z654⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5855 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2645,Z6977,Z2645,Z2645⟩,Z3808⟩,⟨⟨(R u1 Z814 1),Z5432,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1972 u110 110),Z6214,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7273,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4232 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4246,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R Z5437 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1984 7),Z6271,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2905,Z7284,Z2905,Z2905⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4670 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z5626 u114 114),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R Z2185 u110 110),Z6713,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3331,Z7614,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z424 65),Z5022,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 (R u26 Z1398 26) 28),(R Z5776 u114 114),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨Z2402,(R Z6861 u52 52),Z2402,Z2402⟩,Z3613⟩,⟨⟨(R Z677 u46 46),(R Z5180 u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1791,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1791,Z1791⟩,⟨Z2651,Z7017,Z2651,Z2651⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4368 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z913 u114 114),(R Z5475 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u71 Z2021 71),Z6386,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),Z7378,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z293,(R (R Z4719 u63 63) u127 127),Z293,Z293⟩,⟨(R u88 Z1219 88),(R (R Z5646 u63 63) u127 127),(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨Z2224,(R Z6746 u52 52),Z2224,Z2224⟩,⟨Z3385,Z7791,Z3385,Z3385⟩⟩,⟨⟨Z484,(R (R Z5055 u63 63) u127 127),Z484,Z484⟩,⟨(R u62 (R u26 Z1513 26) 62),(R (R Z5795 u63 63) u127 127),(R u62 (R u26 Z1513 26) 62),(R u62 (R u26 Z1513 26) 62)⟩,⟨(R Z2451 u127 127),(R Z6881 u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3670⟩,⟨⟨(R u7 Z716 7),Z5236,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1833 36),Z5962,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2714 u114 114),Z7069,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4554,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z968 u87 87),(R (R (R Z5498 u63 63) u114 114) u127 127),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z2072,Z6570,Z2072,Z2072⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7469,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4924,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5723,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u36 Z2247 36),Z6780,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3456,Z7829,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z573 76),Z5117,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R Z5815 u63 63) u127 127),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6900,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3733⟩,⟨⟨Z758,(R Z5271 u114 114),Z758,Z758⟩,⟨Z1909,Z6047,Z1909,Z1909⟩,⟨Z2764,(R Z7156 u52 52),Z2764,Z2764⟩,(R Z4100 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4606,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u88 Z1015 88),Z5608,(R u88 Z1015 88),(R u88 Z1015 88)⟩,⟨(R u121 Z2121 121),Z6638,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7547,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4982,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1349 28),Z5753,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u76 Z2287 76),Z6813,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3530⟩,⟨⟨(R Z620 u29 29),(R Z5151 u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1706,(R Z5841 u114 114),Z1706,Z1706⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6939,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3778⟩,⟨⟨(R u76 Z796 76),(R Z5301 u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1951,Z6151,Z1951,Z1951⟩,⟨(R Z2850 u63 63),Z7222,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4183⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4318,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),Z5441,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1992 7),Z6322,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u88 Z2914 88),Z7289,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨Z247,(R Z4683 u114 114),Z247,Z247⟩,⟨Z1112,(R Z5632 u114 114),Z1112,Z1112⟩,⟨Z2189,Z6718,Z2189,Z2189⟩,⟨Z3352,Z7624,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z431 65),Z5034,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 (R u26 Z1407 26) 28),Z5780,(R u28 (R u26 Z1407 26) 28),(R u28 (R u26 Z1407 26) 28)⟩,⟨Z2423,Z6865,Z2423,Z2423⟩,Z3620⟩,⟨⟨Z683,(R (R Z5186 u63 63) u127 127),Z683,Z683⟩,⟨(R Z1814 u100 100),(R (R Z5868 u63 63) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2659,(R Z7032 u52 52),Z2659,Z2659⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4442,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,(R (R Z5480 u63 63) u127 127),Z926,Z926⟩,⟨(R u36 Z2035 36),Z6398,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2949 121),(R Z7409 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z297,(R (R Z4731 u63 63) u127 127),Z297,Z297⟩,⟨(R u88 Z1223 88),Z5650,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2234,Z6751,Z2234,Z2234⟩,⟨Z3424,Z7802,Z3424,Z3424⟩⟩,⟨⟨(R Z515 u12 12),Z5065,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 (R u26 Z1519 26) 62),Z5800,(R u62 (R u26 Z1519 26) 62),(R u62 (R u26 Z1519 26) 62)⟩,⟨Z2459,Z6886,Z2459,Z2459⟩,Z3679⟩,⟨⟨(R u7 Z723 7),Z5240,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5994,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7075,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4567 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z973,(R (R Z5505 u63 63) u127 127),Z973,Z973⟩,⟨(R Z2079 u100 100),Z6603,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3022 57),Z7482,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4932,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5731 u63 63) u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2254,Z6787,Z2254,Z2254⟩,⟨Z3471,(R Z7844 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z579 76),Z5122,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u1 Z1663 1),(R Z5824 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6920,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3739⟩,⟨⟨(R Z780 u12 12),Z5277,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1920,Z6074,Z1920,Z1920⟩,⟨(R Z2770 u125 125),(R Z7170 u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4618 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,Z5613,Z1046,Z1046⟩,⟨(R u121 Z2128 121),Z6650,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3121 u92 92),(R Z7559 u52 52),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u71 Z365 71),Z4986,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1384,Z5759,Z1384,Z1384⟩,⟨(R Z2316 u46 46),Z6822,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3564⟩,⟨⟨(R u93 Z631 93),Z5155,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u36 Z1726 36),Z5848,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2632,Z6951,Z2632,Z2632⟩,Z3784⟩,⟨⟨Z800,Z5305,Z800,Z800⟩,⟨Z1957,Z6174,Z1957,Z1957⟩,⟨Z2863,Z7261,Z2863,Z2863⟩,Z4214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4342,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,(R (R Z5463 u63 63) u127 127),Z864,Z864⟩,⟨(R u7 Z1997 7),Z6338,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u88 Z2923 88),Z7295,(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨Z270,(R (R (R Z4691 u63 63) u114 114) u127 127),Z270,Z270⟩,⟨Z1121,Z5636,Z1121,Z1121⟩,⟨Z2207,Z6725,Z2207,Z2207⟩,⟨Z3372,Z7675,Z3372,Z3372⟩⟩,⟨⟨(R u26 Z457 26),(R Z5042 u114 114),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u93 Z1485 93),Z5784,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2431,Z6869,Z2431,Z2431⟩,Z3647⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5192 u63 63) u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u36 Z1819 36),(R (R Z5872 u63 63) u127 127),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2663,Z7046,Z2663,Z2663⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4454,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z942,(R (R Z5487 u63 63) u127 127),Z942,Z942⟩,⟨(R u36 Z2047 36),Z6430,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2955 121),Z7418,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4908,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u88 Z1227 88),Z5712,(R u88 Z1227 88),(R u88 Z1227 88)⟩,⟨Z2238,Z6760,Z2238,Z2238⟩,⟨Z3430,(R Z7813 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z523 76),Z5091,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1578 u63 63),(R Z5805 u114 114),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6892,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3710⟩,⟨⟨(R u71 Z739 71),Z5245,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1894,Z6006,Z1894,Z1894⟩,⟨(R Z2741 u54 54),Z7100,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4578,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z997 88),Z5598,(R u88 Z997 88),(R u88 Z997 88)⟩,⟨Z2083,Z6614,Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z7496,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4955,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u28 (R u26 Z1299 26) 28),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u28 (R u26 Z1299 26) 28),(R u28 (R u26 Z1299 26) 28)⟩,⟨Z2271,Z6793,Z2271,Z2271⟩,⟨Z3501,(R Z7851 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z587 76),Z5138,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1692 65),(R (R Z5831 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z6926,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3758⟩,⟨⟨(R Z784 u12 12),Z5288,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1924,(R Z6094 u52 52),Z1924,Z1924⟩,⟨(R u126 Z2807 126),Z7195,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4154⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4646 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1067 93),Z5617,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2151,(R Z6682 u52 52),Z2151,Z2151⟩,⟨(R u62 Z3183 62),(R Z7566 u52 52),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4990 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1388 u92 92),Z5766,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2336,Z6849,Z2336,Z2336⟩,Z3570⟩,⟨⟨Z647,Z5162,Z647,Z647⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5852 u63 63) u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2642,Z6974,Z2642,Z2642⟩,Z3803⟩,⟨⟨Z804,Z5310,Z804,Z804⟩,⟨Z1966,Z6202,Z1966,Z1966⟩,⟨(R (R Z2876 u87 87) u127 127),Z7267,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4354,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z882 26),Z5470,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2013 71),Z6370,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),Z7335,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z288,(R (R Z4707 u63 63) u127 127),Z288,Z288⟩,⟨(R u7 Z1145 7),(R Z5641 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2217,Z6730,Z2217,Z2217⟩,⟨Z3378,Z7777,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5050 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5788 u63 63) u127 127),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2440,Z6877,Z2440,Z2440⟩,Z3654⟩,⟨⟨(R u7 Z707 7),(R Z5216 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1825 36),(R Z5947 u52 52),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2699,Z7059,Z2699,Z2699⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4466 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z952,(R (R Z5493 u63 63) u127 127),Z952,Z952⟩,⟨Z2059,Z6466,Z2059,Z2059⟩,⟨(R u121 Z2962 121),(R Z7459 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4918,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u88 (R Z1231 u87 87) 88),(R (R Z5716 u63 63) u127 127),(R u88 (R Z1231 u87 87) 88),(R u88 (R Z1231 u87 87) 88)⟩,⟨Z2242,Z6764,Z2242,Z2242⟩,⟨Z3449,Z7824,Z3449,Z3449⟩⟩,⟨⟨Z531,(R Z5096 u114 114),Z531,Z531⟩,⟨(R u93 Z1591 93),Z5809,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2489,Z6896,Z2489,Z2489⟩,Z3716⟩,⟨⟨(R u71 Z746 71),(R Z5262 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1902,Z6026,Z1902,Z1902⟩,⟨Z2755,Z7148,Z2755,Z2755⟩,Z4070⟩⟩,⟨⟨⟨Z87,Z4594,Z87,Z87⟩,⟨Z1006,Z5603,Z1006,Z1006⟩,⟨(R u121 Z2112 121),(R Z6623 u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3059 121),Z7539,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4964,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u26 Z1313 26) u58 58),(R (R Z5749 u63 63) u127 127),(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,⟨(R u76 Z2278 76),Z6802,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3509⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5146,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u65 Z1700 65),(R (R Z5837 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z6933,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3762⟩,⟨⟨(R u76 Z790 76),Z5296,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6134,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2821 u114 114),Z7210,(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z4172⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4654,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5621,Z1082,Z1082⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6694 u52 52),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3319,Z7605,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),(R Z5015 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1392 u92 92),Z5772,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6857,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3606⟩,⟨⟨Z657,(R (R Z5171 u63 63) u127 127),Z657,Z657⟩,⟨(R Z1763 u114 114),(R (R (R Z5856 u63 63) u114 114) u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2646,Z6979,Z2646,Z2646⟩,Z3809⟩,⟨⟨(R u1 Z817 1),Z5433,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1974 u110 110),(R Z6226 u52 52),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),Z7274,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩,Z4239⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4248,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),Z5438,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1986 7),Z6294,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u88 Z2908 88),(R Z7285 u52 52),(R u88 Z2908 88),(R u88 Z2908 88)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4674 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u88 Z1103 88),Z5628,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2186,Z6714,Z2186,Z2186⟩,⟨Z3335,Z7615,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z427 65),(R Z5023 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1399 28),(R Z5777 u114 114),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2403,Z6862,Z2403,Z2403⟩,Z3615⟩,⟨⟨(R Z678 u46 46),(R Z5181 u114 114),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1805,(R (R Z5865 u63 63) u127 127),Z1805,Z1805⟩,⟨Z2655,(R Z7025 u52 52),Z2655,Z2655⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4430,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z914 u90 90) u114 114),Z5477,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u71 Z2022 71),Z6390,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),Z7379,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z294,Z4722,Z294,Z294⟩,⟨(R u88 Z1220 88),Z5647,(R u88 Z1220 88),(R u88 Z1220 88)⟩,⟨Z2226,Z6748,Z2226,Z2226⟩,⟨Z3386,Z7798,Z3386,Z3386⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5056 u63 63) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 Z1515 62),(R Z5796 u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2452 u127 127),(R Z6883 u52 52),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3674⟩,⟨⟨(R u7 Z719 7),Z5237,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1836 36),Z5974,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2715 u100 100) u114 114),Z7070,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4559,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z969 u87 87),Z5501,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2076,Z6574,Z2076,Z2076⟩,⟨Z3018,(R Z7472 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z320 71),Z4926,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5724 u63 63) u127 127),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2248,Z6781,Z2248,Z2248⟩,⟨Z3458,(R Z7830 u52 52),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z574 76),Z5118,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u88 Z1640 88),(R (R Z5816 u63 63) u127 127),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R Z2505 u128 128),Z6910,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3735⟩,⟨⟨Z773,Z5272,Z773,Z773⟩,⟨Z1911,Z6050,Z1911,Z1911⟩,⟨(R Z2766 u125 125),(R Z7165 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4107⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4607,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1020 u92 92),Z5610,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u121 Z2123 121),Z6639,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3105,Z7548,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z362 71),Z4983,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,Z5754,Z1358,Z1358⟩,⟨(R Z2289 u100 100),Z6814,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3531⟩,⟨⟨(R Z625 u29 29),Z5152,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1712,(R (R (R Z5842 u63 63) u114 114) u127 127),Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),Z6941,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3780⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1953,Z6158,Z1953,Z1953⟩,⟨(R Z2851 u63 63),Z7223,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R Z4186 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4319,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R (R Z5442 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),Z6330,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2916,(R Z7292 u52 52),Z2916,Z2916⟩⟩,⟨⟨Z267,(R Z4686 u114 114),Z267,Z267⟩,⟨(R u88 Z1114 88),Z5633,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2194,Z6719,Z2194,Z2194⟩,⟨Z3353,(R Z7625 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z436,(R (R Z5035 u63 63) u127 127),Z436,Z436⟩,⟨(R u28 (R u26 Z1409 26) 28),Z5781,(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨(R Z2426 u63 63),Z6866,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3642⟩,⟨⟨Z689,Z5188,Z689,Z689⟩,⟨(R Z1815 u100 100),Z5869,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2660,(R Z7034 u52 52),Z2660,Z2660⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4444,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z938,Z5481,Z938,Z938⟩,⟨(R u36 Z2041 36),Z6414,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2951 121),Z7415,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z298,(R (R Z4732 u63 63) u127 127),Z298,Z298⟩,⟨(R u88 Z1224 88),(R (R Z5651 u63 63) u127 127),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2235,Z6757,Z2235,Z2235⟩,⟨Z3425,Z7808,Z3425,Z3425⟩⟩,⟨⟨(R Z518 u12 12),Z5071,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 Z1520 62),(R (R Z5801 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2463,Z6887,Z2463,Z2463⟩,Z3696⟩,⟨⟨(R u7 Z725 7),(R Z5241 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨Z2719,Z7078,Z2719,Z2719⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4568 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z978 28),Z5506,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2080,Z6606,Z2080,Z2080⟩,⟨(R u57 Z3032 57),(R Z7484 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4933,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5736,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u36 Z2256 36),Z6788,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3472,(R Z7846 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z581 76),Z5123,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1666 1),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z6923,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3754⟩,⟨⟨(R Z781 u12 12),(R Z5279 u114 114),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1921,Z6079,Z1921,Z1921⟩,⟨(R Z2771 u125 125),(R Z7172 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4619 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1054 93),Z5614,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2131,(R Z6666 u52 52),Z2131,Z2131⟩,⟨(R (R Z3123 u92 92) u128 128),Z7561,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4987,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1385,(R (R Z5760 u63 63) u127 127),Z1385,Z1385⟩,⟨(R Z2318 u46 46),Z6823,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3566⟩,⟨⟨(R u93 Z635 93),(R (R Z5156 u63 63) u127 127),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1729,(R (R Z5849 u63 63) u127 127),Z1729,Z1729⟩,⟨(R Z2634 u52 52),Z6952,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3786⟩,⟨⟨(R u76 Z801 76),(R (R Z5306 u63 63) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1960,Z6178,Z1960,Z1960⟩,⟨(R (R Z2873 u87 87) u127 127),Z7262,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4346 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z875 26),Z5464,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u71 Z2007 71),(R Z6342 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2925 u128 128),Z7298,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z284,Z4694,Z284,Z284⟩,⟨(R Z1127 u94 94),(R (R Z5637 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2210,Z6726,Z2210,Z2210⟩,⟨Z3373,(R Z7683 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u26 Z459 26),(R Z5045 u114 114),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u93 Z1487 93),(R (R Z5785 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2432,Z6874,Z2432,Z2432⟩,Z3649⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5212,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u36 Z1820 36),Z5883,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2664,Z7054,Z2664,Z2664⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4455,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,(R Z5488 u114 114),Z943,Z943⟩,⟨(R u36 Z2048 36),Z6434,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2956 121),(R Z7421 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4911,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u88 Z1228 88),Z5713,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2239,Z6761,Z2239,Z2239⟩,⟨Z3443,Z7814,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z525 76),Z5092,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u93 Z1580 93),(R (R (R Z5806 u63 63) u114 114) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6893,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3712⟩,⟨⟨(R u71 Z740 71),(R (R Z5246 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1897,Z6010,Z1897,Z1897⟩,⟨(R Z2743 u54 54),Z7112,(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4582,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1000,Z5599,Z1000,Z1000⟩,⟨(R u57 Z2086 57),Z6615,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),Z7498,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z334,Z4957,Z334,Z334⟩,⟨(R u28 (R u26 Z1300 26) 28),Z5745,(R u28 (R u26 Z1300 26) 28),(R u28 (R u26 Z1300 26) 28)⟩,⟨(R u76 Z2272 76),Z6798,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3503,(R Z7852 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z590 76),Z5141,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1694 65),Z5833,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),Z6928,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3759⟩,⟨⟨(R u76 Z785 76),Z5290,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1928,Z6111,Z1928,Z1928⟩,⟨(R u126 Z2812 126),Z7197,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4162⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4647 u63 63) u127 127),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1072 u87 87),Z5618,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6683 u52 52),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),Z7598,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z5010,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R Z1389 u92 92),(R (R Z5767 u63 63) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2339,Z6851,Z2339,Z2339⟩,Z3582⟩,⟨⟨Z652,Z5163,Z652,Z652⟩,⟨(R Z1760 u100 100),(R Z5853 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2643,Z6975,Z2643,Z2643⟩,Z3805⟩,⟨⟨Z808,(R (R Z5311 u63 63) u127 127),Z808,Z808⟩,⟨Z1969,Z6203,Z1969,Z1969⟩,⟨(R (R Z2877 u87 87) u127 127),Z7269,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4358,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z891,Z5471,Z891,Z891⟩,⟨(R u71 Z2016 71),Z6374,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2942 57),Z7336,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z290,Z4711,Z290,Z290⟩,⟨(R u7 Z1146 7),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2220,Z6731,Z2220,Z2220⟩,⟨Z3380,Z7778,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z477 76),Z5052,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5789,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2448 u127 127),Z6878,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3656⟩,⟨⟨(R u7 Z710 7),Z5219,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1827 36),Z5954,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2701,Z7060,Z2701,Z2701⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4534,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,(R Z5494 u114 114),Z958,Z958⟩,⟨Z2064,Z6474,Z2064,Z2064⟩,⟨(R u121 Z2963 121),Z7461,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4919,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u88 (R Z1232 u87 87) 88),Z5717,(R u88 (R Z1232 u87 87) 88),(R u88 (R Z1232 u87 87) 88)⟩,⟨Z2243,Z6772,Z2243,Z2243⟩,⟨Z3452,(R Z7825 u52 52),Z3452,Z3452⟩⟩,⟨⟨Z535,Z5100,Z535,Z535⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5810 u63 63) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2498,Z6897,Z2498,Z2498⟩,Z3718⟩,⟨⟨(R u71 Z748 71),Z5264,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1903,Z6030,Z1903,Z1903⟩,⟨Z2757,(R Z7150 u52 52),Z2757,Z2757⟩,Z4083⟩⟩,⟨⟨⟨Z88,(R Z4598 u114 114),Z88,Z88⟩,⟨(R u88 Z1008 88),Z5604,(R u88 Z1008 88),(R u88 Z1008 88)⟩,⟨(R u121 Z2115 121),Z6626,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3060 121),Z7541,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4965 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,Z5750,Z1341,Z1341⟩,⟨Z2280,(R Z6804 u52 52),Z2280,Z2280⟩,Z3517⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z5147 u63 63) u127 127),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u65 Z1701 65),(R Z5838 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),Z6934,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3763⟩,⟨⟨(R u76 Z791 76),(R (R Z5297 u63 63) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6138,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2825,Z7212,Z2825,Z2825⟩,Z4176⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4658,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1098 u24 24) u54 54),Z5622,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6695 u52 52),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3321,Z7607,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),Z5017,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R (R Z5773 u63 63) u127 127),Z1393,Z1393⟩,⟨(R (R Z2346 u110 110) u125 125),Z6858,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3609⟩,⟨⟨Z663,Z5173,Z663,Z663⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5858 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2647,(R Z6980 u52 52),Z2647,Z2647⟩,Z3820⟩,⟨⟨(R u1 Z823 1),Z5434,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1975 u110 110),Z6234,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z7275,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩,Z4240⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31831 ok31831)
