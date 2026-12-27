import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s41278 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 774704907143184412) (lf 8781695096670051434518) (lf 90117)) (node (lf 12013838499) (lf 1035913683048103964) (lf 12013838499) (lf 12013838499)) (node (lf 15503909059) (lf 1080962874132480052) (lf 15503909059) (lf 15503909059)) (node (lf 876589) (lf 1130514566271811592) (lf 876589) (lf 876589))) (node (node (lf 1155211) (lf 1008923973604081750) (lf 8191264200311683235902) (lf 1155211)) (node (lf 10994736873683535806474) (lf 105564391292992) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1827023) (lf 1035927976967716918) (lf 1827023) (lf 1827023)) (node (lf 8523800631) (lf 1130514568285077542) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 819738699897421848) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607913) (lf 8486313016404165951532) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967054551) (lf 1080969471202246720) (lf 14967054551) (lf 14967054551)) (node (lf 3162395) (lf 7674521149379438624776) (lf 3162395) (lf 3162395))) (node (node (lf 10268876937) (lf 1080947481909264408) (lf 10268876937) (lf 10268876937)) (node (lf 1414164371814629402) (lf 819754094268170292) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 193520556818520) (lf 116556689080404) (lf 193520556818520) (lf 193520556818520)) (node (lf 3473749) (lf 7453340366678639755276) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1204363) (lf 11275427946) (lf 7453340379872779288612) (lf 1204363)) (node (lf 99517413499043) (lf 94569275015212) (lf 99517413499043) (lf 99517413499043)) (node (lf 57730333745161) (lf 864791190724673590) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438291535) (lf 1130531059214909452) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7527046280383705464964) (lf 126450951569415) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3020251149) (lf 11275321416) (lf 3020251149) (lf 3020251149)) (node (lf 101553901350691461298454544) (lf 102261293006906) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056379) (lf 1130511270421233712) (lf 2056379) (lf 2056379))) (node (node (lf 99516339626131) (lf 8265006119719660945432) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 7527109346167288709164) (lf 12148170899) (lf 12148170899)) (node (lf 48934106505241) (lf 7114276936) (lf 48934106505241) (lf 48934106505241)) (node (lf 3309863) (lf 7674611221371986198536) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957988797898440714) (lf 774704904928591900) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 69823350956063) (lf 864790091615698996) (lf 69823350956063) (lf 69823350956063)) (node (lf 126459072495778) (lf 1035945568885309526) (lf 126459072495778) (lf 126459072495778)) (node (lf 3342687) (lf 7674593213570546450452) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630683653) (lf 963869285632622644) (lf 7674728331454972461094) (lf 4630683653)) (node (lf 100616656707747) (lf 98967321608244) (lf 100616656707747) (lf 100616656707747)) (node (lf 113263322349706) (lf 8486421108292781178934) (lf 113263322349706) (lf 113263322349706)) (node (lf 62129856913457) (lf 1130496975025029142) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695919) (lf 864783497632940056) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 1008923975550238806) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 918839883140268096) (lf 6107586627) (lf 6107586627)) (node (lf 3285391) (lf 1130534361507938372) (lf 3285391) (lf 3285391))) (node (node (lf 7822230220957885309060) (lf 8855355973274968883224) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1499191) (lf 918828889097732140) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275530) (lf 8855392030659290234956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309881) (lf 8191291192222633558024) (lf 3309881) (lf 3309881))) (node (node (lf 14832345229) (lf 7822239228152575868956) (lf 14832345229) (lf 14832345229)) (node (lf 4362592305) (lf 8855355988668131672116) (lf 4362592305) (lf 4362592305)) (node (lf 128108608643239) (lf 1080990361923141722) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342697) (lf 6272631657866327261206) (lf 3342697) (lf 3342697)))) (node (node (node (lf 40133852274697) (lf 102263910547514) (lf 8781559999676346351658) (lf 40133852274697)) (node (lf 128104984289447) (lf 1080963977402253366) (lf 128104984289447) (lf 128104984289447)) (node (lf 990904631520952460) (lf 963870382929657910) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 679987) (lf 1130522264061280282) (lf 679987) (lf 679987))) (node (node (lf 1450129) (lf 774702705905336344) (lf 1450129) (lf 1450129)) (node (lf 1369155862660481040) (lf 123156577632352) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 121510599237781) (lf 105559827890240) (lf 121510599237781) (lf 121510599237781)) (node (lf 3162383) (lf 6051162634893771505672) (lf 3162383) (lf 3162383))) (node (node (lf 1253401) (lf 83569997987864) (lf 1253401) (lf 1253401)) (node (lf 1107986125593821334) (lf 8855446056262632734764) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232909938767) (lf 1035940072937799756) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408201) (lf 7969660049559096819724) (lf 3408201) (lf 3408201))) (node (node (lf 15100747921) (lf 8265096193911231774748) (lf 15100747921) (lf 15100747921)) (node (lf 55530236715075) (lf 98962758123572) (lf 55530236715075) (lf 55530236715075)) (node (lf 13282160193960349040712) (lf 131948912394340) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3187075) (lf 8191210135125922136086) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286727) (lf 85771235967004) (lf 8191102050933888303130) (lf 286727)) (node (lf 15235080355) (lf 1035913683316555804) (lf 15235080355) (lf 15235080355)) (node (lf 15436792002) (lf 7527109351664846848054) (lf 15436792002) (lf 15436792002)) (node (lf 827469) (lf 1130534357481406472) (lf 827469) (lf 827469))) (node (node (lf 1155085) (lf 123154631229530) (lf 7969930296323065118788) (lf 1155085)) (node (lf 102815948431523) (lf 105564391424064) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535523156041) (lf 1080963974583681078) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023655) (lf 1130531060959739942) (lf 2023655) (lf 2023655))) (node (node (lf 46732801122323) (lf 819738701105381400) (lf 46732801122323) (lf 46732801122323)) (node (lf 8855234388183685070992) (lf 7084369473998944649260) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14967038163) (lf 112156226453576) (lf 14967038163) (lf 14967038163)) (node (lf 3293467) (lf 7453178234893030866952) (lf 3293467) (lf 3293467))) (node (node (lf 972861642219094152) (lf 837761900137103388) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911276699) (lf 819754095341912116) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321433) (lf 1080980466318524500) (lf 15101321433) (lf 15101321433)) (node (lf 3408215) (lf 8191264172823892541452) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597587) (lf 837764098019508268) (lf 8191264186018032074788) (lf 1597587)) (node (lf 6641602578041397330052) (lf 94569275146284) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663051) (lf 864791192469504054) (lf 1663051) (lf 1663051)) (node (lf 13503584176538450182222) (lf 1130493676355878932) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 139271) (lf 756690509505986584) (lf 139271) (lf 139271)) (node (lf 3020201997) (lf 112161461141580) (lf 3020201997) (lf 3020201997)) (node (lf 132506252353741) (lf 102263037837370) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438225983) (lf 1130525564072607792) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 99516071190661) (lf 864774699795087384) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550824099) (lf 864785691287486508) (lf 12550824099) (lf 12550824099)) (node (lf 53332287234073) (lf 126450683117640) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244331) (lf 7969849198544423469064) (lf 3244331) (lf 3244331))) (node (node (lf 837755303000948874) (lf 7527082315773431414812) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 11732696719620923932702) (lf 954862082686779444) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 57731139018789) (lf 8855473100950141190230) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490145) (lf 7453340371076686266388) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 837769595577647158) (lf 8191264187117543702566) (lf 11074084997)) (node (lf 127005875314855) (lf 98967321821236) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388921869) (lf 7896161326730020814902) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192074449) (lf 1130517865746268182) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3288473613) (lf 92369178017816) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 1080981569588297814) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 954868680159297600) (lf 14430134467) (lf 14430134467)) (node (lf 3383707) (lf 1130531063375659082) (lf 3383707) (lf 3383707))) (node (node (lf 84022336846697872777953286) (lf 8486457120597125791768) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691307031) (lf 954857685714108460) (lf 3691307031) (lf 3691307031)) (node (lf 15101304989) (lf 8486466156383682871372) (lf 15101304989) (lf 15101304989)) (node (lf 3522875) (lf 8560262102494514708488) (lf 3522875) (lf 3522875))) (node (node (lf 4228112411) (lf 8486322014807327686684) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 954862083760619572) (lf 5033730115) (lf 5033730115)) (node (lf 15638257831) (lf 131949851967578) (lf 15638257831) (lf 15638257831)) (node (lf 3285391) (lf 7969741119849947774998) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205143286557491204) (lf 123154631229512) (lf 7969876242132420296752) (lf 9740205143286557491204)) (node (lf 128104447385737) (lf 954865386858905658) (lf 128104447385737) (lf 128104447385737)) (node (lf 6376005711) (lf 1035927976699183158) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 1130494776941264932) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 810731500642664472) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 11275321444) (lf 106114751783085) (lf 106114751783085)) (node (lf 990910679573217428) (lf 105561572720704) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3293455) (lf 7453115184498247565320) (lf 3293455) (lf 3293455))) (node (node (lf 1677910025) (lf 8486511163792654336024) (lf 1677910025) (lf 1677910025)) (node (lf 3691421721) (lf 94566456524844) (lf 3691421721) (lf 3691421721)) (node (lf 105784551419033653416149022) (lf 8486466160781729382484) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195211) (lf 6051207673089068548108) (lf 3195211) (lf 3195211))) (node (node (lf 123155772539024) (lf 954848891365916700) (lf 123155772539024) (lf 123155772539024)) (node (lf 55530505183301) (lf 98964502954036) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175145191) (lf 126452293779558) (lf 16175145191) (lf 16175145191)) (node (lf 3383707) (lf 7674728322658879438870) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 94569275416620) (lf 7453340374375221149722) (lf 286739)) (node (lf 55528894275619) (lf 810742502201393196) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874309) (lf 837769593363054646) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856929895) (lf 1130493675819008012) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000833945388945089052676) (lf 9329164378) (lf 8560262135479863541828) (lf 81000833945388945089052676)) (node (lf 837765199746654346) (lf 116559507521608) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 53331750395977) (lf 864793390150582330) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 1130511270018580522) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 819738702179123224) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 7896026213243641315372) (lf 3691421747) (lf 3691421747)) (node (lf 16577650839) (lf 963886874261880904) (lf 16577650839) (lf 16577650839)) (node (lf 3178789) (lf 7453223270889304653832) (lf 3178789) (lf 3178789))) (node (node (lf 50029725442067) (lf 92369446453276) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004372998013082) (lf 837768493851426868) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272273) (lf 117654455795798) (lf 15101272273) (lf 15101272273)) (node (lf 3359067) (lf 7010438369321756573716) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 963864887586111532) (lf 7453277330577507614758) (lf 872488965)) (node (lf 810742502000967812) (lf 837768498012176436) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979607107) (lf 100062269603894) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436235950) (lf 1130507970007253012) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 253959) (lf 702645111464624152) (lf 253959) (lf 253959)) (node (lf 97318390243469) (lf 116559507570772) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080978823360118928) (lf 1035930175990972474) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1720444884026638398) (lf 1130514569895690302) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 117108525670533) (lf 83569595187224) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187605) (lf 8855301941074556616748) (lf 3557187605) (lf 3557187605)) (node (lf 15101272279) (lf 126450951569480) (lf 15101272279) (lf 15101272279)) (node (lf 3211569) (lf 8191237149027105013768) (lf 3211569) (lf 3211569))) (node (node (lf 156132597514260) (lf 8264952078723155656732) (lf 156132597514260) (lf 156132597514260)) (node (lf 106115691405487) (lf 98963160629300) (lf 106115691405487) (lf 106115691405487)) (node (lf 61029942616103) (lf 1035951066443415642) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359079) (lf 7969876226739257507860) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221601413) (lf 100064887078966) (lf 7453277332776530870314) (lf 13221601413)) (node (lf 1035923583082487970) (lf 918834390816620598) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 114912724082829) (lf 8486457137089800208438) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507124957392) (lf 1130493676758532122) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5436219409) (lf 92369178148888) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 126455112319066) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 954868681233039424) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260681) (lf 1130531063778312272) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279781031942) (lf 8265105198911463276568) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 100617327796375) (lf 954857687458938924) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008927826794610844) (lf 1008918473428697164) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3277119) (lf 6051198665889813790732) (lf 3277119) (lf 3277119))) (node (node (lf 6375858207) (lf 8265006121918684200988) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 963869282344288308) (lf 14161584323) (lf 14161584323)) (node (lf 16040911015) (lf 123153758847072) (lf 16040911015) (lf 16040911015)) (node (lf 3359091) (lf 7010528442413815775254) (lf 3359091) (lf 3359091)))) (node (node (node (lf 83572548509828) (lf 112159514902604) (lf 8781560002974881234992) (lf 83572548509828)) (node (lf 8560081976655523119240) (lf 1035930180151722042) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7449862223) (lf 1008906378800791606) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 1130514568150859812) (lf 2056371) (lf 2056371))) (node (node (lf 5570256915) (lf 810731501850624024) (lf 5570256915) (lf 5570256915)) (node (lf 132504104607919) (lf 11275321450) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 1008911878103760960) (lf 1761367) (lf 1761367)) (node (lf 3227925) (lf 7231790284410349322248) (lf 3227925) (lf 3227925))) (node (node (lf 48929945329673) (lf 1035911484024848408) (lf 48929945329673) (lf 48929945329673)) (node (lf 171528109342772) (lf 94566456573996) (lf 171528109342772) (lf 171528109342772)) (node (lf 123160269340878) (lf 116555346821204) (lf 123160269340878) (lf 123160269340878)) (node (lf 3342667) (lf 7453160222693544607756) (lf 3342667) (lf 3342667))) (node (node (lf 1335331) (lf 8486466129995403804700) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 8855446060660679245876) (lf 117111747289283) (lf 117111747289283)) (node (lf 131957033582760) (lf 1130484879457419272) (lf 131957033582760) (lf 131957033582760)) (node (lf 3506559) (lf 7674755344256643710998) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138821) (lf 11275427940) (lf 8191264180520473935898) (lf 1138821)) (node (lf 10773348923200854310916) (lf 94569274867756) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 7822284278442500816950) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574799) (lf 1130507969470382092) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112711552835717) (lf 126453166162020) (lf 8191327260602071187536) (lf 112711552835717)) (node (lf 26941055131685) (lf 11275108424) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750363153) (lf 918836584605384762) (lf 53331750363153) (lf 53331750363153)) (node (lf 2015464) (lf 1130525563669954602) (lf 2015464) (lf 2015464))) (node (node (lf 83418980840614172431630340) (lf 8264979098121896673304) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959840787) (lf 819749697295401004) (lf 3959840787) (lf 3959840787)) (node (lf 48934106603593) (lf 116556688949320) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162407) (lf 7969741112153366380552) (lf 3162407) (lf 3162407))) (node (node (lf 50031738707987) (lf 92369446748188) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356244511) (lf 864790090541957172) (lf 35738356244511) (lf 35738356244511)) (node (lf 6913024067) (lf 117656200626262) (lf 6913024067) (lf 6913024067)) (node (lf 3539291) (lf 7453178241490100633620) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409392645) (lf 94567328940076) (lf 8191210143922015158310) (lf 1409392645)) (node (lf 1324087979878400006) (lf 954862088324022324) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 99740291233317385788735498) (lf 7896125297933001785398) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407076245678) (lf 1130534358286712852) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433745) (lf 774711505085366296) (lf 1433745) (lf 1433745)) (node (lf 95119165653132) (lf 116559507701844) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728595) (lf 954868679756546112) (lf 1728595) (lf 1728595)) (node (lf 3219847) (lf 1130531062570352702) (lf 3219847) (lf 3219847))) (node (node (lf 7822122132367603810436) (lf 918817892907712536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148162724) (lf 1080958476085690412) (lf 12148162724) (lf 12148162724)) (node (lf 14564368537) (lf 8456585288) (lf 14564368537) (lf 14564368537)) (node (lf 3522869) (lf 7969903241739952013320) (lf 3522869) (lf 3522869))) (node (node (lf 86322065875085) (lf 8855247889082935050268) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565935583406) (lf 918833286070501428) (lf 105565935583406) (lf 105565935583406)) (node (lf 13208400242012188368934) (lf 7114358874) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 3506535) (lf 8781650059574266019860) (lf 3506535) (lf 3506535)))) (node (node (node (lf 73735) (lf 102263910334522) (lf 7674755355251759988778) (lf 73735)) (node (lf 97318121824421) (lf 1008906383364194358) (lf 97318121824421) (lf 97318121824421)) (node (lf 121509793800333) (lf 963870381855916086) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506722107568) (lf 1130507970409906202) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 14026940557) (lf 7084324427007554584600) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672337) (lf 123156577419360) (lf 62125695672337) (lf 62125695672337)) (node (lf 1531272257522401300) (lf 963875880085143616) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195149) (lf 1130531064717836382) (lf 3195149) (lf 3195149))) (node (node (lf 117657945956498) (lf 963853891597418520) (lf 117657945956498) (lf 117657945956498)) (node (lf 135801968320663) (lf 94564711612460) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690034719) (lf 1080976068271964236) (lf 53332690034719) (lf 53332690034719)) (node (lf 3547567) (lf 7010429357724455305228) (lf 3547567) (lf 3547567))) (node (node (lf 12953297041) (lf 85768618442780) (lf 12953297041) (lf 12953297041)) (node (lf 1859779) (lf 963869283418030132) (lf 1859779) (lf 1859779)) (node (lf 62129454243941) (lf 1080987064327864416) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506547) (lf 7674638250666331865110) (lf 3506547) (lf 3506547)))) (node (node (node (lf 106507) (lf 112159515197516) (lf 7674728344649111994430) (lf 106507)) (node (lf 1400875) (lf 105564391145536) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 1035927976699265078) (lf 16040730831) (lf 16040730831)) (node (lf 1126035161941164210) (lf 1130496976098770982) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14161191059) (lf 810731502924365848) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 7896017206044386557996) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104419557713788950) (lf 105561572802624) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3211543) (lf 8559955857719852957704) (lf 3211543) (lf 3211543))) (node (node (lf 84122774184073) (lf 8855473066865280729112) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 819754093060210740) (lf 1531963) (lf 1531963)) (node (lf 14967029966) (lf 8855446078252865290324) (lf 14967029966) (lf 14967029966)) (node (lf 3342673) (lf 7231871351402665394188) (lf 3342673) (lf 3342673))) (node (node (lf 3422871587) (lf 1008892085149630492) (lf 3422871587) (lf 3422871587)) (node (lf 112163408068740) (lf 1080962874132430900) (lf 112163408068740) (lf 112163408068740)) (node (lf 58830516477995) (lf 1130494775062216712) (lf 58830516477995) (lf 58830516477995)) (node (lf 83572212432920) (lf 8560226081394077073430) (lf 83572212432920) (lf 83572212432920)))))) (node (node (node (node (node (lf 155653) (lf 85766739034123) (lf 7453223280784909303834) (lf 155653)) (node (lf 15235063971) (lf 85769021325340) (lf 15235063971) (lf 15235063971)) (node (lf 15503909071) (lf 98964503085108) (lf 15503909071) (lf 15503909071)) (node (lf 925797) (lf 1130517864806744072) (lf 925797) (lf 925797))) (node (node (lf 1269899) (lf 117657073123414) (lf 8560199081786545356862) (lf 1269899)) (node (lf 10994736881380184383498) (lf 1008911880922333248) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1958095) (lf 8855473083357955145782) (lf 1958095) (lf 1958095)) (node (lf 7986798679) (lf 1130517866820010022) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 7527091320773662916632) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 810742498040643628) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610110881943) (lf 105561572851776) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195163) (lf 7969669054559328321544) (lf 3195163) (lf 3195163))) (node (node (lf 14563877013) (lf 774711505353801756) (lf 14563877013) (lf 14563877013)) (node (lf 1414164371814563866) (lf 8264961099116549947444) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 193520556818512) (lf 1035944469642133588) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490133) (lf 7453367388276404027404) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335435) (lf 11275321355) (lf 7969849213937586257956) (lf 1335435)) (node (lf 99517413531813) (lf 1008900885806055468) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101532535098593321028) (lf 8486367065097252634678) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 13503521126143666995278) (lf 1130534357749841932) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7527046286980976582794) (lf 131948912394247) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 954875282463555660) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461164236816) (lf 1035930175722438714) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056413) (lf 1130514568956166192) (lf 2056413) (lf 2056413))) (node (node (lf 117110136283283) (lf 864774698050256920) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550856883) (lf 837764094731173932) (lf 12550856883) (lf 12550856883)) (node (lf 53332287332425) (lf 8456454216) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326247) (lf 7453277314084833198088) (lf 3326247) (lf 3326247))) (node (node (lf 85232590957989897410068490) (lf 6715425576528734748700) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 8855301945472603127860) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778806341) (lf 117654858530902) (lf 6778806341) (lf 6778806341)) (node (lf 3375457) (lf 7453250299084138692628) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 98965375451188) (lf 7969876236634862157862) (lf 4630814725)) (node (lf 127004935774371) (lf 1035926881616838708) (lf 127004935774371) (lf 127004935774371)) (node (lf 1679437) (lf 918834386655871030) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 1130500273559961622) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 113261375783050) (lf 92369177870360) (lf 113261375783050) (lf 113261375783050)) (node (lf 16040468655) (lf 117659019280470) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 918839883811356736) (lf 14430150867) (lf 14430150867)) (node (lf 3293443) (lf 1130517869235929162) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 7896161310237346398232) (lf 1237015) (lf 1237015)) (node (lf 4228309043) (lf 8855355984270085161004) (lf 4228309043) (lf 4228309043)) (node (lf 1558297154224275482) (lf 954875279644983372) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3359035) (lf 8560226073697495678984) (lf 3359035) (lf 3359035))) (node (node (lf 121506572181645) (lf 7896026204447548293148) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575601) (lf 7896161325630509187124) (lf 12953575601) (lf 12953575601)) (node (lf 16040927463) (lf 126452293746778) (lf 16040927463) (lf 16040927463)) (node (lf 3162479) (lf 6493992586751244533782) (lf 3162479) (lf 3162479)))) (node (node (node (lf 9739988966106397196292) (lf 105562445217856) (lf 7453340386469849055280) (lf 9739988966106397196292)) (node (lf 128104447402121) (lf 100066833449014) (lf 128104447402121) (lf 128104447402121)) (node (lf 990906280989720716) (lf 8855401025763917086774) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1666396739890462770) (lf 1130525562596212762) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1712273) (lf 8855211858086892765208) (lf 1712273) (lf 1712273)) (node (lf 11216124835161333661712) (lf 126455112319076) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 119311307415701) (lf 1035933474257322048) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211535) (lf 6272523563778688778248) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 1080947480969560088) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107989974220062870) (lf 1035922479141126188) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825364451415) (lf 1080976068272013388) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457353) (lf 8191020978444014092300) (lf 3457353) (lf 3457353))) (node (node (lf 15101075609) (lf 954848889621086236) (lf 15101075609) (lf 15101075609)) (node (lf 46734412128323) (lf 1035926877187555380) (lf 46734412128323) (lf 46734412128323)) (node (lf 1621353597059760200) (lf 8456585316) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3219847) (lf 8560145016600784257046) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548871) (lf 85771236130844) (lf 7010528444612839030810) (lf 548871)) (node (lf 12013887651) (lf 8855473069064303984668) (lf 12013887651) (lf 12013887651)) (node (lf 15436792014) (lf 7822257256844736544822) (lf 15436792014) (lf 15436792014)) (node (lf 827437) (lf 1130484879725854732) (lf 827437) (lf 827437))) (node (node (lf 24740152582149) (lf 9328951386) (lf 8191291225207982391364) (lf 24740152582149)) (node (lf 6862972516324592599178) (lf 1080969474960392256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843434573) (lf 7822284280641524072506) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023639) (lf 1130534359494672422) (lf 2023639) (lf 2023639))) (node (node (lf 29139004497941) (lf 8264961083723387158552) (lf 29139004497941) (lf 29139004497941)) (node (lf 8855301943827497320592) (lf 819749695013699628) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430134423) (lf 112156897542216) (lf 14430134423) (lf 14430134423)) (node (lf 3391773) (lf 7674539163777948139528) (lf 3391773) (lf 3391773))) (node (node (lf 1269787) (lf 864783497901375516) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 8855256909476329340980) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321425) (lf 116556689129556) (lf 15101321425) (lf 15101321425)) (node (lf 3424599) (lf 8560199054298754662412) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597603) (lf 94567328710700) (lf 7010528451209908797478) (lf 1597603)) (node (lf 810742502202319010) (lf 1080958479844114476) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 50032947060803) (lf 918834384642572342) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192058063) (lf 1130494775867523092) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 253969) (lf 702645109585575960) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 112161461190732) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178579089) (lf 1008908577824047162) (lf 132505178579089) (lf 132505178579089)) (node (lf 1720444884563640414) (lf 1130531061630828592) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 117108257235077) (lf 954846689523990552) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824083) (lf 864785692495446060) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509781) (lf 7114358856) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260715) (lf 7453367386077380771848) (lf 3260715) (lf 3260715))) (node (node (lf 102264984453258) (lf 7822230220953321111580) (lf 102264984453258) (lf 102264984453258)) (node (lf 11732696719620923899934) (lf 963869282075738164) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 6778560549) (lf 1080981565830152278) (lf 6778560549) (lf 6778560549)) (node (lf 3514795) (lf 7969849205141493235732) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 864791193341919286) (lf 8560199068592405823526) (lf 13221568645)) (node (lf 127005875298467) (lf 837769597523804214) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 954863182601158710) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192074417) (lf 1130522263792844822) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5435957261) (lf 1008898685709058072) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 117659019493462) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 8265096213702441074752) (lf 14430134419) (lf 14430134419)) (node (lf 3178761) (lf 1130534361910591562) (lf 3178761) (lf 3178761))) (node (node (lf 84023517438318590189256710) (lf 8855392002071987912728) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 8486457131592242069548) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804045) (lf 1008918473160212556) (lf 14832804045) (lf 14832804045)) (node (lf 3162431) (lf 8781650052977196253192) (lf 3162431) (lf 3162431))) (node (node (lf 6375596059) (lf 8855256896282189807644) (lf 6375596059) (lf 6375596059)) (node (lf 11880144581317376901187) (lf 8486457135990288580660) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 16040911075) (lf 1035951066443448416) (lf 16040911075) (lf 16040911075)) (node (lf 3309935) (lf 8191102048734865047574) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9740205143287027277830) (lf 6711476231) (lf 7674755358550294872112) (lf 9740205143287027277830)) (node (lf 128104984289417) (lf 102265856409658) (lf 128104984289417) (lf 128104984289417)) (node (lf 7449747535) (lf 100062672404534) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 1130496975964553252) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 7527082313574408159256) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 126455112351846) (lf 132503030849709) (lf 132503030849709)) (node (lf 972894631594852500) (lf 1008911876358930496) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326223) (lf 7674476113383164837896) (lf 3326223) (lf 3326223))) (node (node (lf 48929945346057) (lf 1008889886529028120) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362526745) (lf 1035922479409578028) (lf 4362526745) (lf 4362526745)) (node (lf 105785658228184424664121374) (lf 8855401042256591503444) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244363) (lf 6272568601973985820684) (lf 3244363) (lf 3244363))) (node (node (lf 123158188490904) (lf 963856088204754972) (lf 123158188490904) (lf 123158188490904)) (node (lf 55531042054213) (lf 1008905279289163828) (lf 55531042054213) (lf 55531042054213)) (node (lf 132506789404841) (lf 1080990362862747750) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408255) (lf 7969876227838769135638) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548883) (lf 98967321927732) (lf 7453367395972985421850) (lf 548883)) (node (lf 55528894341157) (lf 819749701456150572) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 8855274924974350483510) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574827) (lf 1130494775330652172) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81000834017446539126980612) (lf 123154631262304) (lf 8781623064364780814404) (lf 81000834017446539126980612)) (node (lf 837764100167843978) (lf 117659019165768) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62127843418185) (lf 8855301948771138011194) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577650871) (lf 1130514568553513002) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801122309) (lf 8855256894083166552088) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959857203) (lf 819749696221659180) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 116554944118856) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195173) (lf 7231871349203642138632) (lf 3195173) (lf 3195173))) (node (node (lf 50031738724379) (lf 1008898685977493532) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126002723126591642) (lf 864790089333997620) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1013431976714764496) (lf 1035945568885227606) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391835) (lf 7453160227091591118868) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 94564040146951) (lf 7674638259462424887334) (lf 1409359877)) (node (lf 810742502202318980) (lf 864790095776448564) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99739700883462732043010058) (lf 1035927976699035702) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080995317645164718) (lf 1130514567077117972) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 647199) (lf 8486204919017992585240) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 1008922876038611028) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8855446076609906966672) (lf 1080966172667363386) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3162371) (lf 1130517868430622782) (lf 3162371) (lf 3162371))) (node (node (lf 117110136348821) (lf 1035911484024619032) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557072917) (lf 864785694911365164) (lf 3557072917) (lf 3557072917)) (node (lf 123709622509721) (lf 1080990361923141704) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244337) (lf 8560172030501967134728) (lf 3244337) (lf 3244337))) (node (node (lf 156132597465100) (lf 810733701544968220) (lf 156132597465100) (lf 156132597465100)) (node (lf 106115691372719) (lf 1080962874132201524) (lf 106115691372719) (lf 106115691372719)) (node (lf 65427989127207) (lf 123152416637018) (lf 65427989127207) (lf 65427989127207)) (node (lf 3408231) (lf 7674755343157132083220) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074183301) (lf 100064887128118) (lf 7453340383171314171946) (lf 11074183301)) (node (lf 1035927981128999074) (lf 954863187835650102) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 121509793849485) (lf 954863183674900534) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507124957360) (lf 1130494776270176282) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 9731940489) (lf 1080956279747117080) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 11275157594) (lf 1450033) (lf 1450033)) (node (lf 1531272257522516036) (lf 8855392024062220468288) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293449) (lf 1130534362313244752) (lf 3293449) (lf 3293449))) (node (node (lf 118209782161559) (lf 963853889852588056) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 963864884297777196) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 8855446073854818779212) (lf 1826911) (lf 1826911)) (node (lf 3309887) (lf 6124985642184786214924) (lf 3309887) (lf 3309887))) (node (node (lf 10537345169) (lf 864776897073512476) (lf 10537345169) (lf 10537345169)) (node (lf 15235326147) (lf 8265105214304626065460) (lf 15235326147) (lf 15235326147)) (node (lf 16577781927) (lf 8855473106447699329120) (lf 16577781927) (lf 16577781927)) (node (lf 3391859) (lf 7453250300183650320406) (lf 3391859) (lf 3391859)))) (node (node (node (lf 92368641532036) (lf 1008918476045942860) (lf 7969930285327948841008) (lf 92368641532036)) (node (lf 1044928033423917192) (lf 102265856540730) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027448523) (lf 8486511180285328752694) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 1130517866685792292) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 8264952076524132401176) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766697) (lf 131952670654576) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232775720983) (lf 1035933474257403968) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277077) (lf 7453151213295266594824) (lf 3277077) (lf 3277077))) (node (node (lf 5972893717) (lf 83569998069784) (lf 5972893717) (lf 5972893717)) (node (lf 171527438237720) (lf 1080958477025542188) (lf 171527438237720) (lf 171527438237720)) (node (lf 15034212566) (lf 1080980466318393428) (lf 15034212566) (lf 15034212566)) (node (lf 3178833) (lf 7674521151578461880332) (lf 3178833) (lf 3178833))) (node (node (lf 2617548835) (lf 8855401011470265925660) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 1008905281033994292) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449960523) (lf 1130485978969063432) (lf 7449960523) (lf 7449960523)) (node (lf 3539327) (lf 7969903249436533407766) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204357) (lf 126455112622182) (lf 7453232293481722200100) (lf 1204357)) (node (lf 10773348927598900822020) (lf 918828893258481708) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333810761) (lf 7896071254737473241142) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826438324327) (lf 1130514566540247052) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112711552966797) (lf 9329000548) (lf 8560262142076933308496) (lf 112711552966797)) (node (lf 26941055131661) (lf 126455112319048) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 954865382295502906) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2015448) (lf 1130531061228175402) (lf 2015448) (lf 2015448))) (node (node (lf 83418980840616371454885892) (lf 837753100688637976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12282405043) (lf 8855256905078282829868) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603545) (lf 1035945568885194824) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211559) (lf 6494019600652427411464) (lf 3211559) (lf 3211559))) (node (node (lf 85231410240267290920763402) (lf 774704903854850076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956091) (lf 8265006135112823734324) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913024035) (lf 1008923970986836054) (lf 6913024035) (lf 6913024035)) (node (lf 3277151) (lf 7453223277486374420500) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483134469) (lf 1035922481624170540) (lf 8560145025396877279270) (lf 2483134469)) (node (lf 1324114368157466630) (lf 963869287578779700) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 113813212455107) (lf 918834385582129206) (lf 113813212455107) (lf 113813212455107)) (node (lf 1974385) (lf 1130488178931875862) (lf 1974385) (lf 1974385))) (node (node (lf 1695889) (lf 810740302104395800) (lf 1695889) (lf 1695889)) (node (lf 96768634421388) (lf 1080980470076670036) (lf 96768634421388) (lf 96768634421388)) (node (lf 5839167571) (lf 105559827742784) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 1130534361105285182) (lf 3227907) (lf 3227907))) (node (node (lf 7822230220957885309074) (lf 918817893578801176) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148162708) (lf 7896125292435443646508) (lf 12148162708) (lf 12148162708)) (node (lf 15101272217) (lf 131949851967560) (lf 15101272217) (lf 15101272217)) (node (lf 3178809) (lf 8191264170624869285896) (lf 3178809) (lf 3178809))) (node (node (lf 121506572230805) (lf 810733703289798684) (lf 121506572230805) (lf 121506572230805)) (node (lf 105565935550638) (lf 918833286741590068) (lf 105565935550638) (lf 105565935550638)) (node (lf 13208400242012121219110) (lf 131948912345178) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178857) (lf 8781695095570539806740) (lf 3178857) (lf 3178857)))) (node (node (node (lf 188423) (lf 102261695397895) (lf 7969903260431649685546) (lf 188423)) (node (lf 92919941079177) (lf 100066833236022) (lf 92919941079177) (lf 92919941079177)) (node (lf 990906280989769924) (lf 8265105215404137693238) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 974931) (lf 1130511268944838682) (lf 974931) (lf 974931))) (node (node (lf 1187977) (lf 774702704831594520) (lf 1187977) (lf 1187977)) (node (lf 62126769446929) (lf 1035951070872649824) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311307530389) (lf 8486466149786613104704) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244301) (lf 1130534363252768862) (lf 3244301) (lf 3244301))) (node (node (lf 963870386017198226) (lf 1008889885857890328) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 855784546461073558) (lf 94565114265644) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825498701911) (lf 112158642569292) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457347) (lf 7231790286609372577804) (lf 3457347) (lf 3457347))) (node (node (lf 15100780689) (lf 1035913683047874588) (lf 15100780689) (lf 15100780689)) (node (lf 14161633475) (lf 8855401024664405458996) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 126450951569508) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539315) (lf 7231979443291280621590) (lf 3539315) (lf 3539315)))) (node (node (node (lf 221195) (lf 1008922874092453972) (lf 7969876249829001691198) (lf 221195)) (node (lf 58827831877675) (lf 918839888374759488) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695947) (lf 100062672486454) (lf 1695947) (lf 1695947)) (node (lf 2023543) (lf 1130500274633703462) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 8855247886883911794712) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607917) (lf 810742496966901804) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856315822102) (lf 1035933474525855808) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3227927) (lf 6124994647185017716744) (lf 3227927) (lf 3227927))) (node (node (lf 119307280507029) (lf 1035911485635477528) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638576050203) (lf 7527091336166825705524) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 1035944469373681748) (lf 1843297) (lf 1843297)) (node (lf 3375445) (lf 7453232280287582666764) (lf 3375445) (lf 3375445))) (node (node (lf 6644097059) (lf 8486511165991677591580) (lf 6644097059) (lf 6644097059)) (node (lf 116561454579844) (lf 98964503035956) (lf 116561454579844) (lf 116561454579844)) (node (lf 925803) (lf 1130496974085505032) (lf 925803) (lf 925803)) (node (lf 963853892469833752) (lf 8781587010278994346006) (lf 963853892469833752) (lf 963853892469833752)))))) (node (node (node (node (node (lf 286725) (lf 1008892087766876188) (lf 6272640667264605274138) (lf 286725)) (node (lf 11476983971) (lf 1080949679992897564) (lf 11476983971) (lf 11476983971)) (node (lf 14362984642) (lf 1080962875072053300) (lf 14362984642) (lf 14362984642)) (node (lf 925773) (lf 1130522262853320712) (lf 925773) (lf 925773))) (node (node (lf 1400971) (lf 117657073172566) (lf 8781560010671462629438) (lf 1400971)) (node (lf 90068884532266470469812234) (lf 105564391374912) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040845519) (lf 1080963973644107830) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 1130522264866586662) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 7822239225953552613400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7084346957107568115856) (lf 810742499382820908) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16577667287) (lf 1080969472141819968) (lf 16577667287) (lf 16577667287)) (node (lf 3244315) (lf 8559964864919107715080) (lf 3244315) (lf 3244315))) (node (node (lf 119307280490633) (lf 810740302372831260) (lf 119307280490633) (lf 119307280490633)) (node (lf 1414162721943142426) (lf 819754094939258932) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 193520556769360) (lf 8855473099850629562452) (lf 193520556769360) (lf 193520556769360)) (node (lf 3539285) (lf 7674755338759085572108) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597579) (lf 819749699509993516) (lf 7453367401470543560740) (lf 1597579)) (node (lf 99517145063557) (lf 94569275097132) (lf 99517145063557) (lf 99517145063557)) (node (lf 12101532535098123517960) (lf 864791191127326774) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13503584177088541573198) (lf 1130485979774369812) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 7527046286980775231620) (lf 131950724382826) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288703013) (lf 112161461059660) (lf 3288703013) (lf 3288703013)) (node (lf 123709085573325) (lf 102261695660090) (lf 123709085573325) (lf 123709085573325)) (node (lf 2048220) (lf 1130517867491098672) (lf 2048220) (lf 2048220))) (node (node (lf 99516339658901) (lf 8486367048604578218008) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388643) (lf 837764095402262572) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332377) (lf 123152013983816) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162411) (lf 7231979435594699227144) (lf 3162411) (lf 3162411))) (node (node (lf 85772310036618) (lf 7084360458003596869660) (lf 85772310036618) (lf 85772310036618)) (node (lf 69823216705567) (lf 864790092957876276) (lf 69823216705567) (lf 69823216705567)) (node (lf 6778806309) (lf 1080981565830103126) (lf 6778806309) (lf 6778806309)) (node (lf 3408225) (lf 7453277320681902964756) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9463472261) (lf 98965375500340) (lf 7674755353052736733222) (lf 9463472261)) (node (lf 100617059377319) (lf 98967321657396) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388921925) (lf 8855355989767643299894) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584161841) (lf 1130507970141470742) (lf 7584161841) (lf 7584161841))) (node (node (lf 1187857) (lf 954855490180513816) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 1035945573314510934) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 8855355995265201438784) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 1130522267282505802) (lf 3318163) (lf 3318163))) (node (node (lf 30238650343447) (lf 954846689926742040) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309031) (lf 7896161321232462676012) (lf 4228309031) (lf 4228309031)) (node (lf 15101305045) (lf 8265105227498765598796) (lf 15101305045) (lf 15101305045)) (node (lf 3391803) (lf 8781587002582412951560) (lf 3391803) (lf 3391803))) (node (node (lf 990878240020267148) (lf 8264961085922410414108) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953567408) (lf 954862083089530932) (lf 12953567408) (lf 12953567408)) (node (lf 131407277777063) (lf 131948912394330) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244399) (lf 7453223278585886048278) (lf 3244399) (lf 3244399)))) (node (node (node (lf 79791760533807327459983364) (lf 105560230330375) (lf 7969849220534656024624) (lf 79791760533807327459983364)) (node (lf 97318121808009) (lf 864793394311331898) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695823) (lf 1008906378532306998) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 1130531060154433562) (lf 2056439) (lf 2056439))) (node (node (lf 14027202705) (lf 6715425574329711493144) (lf 14027202705) (lf 14027202705)) (node (lf 1369155863667154960) (lf 11275157604) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 121510330671253) (lf 105560230543424) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244303) (lf 6493884492663606050824) (lf 3244303) (lf 3244303))) (node (node (lf 1677910037) (lf 83571340165144) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 94565114347564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451407) (lf 112158642618444) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490121) (lf 8559955859918876213260) (lf 3490121) (lf 3490121))) (node (node (lf 15101075601) (lf 8486457122796149047324) (lf 15101075601) (lf 15101075601)) (node (lf 55531042021443) (lf 98963160776756) (lf 55531042021443) (lf 55531042021443)) (node (lf 1621357445551800392) (lf 131949851967588) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3416479) (lf 8781505945485701529622) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 94569274638343) (lf 7453250302382673575962) (lf 155659)) (node (lf 15235113123) (lf 1035913684658733084) (lf 15235113123) (lf 15235113123)) (node (lf 126458200178882) (lf 837769592289312822) (lf 126458200178882) (lf 126458200178882)) (node (lf 630829) (lf 1130485979237498892) (lf 630829) (lf 630829))) (node (node (lf 42334217805837) (lf 7114276871) (lf 8560226106682844512324) (lf 42334217805837)) (node (lf 837765199746654370) (lf 105564391587904) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 53331750412361) (lf 864793389076840506) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023607) (lf 1130500274902138922) (lf 2023607) (lf 2023607))) (node (node (lf 46731190542357) (lf 819738701776470040) (lf 46731190542357) (lf 46731190542357)) (node (lf 8855301943827497287824) (lf 7527091331768779194412) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16577716439) (lf 1080976068271767624) (lf 16577716439) (lf 16577716439)) (node (lf 3440925) (lf 6272631650169745866760) (lf 3440925) (lf 3440925))) (node (node (lf 32437673631771) (lf 954855490448949276) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998078634) (lf 819754096684089396) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305049) (lf 1080980467258097748) (lf 15101305049) (lf 15101305049)) (node (lf 3473751) (lf 8781559983183671934988) (lf 3473751) (lf 3473751)))) (node (node (node (lf 873787397950750852) (lf 918828891312324652) (lf 7453250308979743342630) (lf 873787397950750852)) (node (lf 774711505958748292) (lf 94569275310124) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 58829979623499) (lf 954863182198407222) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192058031) (lf 1130496974890811412) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 647185) (lf 702645110793535512) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 1080976072030158924) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898670284) (lf 102261695742010) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1720444884563640382) (lf 1130534360165761072) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 117110136316053) (lf 963853888912949272) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 864785693166534700) (lf 1482805) (lf 1482805)) (node (lf 14564384981) (lf 131948912345160) (lf 14564384981) (lf 14564384981)) (node (lf 3309867) (lf 7674728314962298044424) (lf 3309867) (lf 3309867))) (node (node (lf 1286173) (lf 7896017197248293535772) (lf 1286173) (lf 1286173)) (node (lf 11732696719070832541726) (lf 98962757976116) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 13134550210374361710628) (lf 1080981566769725526) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391845) (lf 7453367392674450538516) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10000375941) (lf 918834388870463542) (lf 8781559997477323096102) (lf 10000375941)) (node (lf 127005875364007) (lf 864791195288076342) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 8265096208204882935862) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507191877809) (lf 1130525562327777302) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473609) (lf 92369178099736) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 123156577386586) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 954868680830386240) (lf 1744981) (lf 1744981)) (node (lf 3211529) (lf 1130522267685158992) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546404981246148614) (lf 954846692342661144) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642841255) (lf 954857686116761644) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832803997) (lf 112156897656908) (lf 14832803997) (lf 14832803997)) (node (lf 3211583) (lf 5534689831825006821388) (lf 3211583) (lf 3211583))) (node (node (lf 4228112407) (lf 819740902544556060) (lf 4228112407) (lf 4228112407)) (node (lf 1614019) (lf 8855392017465150701620) (lf 1614019) (lf 1614019)) (node (lf 15504007335) (lf 123152416669792) (lf 15504007335) (lf 15504007335)) (node (lf 3342703) (lf 8560036930209727168534) (lf 3342703) (lf 3342703)))) (node (node (node (lf 92919001325701) (lf 6711476235) (lf 7969903263730184568880) (lf 92919001325701)) (node (lf 792726454291169416) (lf 1008908582387449914) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6375989323) (lf 1080963973643976758) (lf 6375989323) (lf 6375989323)) (node (lf 2056419) (lf 1130500274499485732) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 7822230218754297856024) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783081) (lf 126455112515686) (lf 106114751783081) (lf 106114751783081)) (node (lf 990909030104334484) (lf 8486511185782886891584) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3178773) (lf 5534689829625983565832) (lf 3178773) (lf 3178773))) (node (node (lf 5972893719) (lf 8855446045267516456984) (lf 5972893719) (lf 5972893719)) (node (lf 4362510361) (lf 8855473077860397006892) (lf 4362510361) (lf 4362510361)) (node (lf 105785658228184424395685918) (lf 963886876946251860) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260747) (lf 6493929530858903093260) (lf 3260747) (lf 3260747))) (node (node (lf 123158188490896) (lf 8265105201110486532124) (lf 123158188490896) (lf 123158188490896)) (node (lf 55531042086981) (lf 8486511179185817124916) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257833) (lf 131949851967594) (lf 15638257833) (lf 15638257833)) (node (lf 3441023) (lf 8560172038198548529174) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548899) (lf 102265856811066) (lf 7674755346455666966554) (lf 548899)) (node (lf 55528894275589) (lf 837764099965665324) (lf 55528894275589) (lf 55528894275589)) (node (lf 57730333745221) (lf 837769594705231926) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856929871) (lf 1130496974353940492) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 95118293082253) (lf 123154631311456) (lf 7969930299621600002122) (lf 95118293082253)) (node (lf 837765199679471754) (lf 11275026504) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192781) (lf 918836583665827898) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577798361) (lf 1130517867088445482) (lf 16577798361) (lf 16577798361))) (node (node (lf 83417800140907063963435012) (lf 819738703521300504) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 8264961094718503436332) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 116555346772040) (lf 1777753) (lf 1777753)) (node (lf 3227941) (lf 7453232278088559411208) (lf 3227941) (lf 3227941))) (node (node (lf 32437673615379) (lf 92369446535196) (lf 32437673615379) (lf 32437673615379)) (node (lf 1564735) (lf 7822284277342989189172) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 117654858448982) (lf 6913040483) (lf 6913040483)) (node (lf 3440987) (lf 7674521155976508391444) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483101701) (lf 94567328858156) (lf 7453340380972290916390) (lf 2483101701)) (node (lf 1368103) (lf 98967321378868) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 100062672257078) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436039342) (lf 1130517865612050452) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 9961593097067841011718) (lf 8855139800492854706200) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 96768634470564) (lf 116559507652692) (lf 96768634470564) (lf 96768634470564)) (node (lf 1080987069898670224) (lf 102263037968442) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3187075) (lf 1130522266477199422) (lf 3187075) (lf 3187075))) (node (node (lf 117110136283269) (lf 83569997840408) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387137825643986964) (lf 94564711465004) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14564384921) (lf 126452293746760) (lf 14564384921) (lf 14564384921)) (node (lf 3309873) (lf 8781532959386884407304) (lf 3309873) (lf 3309873))) (node (node (lf 10537361557) (lf 8486313007608072929308) (lf 10537361557) (lf 10537361557)) (node (lf 864796144299327662) (lf 7822338320538517733428) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 13208400242012188368994) (lf 1080987063388209242) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3424615) (lf 7969903248337021779988) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221666949) (lf 918836587893719098) (lf 7969849217236121141290) (lf 13221666949)) (node (lf 1035927981531660455) (lf 963870387090407478) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912724033677) (lf 8855392018564662329398) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507124760752) (lf 1130496975293464602) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1187981) (lf 92369178312728) (lf 1187981) (lf 1187981)) (node (lf 35737416605713) (lf 131952670539866) (lf 35737416605713) (lf 35737416605713)) (node (lf 1531272257522515988) (lf 954868682575216704) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326217) (lf 1130525566756962392) (lf 3326217) (lf 3326217))) (node (node (lf 118209782145171) (lf 8486466127796380549144) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 963864884968865836) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034775) (lf 1035940071327170636) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326271) (lf 6272559594774731063308) (lf 3326271) (lf 3326271))) (node (node (lf 12953297049) (lf 954848888547246108) (lf 12953297049) (lf 12953297049)) (node (lf 1663171) (lf 963869283015376948) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266394278) (lf 1080987063388291168) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424627) (lf 8191120063133374562326) (lf 3424627) (lf 3424627)))) (node (node (node (lf 92369178402948) (lf 112159514984524) (lf 8191291214212866113584) (lf 92369178402948)) (node (lf 1044931881915957384) (lf 1080966176425508922) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1712335) (lf 8855446061760190873654) (lf 1712335) (lf 1712335)) (node (lf 1859763) (lf 1130525563267301412) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 810731502521712664) (lf 10403094675) (lf 10403094675)) (node (lf 97318390276241) (lf 6715425585324827770924) (lf 97318390276241) (lf 97318390276241)) (node (lf 12618104422856315822162) (lf 105560230625344) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3293461) (lf 7674512142180183867400) (lf 3293461) (lf 3293461))) (node (node (lf 5972893705) (lf 1080947480969642008) (lf 5972893705) (lf 5972893705)) (node (lf 171528109342744) (lf 6863008549512073887796) (lf 171528109342744) (lf 171528109342744)) (node (lf 15034212558) (lf 116556688998484) (lf 15034212558) (lf 15034212558)) (node (lf 3211601) (lf 7453178237092054122508) (lf 3211601) (lf 3211601))) (node (node (lf 2885984291) (lf 1008892084881145884) (lf 2885984291) (lf 2885984291)) (node (lf 116561924366530) (lf 1035926877187637300) (lf 116561924366530) (lf 116561924366530)) (node (lf 7181262891) (lf 1130488177992351752) (lf 7181262891) (lf 7181262891)) (node (lf 774702708119928856) (lf 8560199059796312801302) (lf 774702708119928856) (lf 774702708119928856))))) (node (node (node (node (lf 1335429) (lf 11275157511) (lf 7453250307880231714852) (lf 1335429)) (node (lf 95119098552483) (lf 954857690277511212) (lf 95119098552483) (lf 95119098552483)) (node (lf 48933703852041) (lf 864791190053584950) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076833871) (lf 1130517865075179532) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 6346382602072256233604) (lf 131950724382820) (lf 8781623070961850581072) (lf 6346382602072256233604)) (node (lf 3288703019) (lf 11275157576) (lf 3288703019) (lf 3288703019)) (node (lf 101553901283135817486237712) (lf 954865384040333370) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16510681304) (lf 1130534359763107882) (lf 16510681304) (lf 16510681304))) (node (node (lf 99516071190675) (lf 7822284261949826400280) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550840499) (lf 819749698637578284) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348809) (lf 1080981565829988424) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227943) (lf 7231889363602151653384) (lf 3227943) (lf 3227943))) (node (node (lf 85232590831888008332066826) (lf 8264916049926136627228) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356211743) (lf 864790091213045812) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007363) (lf 8486511197877514797142) (lf 15504007363) (lf 15504007363)) (node (lf 3293535) (lf 7969732111551181389844) (lf 3293535) (lf 3293535)))) (node (node (node (lf 4630618117) (lf 94567328989228) (lf 8781505954281794551846) (lf 4630618117)) (node (lf 1324114369164140550) (lf 98967321526324) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 927853687049044106) (lf 8265060179407863906358) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584210993) (lf 1130493676490096662) (lf 7584210993) (lf 7584210993))) (node (node (lf 1433739) (lf 819747501359153176) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 116559507865684) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 1035933474257174592) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 1130514570298343492) (lf 3252619) (lf 3252619))) (node (node (lf 7822230218758660702340) (lf 8486421091800106762264) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517749035156) (lf 918828888695078956) (lf 99517749035156) (lf 99517749035156)) (node (lf 1008925627905638552) (lf 954875277900152908) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3227961) (lf 8781559980984648679432) (lf 3227961) (lf 3227961))) (node (node (lf 10537312397) (lf 7084369465202851627036) (lf 10537312397) (lf 10537312397)) (node (lf 105015844192430) (lf 8486421107193269551156) (lf 105015844192430) (lf 105015844192430)) (node (lf 131407277777123) (lf 8456536154) (lf 131407277777123) (lf 131407277777123)) (node (lf 3228009) (lf 7453178242589612261398) (lf 3228009) (lf 3228009)))) (node (node (node (lf 319495) (lf 102261695397899) (lf 8191264189316566958122) (lf 319495)) (node (lf 128104447402149) (lf 1035927981128466486) (lf 128104447402149) (lf 128104447402149)) (node (lf 936861435992506508) (lf 963870382527004726) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974899) (lf 1130514567479771162) (lf 974899) (lf 974899))) (node (node (lf 11879456905) (lf 8264916047727113371672) (lf 11879456905) (lf 11879456905)) (node (lf 1369129474381414416) (lf 123156577468512) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 121510330785989) (lf 963875880487796800) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260685) (lf 1130534363923857512) (lf 3260685) (lf 3260685))) (node (node (lf 117659959230615) (lf 83569595334680) (lf 117659959230615) (lf 117659959230615)) (node (lf 1107989974220161190) (lf 1008900881242652716) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332690001951) (lf 1035940071595622476) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178821) (lf 7453151215494289850380) (lf 3178821) (lf 3178821))) (node (node (lf 15101075613) (lf 8486421093999130017820) (lf 15101075613) (lf 15101075613)) (node (lf 1613893) (lf 963869284760207412) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 1080990361923141732) (lf 62129454243913) (lf 62129454243913)) (node (lf 3252619) (lf 7453340372176197894166) (lf 3252619) (lf 3252619)))) (node (node (node (lf 352267) (lf 116557561495636) (lf 7674755366246876266558) (lf 352267)) (node (lf 58827831861283) (lf 954868685393788992) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966972619) (lf 1080963973644058678) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 1130507971215212582) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 810731504266543128) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 8264952087519248678956) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564384979) (lf 8855473088855513284672) (lf 14564384979) (lf 14564384979)) (node (lf 3277079) (lf 7010438362724686807048) (lf 3277079) (lf 3277079))) (node (node (lf 10268893321) (lf 1080947480969691160) (lf 10268893321) (lf 10268893321)) (node (lf 32439015923739) (lf 7822239241346715402292) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690018385) (lf 116555346903124) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391829) (lf 7453250294686092181516) (lf 3391829) (lf 3391829))) (node (node (lf 11208532131) (lf 8855446047466539712540) (lf 11208532131) (lf 11208532131)) (node (lf 116561924366468) (lf 1035926877456089140) (lf 116561924366468) (lf 116561924366468)) (node (lf 876645) (lf 1130500272620437512) (lf 876645) (lf 876645)) (node (lf 83572212662296) (lf 8781623039076013375510) (lf 83572212662296) (lf 83572212662296)))))) (node (node (node (node (node (lf 548869) (lf 85771235917852) (lf 7453232287984164061210) (lf 548869)) (node (lf 12013854883) (lf 85770363502620) (lf 12013854883) (lf 12013854883)) (node (lf 15436726466) (lf 7084387493895012302902) (lf 15436726466) (lf 15436726466)) (node (lf 925741) (lf 1130525561388253192) (lf 925741) (lf 925741))) (node (node (lf 1663115) (lf 117657073336406) (lf 7969930293024530235454) (lf 1663115)) (node (lf 10994736881380117200906) (lf 1035933478686605376) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1712209) (lf 100064014712886) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 1130525563401519142) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 7896026202248525037592) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497320616) (lf 6863008545114027376684) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14564384919) (lf 963882476215304264) (lf 14564384919) (lf 14564384919)) (node (lf 3277083) (lf 8781325793804024987656) (lf 3277083) (lf 3277083))) (node (node (lf 14563877001) (lf 819747501627588636) (lf 14563877001) (lf 14563877001)) (node (lf 105015911276715) (lf 8486322028001467220020) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025179345) (lf 1035944470984310868) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359063) (lf 7969903243938975268876) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335443) (lf 837764092583575559) (lf 7674755351953225105444) (lf 1335443)) (node (lf 99517413499013) (lf 1035922483570327596) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532535098593320968) (lf 8855301946572114755638) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 13503584177088541540430) (lf 1130488178797658132) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 139275) (lf 9329164394) (lf 139275) (lf 139275)) (node (lf 3288702989) (lf 1008918477992099916) (lf 3288702989) (lf 3288702989)) (node (lf 132505178595533) (lf 1080966172667232314) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826975227999) (lf 1130522265537675312) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 117108525703317) (lf 8855301930079440338968) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388627) (lf 837764095804915756) (lf 12282388627) (lf 12282388627)) (node (lf 48933972287513) (lf 1080987063388209224) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195179) (lf 7453340364479616499720) (lf 3195179) (lf 3195179))) (node (node (lf 102265051635850) (lf 810733699665920028) (lf 102265051635850) (lf 102265051635850)) (node (lf 11732417495893935570974) (lf 918833285130944564) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 7047258181) (lf 117656200708182) (lf 7047258181) (lf 7047258181)) (node (lf 3440993) (lf 7969786154746709934100) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000343173) (lf 837769590141796359) (lf 7969903258232626429990) (lf 10000343173)) (node (lf 127005338443943) (lf 1080962877890625588) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436448843) (lf 918834387998048310) (lf 5436448843) (lf 5436448843)) (node (lf 62129454063665) (lf 1130514567211335702) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1140957193) (lf 963862689435271192) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 117659019329622) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 7896161332227578953792) (lf 14295916691) (lf 14295916691)) (node (lf 3350935) (lf 1130525565817438282) (lf 3350935) (lf 3350935))) (node (node (lf 47832447000599) (lf 954846690597830680) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309015) (lf 954857685043019820) (lf 4228309015) (lf 4228309015)) (node (lf 15101305037) (lf 963882477154910284) (lf 15101305037) (lf 15101305037)) (node (lf 3506491) (lf 8191327221019652587528) (lf 3506491) (lf 3506491))) (node (node (lf 2080595991) (lf 819740900799725596) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 8265096207105371308084) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 8456585306) (lf 16577798375) (lf 16577798375)) (node (lf 3260783) (lf 7453232285785140805654) (lf 3260783) (lf 3260783)))) (node (node (node (lf 9740205138888510980100) (lf 112159514787912) (lf 7453367408067613327408) (lf 9740205138888510980100)) (node (lf 128104984289445) (lf 102265856262202) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436465227) (lf 100062269751350) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 1130534358689366042) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 7084360455804573614104) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 131952670539876) (lf 97318524526761) (lf 97318524526761)) (node (lf 990910679573217476) (lf 1080969471202115648) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3260687) (lf 7231754255613330292744) (lf 3260687) (lf 3260687))) (node (node (lf 48929945346069) (lf 1008889886126374936) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362526773) (lf 1080958476085919788) (lf 4362526773) (lf 4362526773)) (node (lf 69825364451359) (lf 963886875201421396) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162443) (lf 8781316788803793485836) (lf 3162443) (lf 3162443))) (node (node (lf 105563586494608) (lf 8855392004271011168284) (lf 105563586494608) (lf 105563586494608)) (node (lf 46734412161093) (lf 1080962874132348980) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621357445551784008) (lf 1080990361923174502) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3359103) (lf 7453367393773962166294) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 286731) (lf 94569274638347) (lf 7453277323980437848090) (lf 286731)) (node (lf 8338730055520019054755) (lf 1080949680932519964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 837769592960401462) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 1130488178260787212) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 9329000538) (lf 8191327254005001420868) (lf 80999653353768227677749252)) (node (lf 783720904639398026) (lf 112161460944968) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62127843434569) (lf 864793389747929146) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577781975) (lf 1130507971483648042) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801155093) (lf 8486322012608304431128) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855301943827363070096) (lf 7822239236948668891180) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14967038103) (lf 112158642372680) (lf 14967038103) (lf 14967038103)) (node (lf 3522845) (lf 6493992579054663139336) (lf 3522845) (lf 3522845))) (node (node (lf 50029859676187) (lf 963862689703706652) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004372998078618) (lf 7822257255745224917044) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305041) (lf 1008923970718351446) (lf 15101305041) (lf 15101305041)) (node (lf 3490135) (lf 5682272796012252938260) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1089541) (lf 954857688331354156) (lf 7231916401692590342182) (lf 1089541)) (node (lf 810740302977712260) (lf 819754099502661684) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 58829979639883) (lf 100061598515254) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957436235982) (lf 1130500273425743892) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 253963) (lf 8264843990133075312664) (lf 253963) (lf 253963)) (node (lf 95119232770189) (lf 963886879764824148) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322190992) (lf 102263037919290) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884563509310) (lf 1130511271360757822) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 99516339626117) (lf 1008889885857742872) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187621) (lf 864785693569187884) (lf 3557187621) (lf 3557187621)) (node (lf 119311441764505) (lf 8456536136) (lf 119311441764505) (lf 119311441764505)) (node (lf 3178801) (lf 7969876220142187741192) (lf 3178801) (lf 3178801))) (node (node (lf 15944730714125) (lf 810733700873879580) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405495) (lf 1035926877187407924) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892455) (lf 123152013983834) (lf 1892455) (lf 1892455)) (node (lf 3457381) (lf 7674728321559367811092) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074117765) (lf 100064886997046) (lf 7969930279830390702118) (lf 11074117765)) (node (lf 819750800968704162) (lf 100066833006646) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 114912724082885) (lf 954863183272247350) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789224625) (lf 1130534358420930582) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5435957257) (lf 1035920283473330200) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 11275108442) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 8486457142587358347328) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227913) (lf 1130525566220091472) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279848181766) (lf 963853889181499416) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642841239) (lf 8855392013067104190508) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832738461) (lf 112158642487372) (lf 14832738461) (lf 14832738461)) (node (lf 3244351) (lf 5682263784414951669772) (lf 3244351) (lf 3244351))) (node (node (lf 6375596055) (lf 8264979100320919928860) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 954862085505450036) (lf 13624713411) (lf 13624713411)) (node (lf 16577847527) (lf 1080987063388242016) (lf 16577847527) (lf 16577847527)) (node (lf 3482023) (lf 6494019608349008805910) (lf 3482023) (lf 3482023)))) (node (node (node (lf 756688309946753156) (lf 9328951368) (lf 8191264192615101841456) (lf 756688309946753156)) (node (lf 1044931881915957412) (lf 102265856491578) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449731147) (lf 100064014581814) (lf 7449731147) (lf 7449731147)) (node (lf 2056403) (lf 1130507971080994852) (lf 2056403) (lf 2056403))) (node (node (lf 3422773267) (lf 7896017195049270280216) (lf 3422773267) (lf 3422773267)) (node (lf 132503030849705) (lf 131952670539882) (lf 132503030849705) (lf 132503030849705)) (node (lf 990910679573102740) (lf 8855446067257749012544) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3195157) (lf 7010429355525432049672) (lf 3195157) (lf 3195157))) (node (node (lf 1677893641) (lf 1008889887871205400) (lf 1677893641) (lf 1677893641)) (node (lf 1405158271735988248) (lf 1080958476085968940) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 105785658223678075989245982) (lf 116554944168020) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293515) (lf 7231799293808627335180) (lf 3293515) (lf 3293515))) (node (node (lf 123158188458128) (lf 963856088875843612) (lf 123158188458128) (lf 123158188458128)) (node (lf 97926681079912863791333380) (lf 1008905279691817012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175145129) (lf 1130480481410842632) (lf 16175145129) (lf 16175145129)) (node (lf 3473791) (lf 8781532967083465801750) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11275427930) (lf 7969903251635556663322) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 864785697729937452) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166948361) (lf 7527136373262611120182) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574823) (lf 1130500272888872972) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112711552868493) (lf 123154631475296) (lf 8191327257303536304202) (lf 112711552868493)) (node (lf 1417261) (lf 123156577386568) (lf 1417261) (lf 1417261)) (node (lf 62128917192777) (lf 102260621770810) (lf 62128917192777) (lf 62128917192777)) (node (lf 16510681304) (lf 1130522265135022122) (lf 16510681304) (lf 16510681304))) (node (node (lf 83418980732527781374738436) (lf 837753099614896152) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959840803) (lf 819749696892747820) (lf 3959840803) (lf 3959840803)) (node (lf 53332287348821) (lf 1080980466318344264) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309861) (lf 7674593206973476683784) (lf 3309861) (lf 3309861))) (node (node (lf 50031738740763) (lf 1035920283741765660) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 7896071253637961613364) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 1080981565830021206) (lf 7181492323) (lf 7181492323)) (node (lf 3490139) (lf 7969669061156398088212) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 1008900883859898412) (lf 7969849215037097885734) (lf 4630585349)) (node (lf 56628540137507) (lf 918833291304992820) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291233317385855918090) (lf 7822338321638029361206) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1080995317645164718) (lf 1130525562193559572) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187979) (lf 702645113209454616) (lf 1187979) (lf 1187979)) (node (lf 96768634470540) (lf 1035944473802883156) (lf 96768634470540) (lf 96768634470540)) (node (lf 1080987069898653840) (lf 1080966173606936634) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3195139) (lf 1130525565012131902) (lf 3195139) (lf 3195139))) (node (node (lf 6641530511650192507012) (lf 83571340017688) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 1035922479140896812) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272277) (lf 131948912394312) (lf 15101272277) (lf 15101272277)) (node (lf 3391797) (lf 7674755336560062316552) (lf 3391797) (lf 3391797))) (node (node (lf 10537361549) (lf 810733701947621404) (lf 10537361549) (lf 10537361549)) (node (lf 105565935583414) (lf 7896125296833490157620) (lf 105565935583414) (lf 105565935583414)) (node (lf 13208400238713586335782) (lf 126450683117658) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3457383) (lf 8191327227616722354196) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221798021) (lf 102263910252602) (lf 7453367404769078444074) (lf 13221798021)) (node (lf 1035927981531652258) (lf 100066833154102) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 121510062301325) (lf 954863185017077814) (lf 121510062301325) (lf 121510062301325)) (node (lf 1085498367650955440) (lf 1130500273828397082) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11879456909) (lf 6641602569237720039448) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 11275321434) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531270608053633044) (lf 963875879414054976) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178765) (lf 1130534362850115672) (lf 3178765) (lf 3178765))) (node (node (lf 100065759912082) (lf 8855401009271242670104) (lf 100065759912082) (lf 100065759912082)) (node (lf 135802505322647) (lf 8486466138791496826924) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701915) (lf 112157300392012) (lf 69825498701915) (lf 69825498701915)) (node (lf 3350935) (lf 6493920523659648335884) (lf 3350935) (lf 3350935))) (node (node (lf 15100780697) (lf 1008892084880998428) (lf 15100780697) (lf 15100780697)) (node (lf 1728707) (lf 8486466143189543338036) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 123153758896224) (lf 1908841) (lf 1908841)) (node (lf 3473779) (lf 7453277321781414592534) (lf 3473779) (lf 3473779)))) (node (node (node (lf 92369178460297) (lf 1080976068271767559) (lf 7453367415764194721854) (lf 92369178460297)) (node (lf 1044931881915941000) (lf 102265856704570) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14966989007) (lf 1008906380545622070) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 1130534359360454692) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 8486313005409049673752) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833321) (lf 810742495758942252) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151126) (lf 1080969471202197568) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162391) (lf 7969660047360073564168) (lf 3162391) (lf 3162391))) (node (node (lf 10268893333) (lf 83571340247064) (lf 10268893333) (lf 10268893333)) (node (lf 171528109326360) (lf 7084369478396991160372) (lf 171528109326360) (lf 171528109326360)) (node (lf 123160269340878) (lf 1008922871475208276) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244369) (lf 7453223273088327909388) (lf 3244369) (lf 3244369))) (node (node (lf 2886000675) (lf 1035913683048022044) (lf 2886000675) (lf 2886000675)) (node (lf 954875284410613892) (lf 98963160858676) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076604459) (lf 1130493675550572552) (lf 61030076604459) (lf 61030076604459)) (node (lf 837753102903230488) (lf 7969930271034297679894) (lf 837753102903230488) (lf 837753102903230488))))) (node (node (node (node (lf 1597573) (lf 11275157515) (lf 7453277329477995986980) (lf 1597573)) (node (lf 99517145063587) (lf 963864889532268588) (lf 99517145063587) (lf 99517145063587)) (node (lf 57729796874249) (lf 8265006136212335362102) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438324303) (lf 1130525561656688652) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7526974222789667537028) (lf 9329164388) (lf 8781650096957661364312) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 131952670539848) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298487312) (lf 963872581550260282) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1900760) (lf 1130507971886301232) (lf 1900760) (lf 1900760))) (node (node (lf 117108257235091) (lf 864774697379168280) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170915) (lf 7084387488397454164012) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348761) (lf 117656200593480) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260711) (lf 7453250292487068925960) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897477251082) (lf 774704904525938716) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956087) (lf 8486367063997741006900) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 8855446079352376918102) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 7453232284685629177876) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 94567329153068) (lf 7453367402570055188518) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 1008905283852566580) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113263389532298) (lf 918834386253217846) (lf 113263389532298) (lf 113263389532298)) (node (lf 62129856913489) (lf 1130494776001740822) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1695883) (lf 837761899868667928) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 117659019198550) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 105560230395968) (lf 6107619411) (lf 6107619411)) (node (lf 3260675) (lf 1130525565414785092) (lf 3260675) (lf 3260675))) (node (node (lf 7822230220957683957892) (lf 918817893981454360) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148048020) (lf 8486421102795223040044) (lf 12148048020) (lf 12148048020)) (node (lf 52232909840411) (lf 8486457149184428113996) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277113) (lf 7969930263337716285448) (lf 3277113) (lf 3277113))) (node (node (lf 14832345237) (lf 819740898920677404) (lf 14832345237) (lf 14832345237)) (node (lf 1581121) (lf 918833287144243252) (lf 1581121) (lf 1581121)) (node (lf 15638257891) (lf 126450951569498) (lf 15638257891) (lf 15638257891)) (node (lf 3309929) (lf 8191048005539336503318) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122313) (lf 102263910383674) (lf 8560199070791429079082) (lf 1122313)) (node (lf 97318121824393) (lf 100066833285174) (lf 97318121824393) (lf 97318121824393)) (node (lf 990906280989769868) (lf 8486466144289054965814) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 811091) (lf 1130517866014703642) (lf 811091) (lf 811091))) (node (node (lf 14026940553) (lf 774702705502683160) (lf 14026940553) (lf 14026940553)) (node (lf 1369155863667154988) (lf 1080987067146436704) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 121510599237829) (lf 1008911876090445888) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293453) (lf 5460866824533992112136) (lf 3293453) (lf 3293453))) (node (node (lf 117659959222418) (lf 1035911484024766488) (lf 117659959222418) (lf 117659959222418)) (node (lf 1107989974220161174) (lf 1008900881645305900) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 69825498701855) (lf 8855473095452583051340) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227973) (lf 7674512144379207122956) (lf 3227973) (lf 3227973))) (node (node (lf 12953264273) (lf 954848888949997596) (lf 12953264273) (lf 12953264273)) (node (lf 46734143692867) (lf 1008905279020679220) (lf 46734143692867) (lf 46734143692867)) (node (lf 1621357445551800420) (lf 126452293746788) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3449251) (lf 7969849206241004863510) (lf 3449251) (lf 3449251)))) (node (node (node (lf 614411) (lf 117657073041494) (lf 7969903271426765963326) (lf 614411)) (node (lf 10994520700901422022666) (lf 963875884648546368) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 16040714443) (lf 100064014663734) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 1130511269750145062) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 6863008534118911098904) (lf 14161207443) (lf 14161207443)) (node (lf 106114751733905) (lf 810742497637990444) (lf 106114751733905) (lf 106114751733905)) (node (lf 119311441748119) (lf 1035933475868033088) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293463) (lf 7453160220494521352200) (lf 3293463) (lf 3293463))) (node (node (lf 14563877015) (lf 83571340296216) (lf 14563877015) (lf 14563877015)) (node (lf 1414164371814629418) (lf 7896026217641687826484) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1585320401457315920) (lf 1080980466318475348) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424597) (lf 7453277316283856453644) (lf 3424597) (lf 3424597))) (node (node (lf 11476967587) (lf 1008892086894460956) (lf 11476967587) (lf 11476967587)) (node (lf 15503843523) (lf 8855473082258443518004) (lf 15503843523) (lf 15503843523)) (node (lf 876621) (lf 1130507969201946632) (lf 876621) (lf 876621)) (node (lf 83572212875288) (lf 8781650060673777647638) (lf 83572212875288) (lf 83572212875288)))))))
set_option maxRecDepth 524288 in
private def p41278 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c433283bd06820d84120828d1d3a46ac73380ed06e208441e3919b1d96021c875519b886220f48d642118df21ae435b86f70d6a1b5c076807d00b60844017801703ea39dc029804f04b638e47118e09018e06bc047437180b605440a484f102da466c2b94211877e016c37b86f90d6a1ae439d86b7236208c41b891af1cee084400b51b1877e19c4196833906de096c0b48e08a35f08c41b882151ced46b673386a108622c9c0c984811342076406151ab80b61a8433880830356006c07380f51c720cec0b28231029239dc37b83330d6a1cec1b751a39c9e016c05886a10ce2460c2b1918100fe14fc73380830356468c00d802701ce03d474e8e3923520efc8d583bd0682054419d86f704621ad473b871103ea0ccc01f8216a357020c35081a701620b04756918f019206dc71151a980b61a841db83b906820b2c0a88e8b234f1bfc0fb91678472260e3628720901f203c35086710cca260c1db8a158772266e16583609307266c40886a1142a28844c181a722cd203e4089193101e399a8d2c721016a1b1437451938d42464a407c6a1142a20448d18e9d1442064c4c1899b076e0d041a9880f1d15468e3508a23858e0a42407ca210d4228540c98983101a203c4088a2d016207dc11c871d0d7a1b944cd8a17077203041608ead23423b6c8c185570a7e02d45118ecb05b6034421f8a2b09523b4a8d0c665232f15d42c4869a933720344078a21145a02c41df83c303ba3ab451191870aae3b4c119d0b51db502c6350899b07720f0c0588eac845708ac00e823281631a844cd83b9077e0ef41a080af01560b7439787310d6a1ae438c86d9232e02fc14891951d3a3b6c23b847d1da63b2c0588e8b06a6393c0e38e67034e06d40db8e391c46112401c8092816302c48cfc1f70471465e8cb8e67038e072c7278edb233b143c2bc51978106465c8ccd1950aea3b6a4cdc0b10d4202f406082cb05820b1c8ca8e8b1d5a3a7476d81f70af215d4278899b076e0d0411c871f0d821bf48cc8e670356039c07d80f51c9e38e40a681672337162476b51998cca071c72785030d35266e05780ab077e465c16e8e670e5e1ad439281dd04fe065c0c6899aa32f1a840ee81a6a32b1a840e781cb1c9e399c8c9c0fb035546460ea8070a31f0b748c6c0b523171cbc8c4c7e10dc1461e06882dd0e5e1ad437080b508ce46028c2c04d0139460e2369181a20e3b2a299c66f0cca28b451088b90ac6155c50f8a230a66144a8bfc6a122fb02e41de517b859645e60fe824ea2ef199434c5175859645ce0fe8250a2e3012c85b516f9cce45b6350916b810606aa8b4c4810af1459e0c98e66a2cb19bc3328407081212042895163879a1a8c85e84070902164a8b0c6710cca0d82358c6b122c23b6c2c486650d3545865ac8b690cca158c5aa915f8a621a6a358cb5916d22d742ab8edb0d6203042ba515d8a6e1a6a8adc3b30602194c32c84790c7144a62a584e68d631ac489483bca2b314b434d5157840e082433c51558bda1a628a9c15306c145460c981b08e6f1f9439b514f824a45228a6c68309e9452618d833aa28f1a3434d51298d1a44a45b385fb16c944a68948698a28b1f9c364913d8f461602897c5e90d311ac61ca8b5d0aa644bc58b8b690ae61a4c89e86c90fce1abc358865b0cfa2d8c8a38b492292145429a88df228a452e89b8580a29344bc58b85730d261a6a8a3c52d16ca184c88f8b66a28b0c8c26a8107021e0cec57f513d96ba154c3d185810ae644bc58b8693227944fe100802ca27b145434d512fa25e0d0489f913d077544fe8a1912f227e2cb28a1c68b0a6a1a6a8a0c6810d5d44fe1b588dea27b03042bb513b863a0cea89cc57f226f1df43f287a4a26b04b419d5133897a1352898c4bb09a944be2b9855316ba0e541d78b1716d21a0435787e70d921e8c345869b0a2a16023eac7d50cc51c36386877f8fbe1dfa896c4772257038c06151298bde2892893c5e9224b1a2434c51238ef644863f48790a23f17a434b511d89ea446e3bd87878fd21e1a181c30305e2030a2d0c0270052168225bc6870a3e051c27b44ad895a02ec25b51198a32445e25d84d2a22b0e3c1c99113810a07fc163828ea223143c2848104a21f0374132806ea21b09a403a510b8a8e07a2884c33701ee04da21ec3d50879441e043847b07aa1102882c2e122071c64880c7e10e5d0e4e3508392a1ff120487ec50f0ae11d2e3f0874aa1f702ec0f450f981b6060403850f78f921bf287ac40721e716fc2e38678a1e30c7419c4203817e00b2100c201040619e2877c47b080943b60438e0721d711f422050e98d121a2c20650db81c6436a873c0db02fa079a872c4850185438e344869ca1c3119c24f45838aae160a86fc0db02fa07a286ec0db21b7061c03850d9a16a42fa86bc17721ab03cc09c50d38a8e118a868c58b08ee12d2867c6a1196943362f890cb8d121a6a864c0dd04ca01ca863c26900e54316070830aa1870474110802c887b021c23d843ca183163c35250bf9c0214fc703444f810e0f3c22750bd88ea42ee1e68406a17311d425a50b781be01ca85ac58b08ee15d2859c475080d42c606f8070889f113c239843ca15f11d420250ad8a9e1a92855c20505151eb63f287aca153151c35250a78fd21f9a852c1030349428e26284c70059428610282c504ad) (ReplayFast.packedGroup 6 0x29dc30d8a70a3a728a4516861b144d474616591b98d420ef2407c6a123a1002e350800b2372020440790ff059646fc15a91d1840a0a528e6c5fd153143fe4078e771d1607cc02e800b052e1a8487f80ab237e3ab415a82c7077a0ee48e5c341077e47028e3d10305b943fe87f91bf1d5943fe4078e771d1607cc8dc808121fe002c14b86a105a60ad41638295004e45b4733807b238e46b406891a31da5471e16391b9010243fc8e2c465018546b602e86a1016a463c37283bf0d7a0edc38e9199868208e24e1d19f077e0d041db480fa372002c1588ead055e3a7403e82970d42270c0d691b51cce203c16583bd07720d4c1df8e4f238a016c0e38e09019a461a407d1b900160ac4756880f1c1203341578e9d1d1607dc02e89c300fa020487f82970d4246b48e383b7077a0efc0f180c12332461a8e3ce8b00ba19c4332834106c208e48e3827d84fa1c628d6c0cd035a46d4733807d03ce472c1df86b50e4a09fc0c69187a30e463c76991830465203e8dc800b055e3a7474581f7138606b48da8e67009e43fc038805d02c205f4727880f0692071c8d649c3a3a205848dc91cf1cce47341a089c31c12016400582af1d3a474c35a86f70e32467c74583531c9e203c8eac1c70291474e8e891cd2372002c1588ead1386382406682970d4219c433286cb0e5e471c16e83bf142947468e683412372002c1588ead1386382402c82af1d3a43fc14b86a123a20ee41658e8b233e1c6435a91caa3a346e48e78e67239a0d0400582b11d5a270c70480cd00b20abc74e807d010243fc14b83bf0766472c06186b508ca1c648c7919f038e3a2c1a98e4ea39f06dc8da51cb819a0164365872f05ba0efc0f381bd239547368dc800b05623ab44e18e09019a01641578e9d052e1a841db83bd077e0b2c74581f705ba1cbc39986b50d7a1c6436782390692393c8e3815701e6472e71c91c9806605bc03151c780b205840bb8063006638e24e1d1b9009e43fc350866f0cca471474591c7076e0ef4060807102fa07540c381e31c9e3b5c2ba83491db6144c27989c2a38f46e402791c521fe19c433291a906c147168dc804f21fe470e12d8072a3830b748818238a3771f8438c51b9801646568df80a8a2df1f8c38140a98d420adc15d8085058e02a287fc00b0d4202dc05c83b905f2035415b80b1857602a60ff82948017288c74e80b1237e3ab414d8e2301aa288c74e91bf1d5a02c414d8e2301020a6473b804f013a06f471c81b71cce02a40d6800a8153013c0b0816f00e23822005c0b114463a748df8ead0536388c04082991cee013c04e81bd1c7201f407580a90016393c02d81c72376052437d86bd0dca02d488391831d9643ae76d891788ce0a32005c0a90162288c74e91bf1d5a0a6c7118081053239dc027809d0142002c8838ecb0a7e3b6c28786a10af215cc06081dd0771002e00591808edb02d438181a18fc61b8a005cead0536388c0de8e3901d6110c040807d21d63b4c32a84670016465476d89170eda1b0438381a104f625846e281d505ae339248bc07d0d4210dc13d891703ae43fa005c19d0e061c1c35c86c10dc61db405a800b086543ae22190b508aa3b6c7609183039646e2054d1bf1d5a02c45118e9d21d63b2c0688ed3216a3b6c054853f22de393a8dfc6a105820f0c1dc516f9d5a0a6414d82d9019a39dc7118e09009e431c0be865312c543ae0588a231d3a1a8404390eb07720304160916ea1d746fc04383b30786030c756847321d546fe04380b114463a7435083b7077a0f0c060916f9d5a10fc14d80d122dd02a605580a914463a7403e880f2376052437c86b90e0606748dec53f230146ee350834106920ef41658e8aa3730f240ce84330e0e1f243b65167a2ce1ba28dbc04500e546d63508083034d46c635a86cb00c546b60a4823923371bf43e4871ea2bf0334419c14900c61ac637b827d8fc21b2a108c7e30ddd02c60588a231d3a01f43508665042220cc5ad8b2304fa466c1db83b9068202e406082cb05823a2c75682390e3a1af437286b1235a2d4c0a9915f03dd46b641984f10af23b6c8c191ad01691ac68cd86a10d61466e1df8a231d3a084441980b100fa466c8d880b905823ab48c38ed3216a3b6c8c191ad231d46ce2218432a337393c8cd91b1877e288c74e8211106a20cc058807d07863ab48c38ed3235f038c8d1c4750185466e10882cb07663a2c1a48b128d630ee41659161076d08465118e9d04221ac42fe8b7094471a841b8c085144508468d183bf042202c403e919b1db646bc16582c11d163ab402e8370a35f0efc35083bd06820d4c745805d03ee08e438c86b50e5e0f0c75691af05b9466e03e91a3077e084405886a12306466c1de834106a63a2c02e81f704721c7435e86e5016a0f0c8d7c0c51d5a46b606480cd1c4638248d5c045235305f4038519ba30602f406082cb0582464c7458ead1cce01748c7853f230e03248cd8eca88a3114421f51a384221ac435083b707720d041a982c71d163a7402e81f7047201f438d86b90e4e17f4140519b887e45be76984511c4543ae0688ed2842302c43508e4f23463b6c10883b901820b1c2bc8e9d09e246a4407c0e701da45ba108d1a31db6393c02d80b1077e084416082c71d5a3a7403e8371a30e0a3685a8ed284230efc8d18edb1c9e203c05886b10d42)) (q (ReplayFast.packedGroup 6 0x385c03c80cb08d602d48b0893f1cae072c4bcc8b91d5124fe0419192917312048ce443b80161a8c35082cb087602a440688b9235e0ee41de8353049225e470b8e4323ce073c8da81b51d5207540ee8e2f216a15d40b28ea508fa3a8c22f85f7089224fa4bcc3bf015601f44bc829b242a0b7439787310d6a1ae439286d91da242d407191ed018646d40da8473035a023c0028039050217dc7194ed18caa478432186411c923b440e3825d1cbe39cc8da81ad240947865b6921316dd25e670681c7039e383c70f91b5036a42d40ea8e0b0caa38740b2864312f2260430d897ca35f002c45c807d101a10ec0548a2305961a841dc83bd077e0d041a9824923c2485c70691af0532384412d8def241611ac2388e1d216a387a8d7ce0d00b601f490a82e3235e387290bc3bf05360024232846b08e2485406180e303ca15d47675215907e20f430d883aa3c301f470b8e4300b6478485a86551d4a032c23580b524221b8c6fe86b904b6098c3938e6d1d560a7c0fa863f05022db4909c61b16e54786721807d1d5211c49088dfd04b64784736916d236a06d407391dd1c5d484602d8031018e47c60b491d2a3c3096c8f090f9808e43e2004c07d0536032400448b9901a10ec0548a2300163a3470a88b9019201e416586a124220ee41de83bf06820d4c720800924160a8c6fd825b1cd522e621d80a91446385474682cb00161a8c35083b9077a0d4c72091e5039e46d40da8e9903aa077471690b50aea059432a8e9508fa190c22f8e9308922502406c43b0152288c165800b0d4219c44068e8d1c2a01e406483b9077a0d041a98e41241a48448f891e522da46d40da88b90036009c19d82a3045239aa8f8c05b241602d46fd86e501b61af48f886fb0291484623584711d2a483e85a8e98a41b039c076916d1ca947c60b0816500de011c7164a2b81da2c02406d1f1001601f421d80a914460b2c35083b9077a0d041a9880d1c1a28ac14c8e11241a195470e864315de09ec53a520da16a387c23881cf241637bc02490b6a417016c0668169016a1b8437286b50d7a1b2c37d920980c6000c0a44a2b80b60efc03e8a2b05c6387407188111452030c2fb84731c3538a602490c685c7034423582e29457071c0e78e0f1c3e46d40da90b503aa382c32a8e1d02ca190c471480d877e01f414d80c91c5220445148a21145a20343098567145639348968654a40f0124039480d945228b4406861f231d38a614d807d019222e41df8811145228b4309861f1456002432a912d23d922e61df867122da46d40da801b004e06b40ea833b04524814714816511714816064803b2403023c16e86d923fb1f8c39851f1801601f421d80a905961a843388e1707720ef41a083531c8647c4754920108e20a7c8fe8e6d1cae07f48b691b5036a006c19d8228a3e3390c02d807d216a195475280cb08d647c472b91e701da02d437286bd0df605440a484f102da15cc2c48ea6a3e346d40da81d51c5e05948f852019c8601f4754847123fa395c8da81b51c5e059429951fd839e016c07692010df647f435e81af0dca38bc05a80c5018e37f4901c181008e01ba900c1cf00b605240b0816502d238bc6fe91ff808e01d28fec6f90df61ae435e87030dca067405a853f018a032c7518ea523f7021c23980c2a3f31a846098b1b04f632128fbd1ef01692c0658080b4a3eb1f7437d51f39a0a340430d8cfca3e32344469861311a947be37d91e38fba1b92580c6e721ee052221dc2cb01aa10ec040880f00161a841dc83bd01860efc1a991cf16020a5c8f142e3816a190c37482e30d8b1b1439a51e3a3c612048f6d1eb1cc6073c71d51eb838e072c72651e3a3c6395c746910708ea120475186551d4a3aa42fb853f1b8a2b4c31f825d1d55478e8ec8465001203448f191e988ea3a528f1c0d1220e11d42408ec322be397c76785f704b614fc56951df8bee2b4a004c2dd231e1cbc004805b0d6a39043929107050217dc72351d980f601f472a515f81a203347014b0183fa013c338918515d70cec118443b85960204407800b0d4219c415a8aeb07720ef41df834106a60ce406a80c3239e46148af843b16020ccc7178e251c4e071c8ec4b0194222c1458182490c362c028ecc07b08ca016c076918f01a2477423a8e34887739448f1843aa2bf0ad48c283bf010247a48f0915f0caa129c05091df1c7a394407691d8a3bf0a6472a8e4123be38b28f4d1e323ca0a648f3ce57038e390a8f2ce55038e39028f1ce3d038e39428afc2b5230a19c419c83bf23c2457c728843b80f610ea8f0ce571cda390c71791df81da47728c2c081037a46128eec05b066605941b7814923ae1cea8afc08105323954720805b01da477404e802f009a0114716915f1bf547760de81d51c5a0ccc0b288f911f6184c47e443b88ca0ad404086710cde39b471e8e511cd6016c07691d90142027422181bd020a38a41018165078e10ec0a48e710df217dc35c91db8ed210d28ecc05b005e01340228e291bee457e0b2915ea3af1f8437b51d380c6462605a91890d9547463e4870695d70b2c3508aeb04820ef2575c01d0596020440782b500161a8433891d106a6092c19c91d315d629c47358e4101aa02741dc81bd03aa38b4199816511752bae015801d01022bac578861715de195406c80a1094e101a538c6a104f6) (q (ReplayFast.packedGroup 6 0x24fc0fb805d0d420a0439287270d6a1ae4397871b233e0d041db83bf05be0b7430b80cd16e248ac6fa4d71801648d42fb87c5087649146b888b91d0d35c62d786a30cde14fc6e386171b8a19546dc8d2108ea42f42058e7f0a0e0fac6b85247a44e437a922c00b246a24fc8ec86c1053a48ea3f3c6e10e4a02d40cb82868d931b243f386aea48322e4767523b83ee01742fb86a105021c9439386b50d721cbc38d919f06820edc1df863d05bd35c62738d70a46b24fc8ec87c500161b0421d86a11cf2395402e9107117248ec7498e9908de072c29f80b50dc21b8c37286b50d721af439787030ed21c7491a924104720d041db83bf05ca490e30b86111b8d490614b91071d2611bc008801503e6067421c84331cd606b4308861b011a37244488e150caa48fe06c923d809e027291ac05d08de02d437186b90ed21b8435a872f235a0b8400a861108711f1649f800b0d8210ec88388b90f8a48d473c8e991caa3a4c238923980fe48ec02e88b91d321a840e59239016a463c37283bf0d7a0edc38e8341047948ee06280cd019237ec8d58e14a47322e474c853f039601fc02e893f052e48dc05a80c5019a03246fd8e15244e48a291bc29700fe017435086e30dca1ae435e87030ed21c7411e823b0682004400a917f077a067421980bd035a110c04680a31c2948d63509219810a0b1c1489219245702a46dfc04524551f1645c893f00161b0421d87c523b617dc9198e531b7e3a1a919c07d00ba07dc755922185021c6c8f1c7e30e4d36fe005843b0d821f148ed85f70cda199429f8dbf0bda17528edc07d1172441c49f8e5d1d023b1c0e581f708e246b406280cd019238048d58e1a9143011403847c580fa22e4883893f052e0a6414d88a10c76190c16b82d90f8a39747408ec7039601747558471234922368f1871c8f8b11bc2fb91db0f8a0174919888c8f8b11bc2fb91db00fa488404087c50d7a1c747558e831ca639a406c84750a7e013c25a923119c91f1604086e50f8a02d431481cb0abe159c7288e5f1b66339402780d92463077404e51db80fa387c73a8e871d9e0204027805d01b20284755844308aa1c6c75f86b90792476a450c8b9127e48c423785f70c461f1435e871d11423a1c451c05d1d55228645186530bd6228491a8dbe9147228c6e292359d5648ce29f8e52a4630a6c14c829700fa22e4883893f1c3639747408e711d8e0174755804f08e2072c38d871d0d721af438186e50f8a02d431180d104f63b0c0409107127e397406c8475013a46740d68ec70396066c07591851c6548be7408e011d560334882522180fa384c7078e1f24423aaa916c6e10fc21b5a90cc6a1010a0b1c1489219015148ae06991a8a4530204022809ca44f46a4912c6a3008a011c0e2445188e61142911c0b50d8e1baa910c71d03961af490fc6e50169486604086a1058e0a44157826ca42b1c647554ed183e20a52755c1f704751b0621d800b1d563b4406286c1235639ec9108e8d03ee24fc72b80c5014e020402e86a11bfa033c75290b504da3aa402792150d721c6c90c823b068216bc1de80c1220e42f4751840b1d4217dc29f85071a42105c753521581024784393876908ea114475185f70a7e0a0421b829708860282228c08108a11b0676880ab1d5610ec73d805d1c86488474681f7242a37f48e783491cae08e4076871f0d821bf490dc1690291485621d8e7b1d56488474681f71c863b4406280ab00ba01141a491cf0472395c38f80ed0d821bf40a4920582c201c2768ceab010210ec73d800b243e4884746922301824814768921aa40b07dc8f0805d127e395c902823b0b5e441c90a8ea3016a17dc37186b90ed24674754853f08720f1c2035205927e395c8f0805d0e3a1af437292050169488e21d8e7b00163aac9108e8d03ee020490f91e100ba1a843388665077a0d0406a83610472030c49f871d1cae1af437280b503961204754522181021a843388665058e0a4415783bd052a007406a8361235209b290fc6a100f601f472b8e8d22da0b1c90ec0270529486e72191e100ba02d437286bd0e3a0d2490cc05d0d4208e48cf81f11d1a464e16382949da3473c8f34eab8016478421d8e7b00ba1a840548e17144601e47468ed1076e464c75580b5077a030490a8e4323ce073c8da8ea9242f07742ba5215927e395c902c1cb233a3aa2755c1f700f2017437086e30dca1ad435c86bd0d961c9c38e919f047616c475591071d4617dc140829f1cda09a46fe83490062018c721816102ea05742838ea6a3273b448bf86a1076e02a45118e8d1c2e10ec00586650196031c7528dfd077a03048c99205242709a434c52059c2e39b414f8e170d46441c85e8ea31d4211842fb844b1681464e351866d0cca17542f59107217212c40f1846122c3012c0384ed1887639ec0548a231d1a07dc70b80790016478402e866d0cca0d0411c871b0e3a1ae435e87270dca3b447529161232602d42ea80c7220e37f475182690bee39b414f8280a3273b447528e7b0152288c74681f700ba0d0411c871d0d7a1b94338866522c2464c1b051e188de46be8838ea2a327385c03c90b501c63aa423880b5018e37f423a91930766030c01290b2a32724fc35190e721f207128b0d161127e395c0e590b51d513b4673d80a914463a340fb805d068208e438e86bd0dca) (ReplayFast.packedGroup 6 0x99474f46ef8d4249ec72c8083127e39140d591cf01ea386471880c702c649f402c80630d961b343f087e30e321bbc8cf8e7d24fe386414f829b1cde096474f527f81061a840dc8e31022a06b40d341b981061a840dc527d81061a8401880331c3238c40dcc0f5037206a293dc2790d4249dc93c83b907860a5c72b829b0532383c728804f010219c406a8813013a389c19d81d502de23e293cd2770ce21a84041924f127e069c93883b9067646fc0ea8e2f1c86059447c5277859e0b0400452758c2e002a939d1cf1c2d49c649f86710cca1a841698009059e0ef41dc8361049218c48e7915b04ba3842409c0d523091a9e93586a70c022bc2353c81324e2002c1ca865b0cba1a9c1c0926f8e921d643cc8542902749c4005863d24d60e54937881306260e043a487590fe61abc2ab860115de2b74254860d155549be938800b144619c419d924f23b23974237926ea4e30b3c23c86490c6949be9358a2305a619c4005843b06720cec029924f24d2394c72a8df515de208414d80cd1c1e1ad406c9263014211dc2548574902749ac51182d30d42291c52288130c9209ec21d8e791bf63954066916d249e24fc0d380e71c5a39040d68163006604548bf926d8dde1f8c366526ba4be28a42fe8a24a4d339542fb8e5ca4cf05f403a5265a17e37d2931c1970ace398a930d0b5090a196431a525f85a61a8400482cf077a495c1698009059e19c43328361090618e42e1827504de036c0be925d809201c292dc479018549661998216a4af0b4c00482cf0d420ef41249255890618e2929c46d23b549460699228a49f03d48b6524d859e01740fb91ad08ca18e431a85af0c76441475541a1816a0684393522b8fc21c92708d22b1c223852886c0d300dd29c6024910c8d7b441c74946b580ba02d437286bd0e3a1b8435a872f0d4207dc755919f235a16bc1a08a71076e2bc41df861705c9492e04282c70d420a4414a829703e246b2924c0b5111a467a922c7dd0e3948ee7208e2d1bf648d60b18148a46303340648deea4570a8c14d8e6aa4331f74367517f80ba48c28afc5f71d011b1e23791da8d73016c05a91ef02a1002621d800923b6441c35c46c181a202d235cc43b0d8e1f1416386a10cca19c41b083b7077e45fc02e86b90012002c3608e4722be0d240fb82390e321ad43979217243203340648e011c3609a415a9234a4331a8416e82e504f6184c60a52178cda199432985d5242e3b22908c0e323e716440f746b98d8e10ec35086710cca1ae41b083b68d731ae400486c70876441c8afd2191d251ae600486c70d8210ec338866500fa0d848bf87c5017a441c7238e8100b607dc1a4919f0e361ae43938281052e0a6414d8e711c364614027809d1c6607549064cfb8cda199432985d513860b5c6f385b11c42473c73249c399f647cc30b8d0292c307dc02e86a105021c9439386b50d721cbc38d89c305b91f9e39391fd05c10026908800b08de1b1c360843b0d4219c43328361076e45fc3e283bf017a0304163915f1c8217dc3f380091c1a473c71d922b052e0a6471e804f013a07742ba8e4d0a7e2584635522b80fe48ea4b0c67103aa06f44b0833b06d22f923f3c00b0d8e10ec3e282c722be39042fb80c10d4219943388361076e1b043f391b5239e07740548e0d0aea0a6c7268b710ace2d6a3f3c0ab00161b1c21d87c5058e457c72085f7242211bc03f86c11c7647b485a86550fce39228afc43b0d8e1f1416380c10d4219943388361076e4844360800b22be071c0e78349245647948f685f7216a195472f8643190948ae8b691b501ea07740ea85751d3238dc2fb920d82ca24423f3c6430fcd457e21d86c70f8a0b1c35086650ce20d841db83bf24220174005846f085201fc3608349241648ac9068dfb0bee00248cf8c6b1bde1c748e786bd1bea1b9486c915f016948363e282c70d4219943388361076e0efc8bf846f04d20ad491a90f9241a17dc0048b191c230a64708520da41a39ac8ee8e2ca46b01148c89228a45719b433286530baa484c2fb8e9b242f19042d88c82a427321c642861719014846005846f00fe1b1c360843b0d4219c43328e3f243239e42fb8361076e45fc3e283bf018248ac90b9211242637e2908c05b019a05a405a918f24221b8414b8e130d6a46143658e2b246300cc0315217838e073c7298e87242e46d2915ce790ce20ad4734826d06720a645818b1906d20ccc47081811c55486616387c58d4219c4332836107791b1e21d86a1243210ec36387c523b7441c7404e7f8fc61b626b8d18d05c11f16005843b127e1f143638d71246a476436086a100ba16c488388b923b63b24763829705320a6c23881cb1ce2386c1348081009e380406680b50dc21b9435a86bd0e5e1c748cf8341076e45fc1df809d230a07541728e330c2e18440b7897e8fcf07dc02e86a11b8a32cc3f381970d6a02d439786e505ca1af41df871d076e37561a0919e9ae3441c72e46c7a46a24fc8ec87c50b5e1b0421d800b0d4611bc2fb8d711ca601742d88e651172398c73f829705320a6c7288e0f04d2013c6fa80cd24561b1c32a8dc51bda158c2ab8dab1baa141c2c946c78102036423a90bd080e102c0508e5b078e141c22180371cc210d420b877100ce1b1c36a522b81020a5c31d86430c2e0b5c72f8d0301b211d491884b49cff)))) (q (q (ReplayFast.packedGroup 6 0x3a7c35083bf0356069c8e780f5035a38647188079019200e49004c25927e32c461286710cca0d7a658c6710cca0d7c3a1c3bf0d421d0a3b7c3850d4239643b78cb1077e1d0e3a19283219d32c61c28e590ede1764612c3c510b92dae392910105b92176350885c8edf1dbc1c286710cca09141ae49c38c8632ca470c05d1caa47640fb880fa442467a3b7c3850bb206dc407876f1ca5203e72c885b0d42203c4708b2716e20e6c1e28b2e91c3199494682b490bb1d0c648476f8bb20e1411a83c50edd216e0428081056e20f23b7c5d91cae0e1472c86a124e60e1472c86710cca0d743a146ef80ba1a848cf82391da239521c2c5d9036e0e1492f8e56870b49dc33886650d42020c49f8385249e45b40d383b9004e0d8414a91cf03aa495c15b88e11c86059471745d9836e46fc3b786710cca1bbc72c885b05ee0bcc3a1885d073637b41ae8261049239946f485d91bc521763b786ef1cb2216c179874305ce0bdc338866510ba09241ae485d8c62270c733485b8dde39643b786710cca2dc41cd83a3165e2c641808b6f06ba09841248e6516d617645b247438e860e5c1d18d028e87321c1cd8c248ddf24fc041876f0ce21994350835f0dde0bcc5b88b19074606ac0d38e4501ea0754718816511c11bbe338866506be1dbc3778c251a060e8c42d8e448ddf19c4332835f0ede1bbc1cd8397190d1bbe338866506be1dbc722885d0dde31ac3388665067239bc5c48333065e0db41c089110e861a6c29c87e90a2a314c3bd913290bb199442dc349250e39f23b7c6710cca1a848678b2705e60b9c648876f10b624fc1af8c11073e39141a483671cfa2e4412c833890b749e472c476f8d420ee20dbc6710cca1a840db90cf0ede46e493b885b127e0e141dc8361060209246598cb10c6249d242dd1b924ee0a5c511876f0d4206dc42e885b1caa47e472981f7050e0ef43948341250b1f7438e919ea3f319c435082591ca20ce49488b90a3731dbc0db91b923f14a0e1cf8c10a3f33964350885f052e19c493c8c9105da0a4472a928523f2394419c829f17224a0c7075285852e1a8442f8e5924f2324417682911caa19c43328c11250a09641ae5279a19e19c433286a1073e4a2460851b9a19e19c433286a1127e0d7c60891b919220e7c722836706922e4473e928d067146e635086710cca24fc1af8c1110be06ac0d380f503aa0cec48d836917211dbe0db876f237249e2948c213195946e614b920d127e433c33886650d420f141af8c9118220e7c74f91b91d1d49e60db876f0d42396472b83c524e70f04648515b850e1ca439387dd0fc61c74398919f1d560e7c2d78e6d85ca18ec317476f852e288c3b78e551cae0a6414d8e511c1e013c93b86a107721a8442f80d5013a075493c891a8edf49dc14b8a230d42217c49f924f24e2069c1dc8e431c5e05940ea891a836f0a5c33886650d4206dc51192770ede24fc1c2927106c20ee412491bf001249cc7468631053e456c12e8e6ca4f3204c713816f02e637d486e8e608fe719fc2ad86ae8edf06dc93b86a107720f0c14b8a231caa49dc0048e570536383c040838381aa0c6624180c2836f0e0c72c916d07061dbc72c893f1c8a016c14b920d1d1e49e473e919f0e421e7c37f8319036e1d243ac87f301ce03d47188165029205340e7867f0d5d49e614b920d1d1e24fc338866506be49e474f91b9853646e293cc67104b239bc19c8b89042631ea3b7c3830ede49e41a08385127e0d24722528b9d6211bc75d520d81061a84906527986820e143328e7d24f24a347375279a2da0d041c28083052e1994350802705263a3c14c92871d3d46e68e78e188edf0e0c72c8341070b49dc8dc4383852e1a841ca8383070a0e8c1cb88a71a061dbc72a8291057a0f123b7c8a7052e1a8449f876f241b0a4c013916c8edf0d1c720438587060e5414b86710cca1a841c2839b0ede020c49f835f184a0f1417681ab034e0a4407a81d51c824834716476f852e1a8472a876f010a0c5a1c2c383072a0a5c35088a7063224fc72a876f062f07c414941b7836e0e541c18385062e0c54189876f12ff24fc04186710cca1a841af8b89067603d40d5476f852e1a8472a808505260a4400e802b03fe081405c80c1057a0b242208e511ca6395c7338e5d0546017411c807f08de383c39080a10f3e110c374876f086a0f2472d84551cbe19540688643016a0e946f64383872a0e0c93c897f07364a2a947c419006e019a945d2850ce2199494583c5184a0d74946c25d0d314a2e33286eea50b0a5c33886651ca20a6414f8e571c1e0ce4942928986ba4a1e1308698a5070a5c941528597124a0e19988131c4d25fe643897f072a19c4332835d04b2395c1e283c11a0549e61c183a3072e340c4bf91f9872a0f1412c83451ca525fe3388e510672300c1098de287070e54338838307460e5c68191f90672300c04186a1034e07541b4897ea3f319941e286ef84ce1a621c1c93f072a0c641cd893f052e19c4332835f184a0f14180860723f10c66338866506be321a0dbc38107060c6418a831304f21bbc0db92791bea4a0c9408e0f053e0a6c72882651cad4a0e06d9277052e46fc72b829b1c1e48a433886a110260ee419d81d511f14a0602280d3240949fe2ab8e62836f0a5c72c8dff24f6386406981b7245149ee14f829b1cde) (q (ReplayFast.packedGroup 6 0xb3c29f819700f61a8c8d69321264b021c23f843f2647110406183cf01aa118a990cec308d24c828d6d3190a7e065c8d692f108d24c4c761532180b21a847588ec3059e033c1de834106a649247405167a2ce02d298fc4ab018546b635191ad010e11fc21f931308823a3c1e782cf08c64c7606a80c2a35b01ec3508e931d623b0c04282c711c20a4406782951d020a5c0f891ad263746fc75153198a7e065c03d86a106f64bc404288e105920a4414a81f103fe4c4c988931788ea18d4061864d262b036415d53138d4202141648295005611fc220531180b23b0c7408483019e11a4987c639261b16bc8d2530b816a00d4984c6e52432019a970ceb71d66386429f92e0a60f3a343268e94903f016401a81f5103e0a1a981ce4f26063aea982c6a90be6371a981c0ed06f6068a980ce451c8e4bfe97392eaa56b1aa495a46eb8dd602d297ec37b25d317dc97392e8a5f7393429f8e46a37b46f476d52f99c9e11bc72352f7a5124adc97ac6bd08de3a72979ceb7220e14fc75852f18d7a14fc74c52ef8d520eb2976c16724d2399a975c5f708714ba6141860d08694b9e1bd8013002a068c2188286a5cb0a7414052e38dc202d2970c4511d61462e8c580b4a5bf476472a92dd83ee46928c5d18b05c94b6e23692d9a20e3ac296bd1071d8d4b5674a840b096a193c2ea52d18bee4b42969c5f7194946968d2823aa5a30a043068436a59f05a441952ada55a02d2965d2cb04794b362fb8e8ea597440c17252c98fca1f4e3e98662a58f05a493c5101811e440439052c58736292a957c6a1255e0e5c1cf8ca8a5871a8460e8ce907463232960c059006a018a95fc37b074d4af690c8732a313462403552bb879a101295cce9d250639da95bc5d10c714ad62fb8ec6837300c40198e13037238aa959c3471d614ac61a38e8e90670164904879f0e4208e400880051065482602c86d30dfe48228c1c47123052236446823ca55f1a84637839b18194ab637392ab8f921d42954c29706094a9e74f834b1c851a9e35086a6a54b03b40e3807d06f60d2c0cd927923ea1c12951c74319214a86374827f253f1e7c396529d8c9618c294dd29b1ccd4a0e0ff92828a07140c0ac529b86f63a7294bc1c900f64a5a3afc7dd0ebd4a6615e8e78855b020435082ad05214a5e1d3819b0ea61e7c3845295a45a02d2949c6e3016949b69368114a5233a341bd8e9ea513021447052838d4202141558292a4ff0164063808f00ca486436d527981da052293ac37b04fd497e03e827e8c5718ac92f527382e205ac712525f88ea194292bc6a105760ae4911c2bd0529238635088e08e8b1f943a252218f921caa8fcc0dd00e546e6338866506b945b6140808f221b1cb4880c79f0dbd37a606b82b1060933ee2e4840a9963020406b82b124792a268df8e56942b488c3bc497fa44a4432470c205058a0a5240fc72d002e1e7c361481d857e093a406c0f302ee055a3c9c64d0c691e4615f91788d4f0b041de465ba37e19c4927916d239e0cec013801b015208a21c2c5c904a906de3f28792834f47d439441678ce21a840db882102ce2a240d381ab01ea0e1452f8367067629121c2c791028619c4332835f0d42059c3c881430ce2199450a41a7836e2bc43508a7302ce2a241cd8ad31cb246fc1db83b91cae0d0405c82c705960b3c72a8e530016238414b82d705320a6c67d8aef1ca2383c32a8e2908a21a9a0b3c791036e1a841c281671cb2196c0d38a5f077a0d241658e528cb7059c3c881b711a205a40b28cb0834f0e140b38e59036e46fc33286710f22050c1b0880d07662b4c578882103c6077c56e80c30aae12147314167870a1e440db8ad315e2208435081ab034e006c07a81d503ba07644688add00de155c32d858102d6059c6f8465b8aae1e943d487e50f561e4c3f885430cb61aba1c2c79102861a840db8a7315e219c4332839507460e123c8c6a1036e29cc5698af10ce219943c88a4506760ce40298de9103a340c1d18a5f12fe0d7c0bb80f324ce23440ac8df502ea39842818e630aae2b740ee852b21ad20766f481b70f222914338833b0672014c08386a114e62b4c578881f103a20848df8c25249e05dc07992671cae23440ab81591bea0d041d9835302ea03347298e610dde140c3908e6324c61e7c2b28ed18dd202d26f4c1b70f222914338833b020e1a845398af115120e6c68191bf184a0edc1dc924f02ee0d4c1a080b9058e395c72981e71caa23840de829b1c1d340e72c893f1c891e4619686a1036e29cc57888210f2238ec8e781ab034e009c00d80f51c4a0ccc71e82291a0623440ea8a89073646547224d039c4a05cc0b78e4b21ba37ca3c8c32d036e2b4c5788665127e3b44468836d1bd22a243bd869b0fd2340c3c88ab9021e12f4713854301e604ec2ab81dd15b93b46332817f0d3537a60db8ad30cca1a6c28a8d031572043c8994d03836e2b4c57885370a5a2b742b9927e9963389c8ff8df4984b38ec9278e2490b71e3c3d587f08efb1f943be476f86260e021c2c35f14bd06de0db85d9070a1dbc42d8c25196224fc722805b1d3e1a840d581a7239e009c01480f5035a38647188079019200e404786d90fc61b8c3988d03052a0304164844105c23aec758864308de3acc05a90b5039e3ada681c6710cca0adc597835f06762c641b38b029963) (ReplayFast.packedGroup 6 0x1b5c0cc807b00b21a8415e82ad05220a5470f829703e200c41c2808f0856064400b51038c2234e275fd1bf1d65218604388609d770f3c06b846290c311cc07280c28ea3002c75d4199a20e06621c2c0310125066629f80952306072c03d8ecb10c2066474983851d620b2c1609277258e440a1c2c53f03323a4c43080951d96460c0e5807b00b20dec3548385057e3a8c06680b50dce1f243a883c107513af62bd856c870b025429f8ecb0d520664749837b1d020d141ca86710cca1a841ae8c148333218405e80950a7e3b2c8c181cb00f6016416388e1057a3ac47408ea30d52033405a86e70f921d440cc83450759066604a918300f6072c43080590a7e0af475180cd016a1b8c3f186b70dc21f8436580bd11c23a0476582c71d621aa40608385033232dc2d790bd1d7a00dc205840700ce13c41e38417002e3b1411b85070d724bea65bc0b50dd21e7c3e5863d0c4d21861c280950a7e3b2c8c181cb00f6016465b8e931d7e218475892c7016a1b8c37287e30fba1c9c38e930b22b54b1e066931a90c33a4c350837b0d5221848954ebf88ea0e1265bc0950a7e460c0e5807b196e3afc9634cb7819a031c75182ad1c350e1604a853f1d96460c0e5807b00b23b0c0678385016a1b9c3e4875125ba3a4c65b8eb105960b0493b91039d021ad47514cb78a7e3b0c76586a106f61aa488182bf196d440e29f91031d954b768c1807b03963b0c0678059016a1ba43cf87cb1d960b1c15e8eb11d461aa432186250c0235c21c2c53f1d86033c04a9183039601ec02c8385258e3a4c05a86e30dca1f8c3ee87270e3a456c96e8eb1261746fc21d52dd9d863b2c350837b0d52218406180e1196f19547518643196d456e3508e8125ba3ac41de834122b54b7674081f700f60dec988827ea58f0164350808511c20a54740802b03e247ae8d291ad8b5e101a1c2c53f1d86033c04a9183039601ec02c86a101763afc74980b50dca1b9c3ee87c90df61c743a8838525e60ef41a0915b1d020d4c96392faa2b701648cf43858a7e3b2c76181cb06f61aa41d483ad077e0d04881915b0caa19441308384a2b71a8465b86430c7e3a8c76482610619440e1bd81cb0d520eb429f90cf868a3a0275fc0bf012a14fc8c181cb00f6016435088e1052a3a0401381f103fe39c405a80350dc21b943f087dd0d961c74031823902c20d040ab83bd25f60d2c7584095a20e025240ad2190e511cd623f818fa63e18d204ad1ad0e6a01ec02c8ec7012a11e40c782c3059a0b3c1648ea91d0e3adc74c80cd03ee072440a842f22b6433a40ac47900b202d48d286e10b5e1f8431790bd0d96192475f928f1db1063e04a8479235a3b1c39a807b00be1a8431a864d0c923aa49248e99031e07248f58eb7077a038c1a980c304ea20520c7c0cd0c7216bc02c92b71d0e07dc75591a50e3a10bc3ee8729050d02568d68ec700f6016476780cf08ce025406082c3059a0b3c1648ea91d0e3adc74c81f7039246942d7862f0c760a746b84095a35a3b1c7678467019e016435084830c6a18ec04a8e99031e07248f58eb7077a0ee48df834106a60efc7548e8713130b94881919e831f18e42d791ad1d8e119c067807b00b24adc96e8e86812b18d431d8639235a3b3c067873500f60164350808505220a5414b81ff01860bf47548659057635c42f58095031e262292ac0590d420a540ff930b1ce946b68d682cf25e649548d6853f03961cd403d91072625385e06680c71c2d4c4e16482cd0586030402c8e931d463a0406681f7262618b43248ec9217a3af401b841900ce1b2c3f0872526330a7413f531383ee1a8431785af0476469438e85650fba32dc394874f04fe0b5c1d45255a35a0b3416180c10a7e072c39a807b24aa441c9895309a61202d298ac77309394c4e02c8ec31d463a04067846903ee02d48d286e10dc616bc3f087e30c5e1cbc393863b05c24c463008286a4ab46b4164853f0d7946b629f87350d4246b423c86350c9a492498f8e931d46038c06180811c360adc14d8828a4931a840428291052a030c0ff9314a35b1a8c8d693250a7e072c03d80591d86033c23480b50dca1f7438e84830c7216bc95b8eab1d0146b629f81cb00f646b498986bca35b1a84749808511c20a540f893108e6b065c8d692490e6a0b3c92a8eb68e6b393403d86a124aa3adc1de83b906820efc8df8ea9019a05a4904920b0f3e119439a863525c318ec17252498326065c03d805926324924243932105860b3c16492e11d1e4b6c74f80c700620a6c94a808ea643492423c863526424c7e043931f087d4c869248479263214fc8d68eb1256e1f12924d31924920b3c9795249a492021c23f843f0d464c8a965c29924d5492698c853f235a065c03d86a125f63ac476182cf077a11a41a091bf24163a8a8d6c19700b21a848d692551d6e0b3c1de83b906820d4c1df8e87249211e431a86390c7619342d792cb1d51492616786a1077a0d0402c86a31d9e033c92493251d8d4926767807b08ce4c849248e98a6433b3c233807b24964c5e8df8ea8a4ab01ec350837b1d32021447082c905224c4c14a8e871d8e07c40ff9255262e3b3a92ac059019e119c8d285af24a946b602c86a10a7e4c6497982cf077a0ee41a08353077e46b423c86350c72441c31d864d0b5e3a0475192cb819a4b2a8d6d31925e6))) (q (ReplayFast.packedGroup 6 0x119403d81c9016a4cac37187e30e061b9c3e4879b220e4c1492a841d0dca1f7438e83c7002600540d1837b1daa13c420485af04753b560e48465018202fc3508191264a393474c8ed5052a141c8c4532b8dc61f8c3938703039201ec8c08cb325ce4caa982ce871d024c147455255a20e1b8c3f18769012a4ba49959255265b1aa469152558392119406080bf012a01ec92a532b8dc61f8c3b487030392119405d80bf012a01ec8c08cb308660dec22184450892067c7608e23035a014404f5255a4aa3b1c9758e98a64b1aa42b752e98dc21f8436592e8a61f0dec64b52b99c320a947475189804e29d60bf81588b0f19c4332835d02b9025604a858714ea0334067931b237e459253ac095257229d4995918905964c3c21d4a7594ea02542a9932523124cac85a860f001201ec7418ea5261a441c0e38ec308de1ad49258e94a65729d404a85871d7d4a2e883928aa64b29d404a92b90b0e1d4475f9189216a4c8a8c4c0950b0e4c6c53ad2b90b0e29d4539875108d6462421d932aa31346fc2c3918894eb121c04a92b90aea15ec2bc84f10b0e1a84992875108d64cac8df8655001222e428087c5058e4cb4321932f032e29d2997c64308d601ec02c80b50dc21b943f087dd0ee61bec2508e85083a1ad474b532d80f6062c73d91e71c8603b41a486b8a657025495c857909e2161c03d8059265322e42808e451d6a03b40e3816b264f02d48f7814aa64b02542c392b92642121c9919189a312441c2338eb0a6470b3c31a92dd0c71462604a92b90af2161c03d8059117214047228eb5038e05ac20e9188a643121c35182c3220e456c31a80810c9646fc70c845f1d723ac4224841f10cd4c7e166930fa61e18e298dd0b51d653afe85a8ebea62f021c22052b989020252920c6431ae1161e04a8587018a033406380cf22ca434c1bd92b9010212049889107216a4902989c34b0bee3042920c3950aa619c433286a11d8649049868e8306ca0d2c34b8c110bee3b4a988c2bf01854ae685a8e1ca2cb42d475250d3a16a3b3670e82a51d293b1674e82a51c45161e88385869923121c235918112370b3495c8634922f021c22083cf087e0afc43080c301ae434a2c3c1c9012a161c2328579122e22e42808e471d8a05ac48d8a731d9611ac8b2491b9c8e10ac7404917812a245c2c3846506f611bc233842f123629cc146491b88ca15d42bc83950aa619c433286a1117214041b287431922078c85a891b261a05ac76652dd8b86196234bc2c322b5161e48b81c9012a01ec02c80b50dc61b943f187dd0e061c9c3b486fb0b0e4b7445c84811c8e15e407684f10a02052c0b58ec48b0f01ec0e48059016a1b943ee86fb012a12042bc84f1260e1a5c7428587032222e47234697859a18e434b930f8b8a4982983c4810af213c402c93070a0203b40a5816b1dad1a5e15f92b68b0f025424085750af615e4278891700f6072402c80b50dca1f7437d86e30fc61c9c37087e10ee60dec2a986651d0a07dc143842d03224c1c985862f0c76438498685870c921a5a986d2411c914c2e02c930ca60f22e47274191839201ec0c852fd80b24c3a974c059000e019a96ec37b039201ec97452b98c72171432c5263868a467a65bc477090a3b4a48bd107012a245c65b846b08de459685a8ec2996f072404a807b00b202d437287dd0df632dc94488b9090239042bc80ed09e214040a5816b1d2d32de48b8095196a498c04a81c900f6016405a86e50fba1bec65b8e8580b222e42408e3f0af203b42788501029605ac7424cb7810a016405a86e50fba1bec37087e10e5e0e5433886650d424ae4060857909e222e42808365254e4594149829705ba0b843a186110c2632da8b2c6e50fba1c7402c802b03e208ec2d79164a54f01649538ea71c8605ac0a752b9810a1a84148829503fe0aec240931ca4c7021404a82bd22b7120476cc0e1018532d603d81c91cf222e42408cb51c8139d623b8578922f025431e8ecb122e3a7404288e11d16072403d88b90902393c65ac57901da0d2c27886b899671b943ee871d0dc21f843658e9d010a238474580590d424ae415e81f325820a5411c8161004e0d041a581571c9d18f6242863d14e70b3495b463d890a15e40e48199117214041568e791d2e39040b5842b869620ca156c2c90c6a18e42e192490cb10666242857909e2072403d82d3058618d445c80e1018602147498e79260e3904233819181da0d2c35c4095a20e02540cc8edb00f63b1c0c880c5019a031c0678ea91c3e3b3c8df80811d6e0a9474c85f706f60ab415f91a2855b1a8465a80cd1d52031c70f82a51d32033c7678edb1d0e07dc14387290fba1c7415686170b6232cc3278ed8855b016475542a5857a0ab20c8c09503323b6c763846f03223adc1528e990bee10ac9858e86885702540cc8edb054a3a6403d818b0d4246fc754800915e21ad49318a72854b0164350808511c20b1c5118e87052a0ef41dc829703e20d041df82390e321f8439782dd262d064604a81991db611bc03d8059039202d437187e30e061c9c3b4819125124bf474c4191812a066476d846f00f6072402c80b50dc61f8c3938e8703223a642fb837b03ee0a1a0c8c199012a3b6c237807b0392016405a81911d5218f404286a11ae20a5c14981ff054a39d20c8c0850dc61f8c35b86e10fc2) (q (ReplayFast.packedGroup 6 0x39ec0fb8ca519524c2c05a85f90c5e328c37186590cfa1f8c2eb85b50e061ecc0d187e501e203bc3e952f98c86370264bc0950d42325a97bc07b00b202d437287dd0e3a1b8c3f187030dc21f8439786cb012a39e4747933500ce16bc00180050c5e068c11c863b072e0b92969ceb10bee3712968c09500f6016499651c18d424a447568ca519523afe3098ca69b8337246e2861b1b812b563218ad4922f3a7c9908eac888f07c414b91c0833302540cc9289057e111c2328ebf25ee4adc8c192d10ea211bc48b80e50186224430f888ea5a3460c04a86a125a24b3248bcecf1d86245c2ba4ebf88ca11ac2338a732301111e22392d3039246fc75f8e20a5a746fc2238199057e4a2404a807b00b24ca495b80b50dca1f7437d92d525a64be499552d59d661d44072886125aa030a97cc6a125f14cae74e8e8f1d2a1aa4072889101854ca6240848323d24bf414692cd26431a841bd86a919514bf624184751da54be61bd8ca910ae1aa406180e51da536ce24284791d9d111e6d984470392071c8df919d9c4246747224447a37e36cc0cc82bf012a01ec02c80b50dca1f7437d844714e64b4c3a88eb7220e456c96ac7931d614b4e15f9289012a1a8496685791d2e4b461bd885722b53a5e27880590a1e14047208e9701da05ac0a552cd8d423a6476d910706f64b4c763444780f601640cc80b50dc61f8c3b49289012a4b449668446a5a336cc5398198a59b36cc0cc82bf251202540c586a101c2030c42b88910d524a6a438c44910e136ce8df92cc9b2b371c6d9855b1b294b3696684811c414b360cc92890906025403d8059016a1b8c3f18769259a111e7478751220e3ac42fb8447086d4b360cc9289090601ec02c80b5090e0254350932b25324ad41bd8ca51952184c30d8ca71946172432852b589023a6294cd2890d421aa46548dc706f617cc35e4e218392072c75b4199a37e0662446c00500c51b1e44680b4833338840cc8eb30d8e1194388928a8d8f38840cc86c719674c6c75b46c79c42066475980e51cfa025403d805903961b1c3888751016a1b8c3f187270ed2441c758879301860af474781f725a11e4e04292cd111d1c4616187928d8f38840cc828d88ea3aca0ccce21012a19c433287111966066488388b906ca4be414686c7069631bc30f8c6a996732cc8c18edb08de4b5a659c465058618d4883864d1d9e11b47614711839201ec02c8711016a1b943ee86fb1d0a1c4471084810af213c42a98191216a4c32388c1c91c42025403d86a10e224bf46598e871d063a2c35480e519522244061837b253132ce0e4807b00b2388438892fd016a1b9c3e4879b012a1a848838cb325aa0dec65292b519514b5696a930f9d9e3a6407292e8a5ab01ec0e492fd012a19b433286a9264a22442b584f10af6038406182bd25a932ce0e4807b00b202d437187e30ed21c9c38180950d423b4c659918101ca0dec0fb92e70866215c0cf827f088602340d682970146388a97ec2c30c6a193417e8e831d2a07dc97e47118392388404a807b00b21a8405f80c1090602d437087e10dae1b2c38884751d9e3b4c3548ca906f63a547669283052a0a440188e73003a009c0f882972582085c0478161065a042c0d681371c693b562fa8ca49c43388476a930f08ca11ac233932123014c3e76a8e2100f60164240857909e24ca2982c7e30ed13b5671080951daa11ac233819923013b560e48e21012a01ec02c8ed50af213c40cc80b50dc61b943f187dd0e061c9c3b486fb260e3a1488388b903224c0465a80e125d3021415e80c2a4ab021c21f41998d420b0c883915b033247ae1bd88569dab1204710c09500f6016476a91891c423adc73e81cb220e3ac49748751016a1b8c3f1876924aa0f1c00a91eaa5d30b0c31a86390c9616bc75c841f26694626234846725ad388676a80950d4238848c48e871d161aa4654889106f639e415e8ed8a313441c03d81c900b202d437187e30ed202543509189083a4ba4982837b19524c3c0e4807b012a1b8c3f1870306f6068c07393031dae05fc997c50702b14c1637387c90f361b8c3f187690392025403d930519654ba603d81c900b202d437287dd0e3a0f1c00a84070b5e0d1411f51898dc61f8c38186e10fc21b2c0e4809500f60164974918906f64cb60d1800300cd4c3e975932ea313441c37187e30ed2025403d8cb3265a4622710c0950d420b0c31a8639220e18ec32585af05fa4cc47108e891cf2107c9874e218392025403d80590d4202d437187e30ed24cd420f8ec91d3610cc224837b1c42215c99bc0d701854cd602c80b50dc21f843658067000a4692998c1c900f60164003801326623a2420f933501690bf6350808505220bf40615335812a01ec02c86e10dc61f843f186cb0ee61c0c03284a1033a05842bd81ad266703840f45331802a072403d805923493b5604a807b00b202fc06084651daa3adc0e5910709063ac43a880b50dc21b8c3f087e30dae1c9c3b49255000e005499892d11d1d4cc635082a50522386414b84490125495697584331d1e11241528e189dab119404a807b00b21a840e48483016a1b8c37387e30f921da43cd910724aa4cac76a930506f64bac654932f8d523b1a982c4870d464624354856b092210cc6a786bd054a117a8c4cec71d3210cc15284491c3d3b5602c80950906) (ReplayFast.packedGroup 6 0x102c75a84af09e214042bd85691d6d15ae04280b50dc61f8c3b486a10b5e46940f88015052610cc14b84431ae218ec258400781de39a403d80591c2602d4374879f0f961b9c3e4879b0dca1f7437d8199012a001c7458e791d0a3a0c23a8e8724924c94354856b017213c42bd8ad4800f03bc734807b00b2384c05a86e10fc21cbc3e98199012a1a848cc8cb5010a325c87f80c10b5e001c0528dc70c2235c414b840700560a4a052c6a10c36185c9538ca4800f1f4c03d8059016a1b843f086cb2302001c85e80671d82105c20580a51dad32d670980ef033202541688e9d265232d496686a9112244aa8ccce950caa3b4c87f85af2486370287fc085016a1b843f0872f0d421b1c8d2834103e24abc1498ed5852e0b7264bc0850fa61a8464b4e9781b20272736c293052e35c264bc295192e0a42709c0ef1cd201ec02c84831d2e02d437087e10d963b547098e7d03ee4c2c31790bd0c923abc9478eb89c2701ec02c80b50dc61f8c393870309061f4c04a86a106f632a442b81a3033e00440d6827f052e0a6c14c8e1300b202d437287dd0e3a1b843f0872f233e4c2c1cf8e6c9dab03bc734807b00b23a5c05a86e50fba1c7437087e10e5e120c3e980951d063acc0fb919f26160d0431792af25c13a5e24181991d2e0ab47474e979d2e03bc73484830fa6066404a807b00b219c433280b50dc21f8439782ad0d7a39e476a863b05ca0d749574ed580f6016405a86e30fc61da424180950c6a18bc05c930b096200548d94e6983924c6c7104e139c2648fc7344e978fa603bc3508e831d2a3acc04282c9052a0a440e48c9783e20a5c8e047d381de066404a8ea50fa6325c7568009235e329e23a8ca323be3a32651c2c72491325e3e980ef03323a9403d80590d4211e416783bd0c720d042d792b71cf642d475481cb0d8d1f4e07781991d4a025403d80591d3e07243e98ead016a1b8c37286e70dd21f8c3ee87c90f3e1c0c39387690df61e6c3e591af192e4a2497f8e8c992f11d474f8ead0392025473d91db1d52245c99286a91d1a13c42b592490af602e456ad0b90c76189c4bcc5af08151f4e07781991d4a11e404a86a1235e0ab474692911da903be0cc80950ce21994350848701de11942358467231246046489323220e22e47588e810c7a0d9472380f186f60d2c60640ef890e066404a80ef0caa03c421d90ff00122b540cc80ef01e210ec87f84870caa01ec0c580591cf61f4c05a81cb12f2479a3e9c0590d421b8c37287e30fba1da438e87d31d1a02141638295077a07c48cc47d3a20e3a8c04a807b0bee10dc6e284931a4103c6243819901de195404a807b00b21a843e9929901e24a2496881c9016a1b943ee86fb192e190c6518ca7259a0dec74b8578992f03bc078928900f6016404a8487033219543e992d1039202d437187e30ed21c9c38186e10fc21b2c0c586a1233903c694c80f101de1f4c24381990caa025403d80590d42325c3a88e7d25a2190c97c80850b5e35c48d28317852e0c5a64bc0ef00f6016405a86e10fc21cbc3e984870332195404a86a1192e190c6e48ca7254f0e6c1724c97992e0214077807b00b202d437087e10d961f4c94c91811d16001c033841d08263b5c76083cd080a029627885070322393a003c07b00b202d437187e30ed21c0c04a802f000e000c0028031086606748e08e23088606b414b80a4992f03bc03d8059016a1b943ee86fb0dc61f8c3b487270e0602543e991072532325c2bc8e85260e32d428784f103224c0294cc7d3090e06640778655012a4a9c94492d103924a62968c7511d1e190c88392d2a53301ec02c80b50dc61f8c3b487270e061b843f086cb2512121c0cc80ef0caa02540c586a109024b3494c919da3023a7494d92e7233a4b42953c4811c4202540778487033219543e99107018202fc03d80590d424a9c3a88eb10c8637146b885f7052e0a4474752a7812a03bc24381990caa120406080bf0d42325c14a829103e20a5c8e08e8b19463a1a8e0c07b00b202d437287dd0e3a02548c7823906824aba64bc07b00b202d437187e30ed21c9c3818487033203bc32a809503161a849668ca323023a7494d92e7192e467665384930865328e32186a91b911f4e243819901de195404a807b00b23a7c75691c10392021447080b51cf61b943ee86fb1946476c75486a90fa646728edc5790a1e13c428092a6a33b072403d8059016a1ba43cf87cb0dce1f243cd80950d5215ac31384971a45328e0cc808511c239ec0e4809500f6016435080c109020a5475481f10d5246943e9cdc70c223722077c487033203bc241932281df121c0cc80ef0bf3120c48d40ef890603bc078c1c9038e4672077c48701de120c0cc809500f601640788e7d220e0ab47588e8f016a07dc371930b0fc618e431787030ed202f405c863b1ae20a5c14d82991c3239bc02780a1013a110c0d6843704f6067a078c48701de025403d8059016a1b8c3f187030e4e03c41bd81a300224c62078c199090e03c432c80ef09060ab497b85c30826101c1e68e9081e301ec02c80b50dc61f8c3b487030dc21f843658483012a1a8431780f106f64b440d18ca700260044249930b0866476a078c48701de120c317863505924bdc2e1841f1d3503be3078199012a01ec02c86a11d3e07248838483055a3a8c5398e8d2522))))) (q (q (q (ReplayFast.packedGroup 6 0xd7c40e4793839a393c72387358bee390231ec34b246917e68e78e22814b001c161863d01de0b0c00384830bf2120c05280ef0586001c39a819f0f26456c8c447938586120c31a86390b5e02940778451000e0164338866522b60bf418180130ed20d9449f92df1ca51cd635180830102021c707845f10e23972388c6710cca0d7c12b40a58586001c052863d9cb2020c2418ed8814b03bc1618007090602942fcce5f0ad7020c76c40a5890629cc16180ef08a2120c31c85af014a09e4003816700b21a8c35091070ad6020c0408e531cba117c233842d10aa21e41d292de8ad7120c297c2c31db1114600380c7019e38748e78e5e888f00cc119c16300c502960778007014a4a2472a80830906067e070931081df11e43884015800e1a8472c8e8f01060052052c0a50586001c24186390c6a16bc2e182fd0d7a3a5472a8e791d3601fc2338083083e456c0099334814b031c0678ecc812b001c3508e5d1d26005690e81aa802707340e88e4d127e398a003c095000e031406680cf0026005470b8ea5010211449638061001600246534061859e496a00ad1bf0027001c06780cd012a004c030801522ca245c7544015812a001c06680c7019e004c05280ef057e005423a92d4802b01841bd809501de1a84332801481df018404a8007019a031c0678013014a03140778e190ea202042288eb10bee11d40618ad305ce0bbc5ad86071b8903be00380c50d420254030837b10ae033c00980cd018e029423a80c30ce219940cc8a6a80c3025400380cd018e033c00980a501de459474f8ead1d521aa423a819f217a3a842058d231b7a018420b83eb12ca3a9c2978d74833f001c06680ef1d3e004c75680cf22ca3aa43548095018e029470b80811d1a238456b8475018a19b433285d50bd612d42588d230b22115475384171d4103be04a8007019a031c0678013014a434c95c80ef25120afc74c8475265503be00380c7019e434c0098ec5012a0314338866501de4c3c354889101862b5c0ccc2ed06ba1da2077c095000e033406380cf002611d4052c6a11d4a3acc7698ecd06f632942fb85f88027004c23c8711000e033404a8e9f0f26004c23c8711000e031470b808101860b348dc4013800e033c06380cd012a19943508ea51d663b341bd8013002b4a1c53540139d6619c433286a11d060d741a28c0c800f02540cc800708ca08cc009800b087600242b5863d1946067c97a40138466001c23280ef0332025435082cf07720ef431c8635077e0d0431d8013002a1cd422390b5014a15a49298e868ad301644c440a59d4611b47544015833203bc00382330026119416786350c7202cc04a807b0d423a9448d86591d0617ac9268a6b04f62b4a009c2cf08ca005405280130e6a3a4c236920e8467001c04a86a10ad2205c8c1863d192e0dec6528ca90c3e08ca64bc0072516205e003846514e6001c077881725b632ca56ac1ad03cd205e04a81990fa746e43c9c3c50ed34abc9614569800e15a48c1863d046611bc85a92d68c7b001c0778ed308de17e68838ec28ad747847564569800e06640528e8f0d7a10a4236863d1d31029623282ac802b3a9474682c92491001e0cc80950fa6001c00a800b08760024052819f80b2017c3508a6b15ae2b4c30d827b0bee184c883922e814b066400380150876002400587d301de025403d818b00b2004c0528ca31cf22b5c569861b0c261af491c91e5016a48dc6b840a5800e03bc3e9847500273a541638012802b001c0778199012a1a8416783bd002a029423c8639033e111e12488172255067e00382cf033203bc35087d3002a029423c86350c760ee41df807b00b242d474381cb231502962fc8e82802b1f4c00a80070d420b3c1de834107720efc077807b00b2467c39087190f3e1f84374872f016a0b940e5863b1b6618d200ac007059e1f4c077801308f24adc3e9819901de001c167801308f2328c31c85af0e6a3a4c35083bd068201ec0c580591cf242d4363923923d9004e35083bd06820ee41df80591d2a02144708a23052a111c74140078fa603bc0cc809500f601647348007251202d437187e30e061c9c3b480a50ad2067c7598751220e3ac43c985f725d610dc00980150886067414081ad052e0a6c70c80d90145067e734807b0d420dec42b81a3033e15ac00880eb01da06b413f829705360a648838ad526024c8445c92cc95ab38e47118e7700a63a5a2b5c6a11952329432a8ebf1da515a605280ef1cd201ec02c87d30332001c94480b50dc21f8439780951d3a3a3c1e283c119ca33a430982e4814b03bc734807b00b21f4c00380b50dc61f8c39387030ad215ac0528eb28ad703bc0cc809500f61a841bd88570346067c00880eb035a09fc14b829b0532029471a8e1d1ce6246c02980bb013915a69448e95014b11e4539400781de39a43e9809500f6016470980b50dc21b8c37287e10fc61f74365872f0e061da438e8007014a3acc73e8751220e3ac475592eb0b5e0f2485e8eae814b0254350837b194a441c052915f1d1502960778e6900f602541bd81a30006039c3508ca900b2467c7558063068202940b081572605001e0778e6900f6016405a86e70f921e6c37187e30ed21b843f086cb0fa6066404a80071d660a3473e8e8f220e492475880b90ad642f475780370792019c21984170886) (ReplayFast.packedGroup 6 0xab415781cf1d6e0bae242931e855f01648e942ad88ca29ca149c07f000e06e46818e590d42020c0d580f51c62058c8da81ad002a114493e917f0d9a1f8c36c8293039e3adc98d91cf1c3211240484293802a06e40038d031cb21a8404181ab01ea38c40b1845122fe1b2c3f086f70dc201fc0738059016a052c232846d09e215e475b41b9a20e06e2119c6430939063e23f82cd031e246a0dcc00702ce0ab40dc92890e2224fc3c982ad03724a2438886a1010606ac07a801508a224fc02c82331c8e38cc749803302c601f414980b508ca32448c18ec3216a3b1a149c059087d08ce15681b925121c443508083035603d400a8451127e016403f8293046602d2149c00702ce4a242b580590dc21f8436582930bee111c71642938dc21f843658059088e38e20dcc2ad002a001c35186a10526020c49f91b5035603d40dc81cd0026390c7278e47090215e42ba90b5239e14040eb86551c92117c7068e4b0c86112493989408373005415682930d42020c0d580f508a224fc2fc82ad002a0a4c041893f08a21a840d5802701ce03d417586710cca0d9453581b9046711b423790ea8373483403f86a1010606ac07a80e708a224fc02c80b50dc21b943f087dd0d961bec4c4863d055e06e471f82331c550abe03f8059016a1b943ee871d0dc21f8439786d7052e001c0b382e1231e184495791a5047a10b400281f30696024c71e82af1c1918f602c8e431c5e18f473d4a6b8d42020c0d580f501ce00a449f8ca3194d0a4e0038e670e22395c72e8e5300fe11bc1498917839a004c39ac8b91c750a4e0668085000e059c02c86a1016a1b8437286e70fc21f743e486cb0e5e1c743cd82931c760d2c36382390c2207c47364293819a021400386a11172398c3548735004e03cc14982951c4e0a5c05c917f05c20b740b081710c860efc73091f31cbd1cd6042800700b21cd496080631ca200bc01b81ff005a0f3472d4735800e22e4731805902c2055c0ac834109e2141c11c856d1cc2001429480668ad71cd472744779d463a342fb8eac85d71a840608295122d0ab62418a730906005400386a1055a020c49f91b5035606b407a8a6b05920bac05781cd03a2004c7218e251c8215e42808033239e42d47258e0d261a49cc14d841d24fd0bae00a8483055a020c49f84510d4206ac07a8a6b0592039c02c856b0af213c423b8e791c7e38ac740807d02c6052c37b86fd0fc21f2436586e705d602d223bc483002a0ab404186a1035600a420384830ad615e42788015055a020c49f84510d4206ac07a8a6b0592039c02c85af08ee3aac03e81f70e424c2c3cf86d30dfe0bac723834b02a10bae23390b505d515ae00a8483055a020c49f84510d4206ac07a8a6b059201642b58e79037238fc7158e8700fa058c92991d28ad7005424182ad010624fc22886a1035603d453582c9005211dc203856b03ee01f402c85af26163aac23687211c9a38dc3cf834b02c64822535c6390c6a030c07192dc88ef38b423b8e40855b001c72e8007055a17d672a85f502cd17e6740856b9c8e38cc23bc34b02c620ca228d1cf1c2d02963508083035603d449f8e2d1c82029473c4441a16a397a21fd1b10dc10bae2288e831c9238d4052c16322fd00560038167014a0bac3a880150bee4b6200ac2eb002a0af474742eb814a1a8c23b82eb25120afc2b58a6b0e22121c043843f08823aec98842eba20e029423b800702ce016433886650d42325c041893f035615ac1b2802901ce03d415e82eb0af213c46538ca90bee3a047238e3303ee0d2c0b185f9029932a649f8e931c8207346514ca780b2393c74e8e8b039a0d2c0fb89890bf31bf43e4871f235a08fa175c2bd0d42020c0d580f501ce24fc003816700b2004c2fc8ca30d7a4b5c7408e471c6607dc354834b02c630540a4827b0dfa2c743e482eb0e3e3224308823e99471a8404181ab01ea039c49f800702ce016403f846f0bee39e47168e4102c60d2c0a486fd0f921b9c05a80c7239e38522fcc00700261a8404181ab01ea039c49f80591d3a3b6c4c4807d23061bf43e486e70bf202d264bc00702ce01643508e671ca63974388807f08de021494182a5057a0a4417e915b1ca2383c06180131cc607cc06382f50d5246943088af28bf3031c2fc4711800e4bb223bc00702ce1c4423b928925fa47a42fb910708ea3b0a535c00702ce397c733886124d111de003871108ee004c06080bf014a1a84470893f0356009c07380f5052a441c48b847508a1238623a8e5e88ef030405f800702ce1a8423b8cb708fa397c76181ab0bee009c14a8e948e23030405f80a5000e1a84240801314d6238449f81ab004e03d438891070b5e4a240038013019e11940b380590b92325c03e80b50dc21ba43f0879f0d961f2c65185f725ae3b24354863f0c4d328e06780591c9e38e476e803302c6107c0324c97890e194474e8e991d361aa431f841f1a7529ae00384810026029406780c1017e1a84470893f0356009c07380f5052a441c48bc465000e059c02c891700fa02d437287dd0df626242fb8e811c8e18f4719498980b2393c71c863d1d15245e23280c1017e016402f80951cf2390403f834b016a47bc91d48e1819e119406080bf000e059c02c86a11cce441c9348e5d25060a94148807f1ca2383c14b80b5006a11249168092902f)) (q (ReplayFast.packedGroup 6 0x9fc14b829b053237bc6fb8081009e204c06a8df1013a03ac0d6819a85d717dc95142a580ba4a92146c6a1182230342168c088117001c35186a10116021415282bd052a007417e828d1cb239746fa8e531cce383c06e80c322b617e431e844711c2398c22f8e6508921aa42d88d60851b0bf4350808b010a0af414a801d000e0bac6ff875101ba030c8ad85f90c7a111c979828d0ca23ae431f8dc085d701ec17e86a10116021415e8295003a0a4414b82a5250609e433886650392456c2fc82eb0b0e0d94223863d0ca211047648e811d963b0c96b863f0b621aa46f544418ca21a8c22f84410c3a17d4218834b1b823a0c31f8e888beb17d4909861b0c22322230ece8b0696187231ec0dd003a1142223c0dd0cda1994223461d9da63b148de844918750bae00382eb1c0117e607291a28b0f022c04286a1057a0a5401386710cca161a175c0071c1211bc6fc805d05d517d66348c81085a31022c3c35d0adf05f40ab42fd8116120c15e82fd0c691106351845f0d424bec7248e0d089232646a783a318750bae0038e031bee37bc01d8449019603c694a80928117022c07889171cb103c60e481c71c42029645c8e44811747643388665014a0d9407892ed05d6022c7588e7d0ea239142fb834901da017463592f3090215e427891a702a1022e338866506ca1a841bd808b1d02391c765805d03ee03b41a58c1518221aa430d8ec7047e12042bc872109e21e7c37f8150811719c4332836506f6110406e808b0ad30d142b444318a7e4bec1a58e8681170dec350884710923034608842f0a7e15ac2fb843101da3a2c76d848103ee15e4278819102a21bf437d87c90fba1afc3958705002e09fc0cd802f01160a5c0d6809d1c4515a61a38e3e88a309ac0394441800e1a846fc8df326263822175c0f125da19c433280a506ca3a3c7498e791c823a741a5846f05d612042bc84f1032242d424085790a0215d40038dfb01ba1a8c33686651d2a032c70a8081008a456c220845b22c6111e039826b0ba91106022808101ba028404f82e703ae25fa175ce9925e21aa463740f181e206662fa8e5c81e303bc16186710cca02941b286a30332120c31c85c301e2456c2bc80810a02117c1758eb126363ae470c8eb50892106c43342eb8d420dec424885710be215421690ce81e303bc16186710cca0d9435180f101ba030c040845f05d63ac49798eb310e23862175c6a106f6212442b885f10aa4bec216834b1d010abe22f804521b903c6338866506ca001c3508df91be637fc93280f0833303bc16186710cca0d9400386a31bf63a3c7498e791c8203741a5848301860204429884f08be10b442640a5814a0abc97682eb033203740dc817d01ba19c4332835d02ae008400d80c305da499a0ccc0bb055e029435182eb0332120423a85070b26491a21fc3451d150bae00386a11bfe3804704837b0bee329445c9264855f029400382c301c2120c06188b900320bac1578df485d703848d442af800e1a8493291eb1bfd0a4e942874e8373489c873419982fa161a052d1d91caa02940dc88b9000e37ec0be8e9d01ba39547498e8f1d321aa429f8891018601dc3388665033106e67498e9d08de39e402e81b9016a22e40038dfb02fa03747498e990a7e4ca406588a11c2906e60038dfb02fa3a7474786e70f921e6c95a846f0d5214fc2b784f10b0d063e0bc806e814b001c6fd80dd058605f4241809581860064038401584fe00440fb81a31d0214fc7434007802a46fc04a8007031e005204ac015000e4a2405281b9239e02a404a926b24e2196c7084095800e00540dc843b014a020c16591b50d420ee41de81d9018612141a980951c86073c75440a5802a001c35082cb077a0d4c944809523da1c448df82ea8017121448d4007a20e00543508293010606ac01391930d420a4c04181ab0036009c0dc8015000e059c21f800b001211dc8e780a924d63844114832d014a17dc14d8e1a814b1a8404181ab01ce46d40d6924f127e02540558e2d014a3904019816324d90ab63e486f2852706e404a80ab002a001c02c86a11ca6395c149808514460b1c14a829707720ef40f891ca8527001c04a80ab002a1a843888e55059e0ee41de83bf068215a431d84830c69063e0c7843a812b441c00a8095055e46fc2284095802a0a4c35082cb077201641568083236a06ac07381d90186119422080b500fa01fc04a4441802a1a8416583bd0682016437086e50fc21f7436586fb2436005435082cb077a0d4c003805923923092156c01505261a8416583bd06a60d0494480070e22476471d81b91cae0ab49054293802a19c43328293055e24fc22883610d4d0abe0668015000e2a22149c0150d420a4c04181ab004e464c15781b9002a001c0b3805900be1a84220800b001211dc237861d0c2a187c35e8a7704f648ba220c293087f005449f82cf0f890abe1498015055e0b1c21f807d00fe3a4a21fc00702ce06e400a8293055e0b1c1678477001649dc02c80b50dc21f8436580a50bee1ad474042af927e1f1400a42938372001c72b8e5d1ca60a4c23684670882398a149c0071cba01fc00a80590d4202d492586e50e2239543ee82cf0e3a37541de41b9a37e00560dc92d9000e06e46818e590d42020c0d580f51c62058c00a845124fa059c03f82931cfa4a2474785f70ea2) (q (ReplayFast.packedGroup 6 0x684005801303723a7c9448e8f1d62001c6ff86710cca0f1424f835f05d61d442fb83171cde0ad414c8a28862f001c6ff82fd81b6481a175ce9f000e37fc06d92891d1e0b341278255003a07f42e2806f1cde0ad49308161053214cc75b41b9800e37fc1c1825f01b64a2422091b70571002e00986650372068400541b983720dec18b8013251219c433286a100160bf424f835f087e1af42ba82eb088e391a2bac6a11c9e0f041a38c06893f439c9129266887f0b34338866506be1da412a85c524c210fa223d2b3088d10fe350843f14950bf618b83c4801706e41bd831700264a2400386a11bfa0bf41e2800b07823232005c00724ca436400542fd800e37f47008e090dce42d432a85868373004c94480070cca37ec0d0800700264a246fd80db0cca0bf40099289062e3a341e083c51d261a8c70a849f1d3a06e474c90b50caa3a5422f86430892331224fc01500250c5e00983172512072424f857504be0e0c22082b90be701148fc444184be038415f86710cca0c24220801d103a0d7c0be80768aeb0dec15f9289000e1a847008e090dce17dc42f915a893f03840099289000e19c433286a11bf6097c1c18e6b093e0114933806f1c8205840c0805b01da4ac493c833906be38b437b803f06661f845ba8b810dda064c08a449f80264a2470a80071bf6097c74980e1057e1a8c33883831cd60ae419c83090882011c912804b1c5a3a4423081af0666112c4d4444184be038415f86710cca499c1af881d04aa008c2fa862b26210bf602282fc862f0c5c009443f868e4bea1c1c25f0ce21994024879124ce0d7a18bd177057e171494e42fd80de061c34d427f83fa08b20dcc53f070506861318698814b06841434015890629ca009c6710cca022c00a8e591cba395c00990b5014a399c32a835d078a17ca052ce57216a397c729805d00fe39641e280a50cb6073439a40a58dca1f7438e80a4802700547298e5d00fe022c72c8e570ce2199473180131cce1aa41e2835d078210fa009ce63000e37d406d8e571ca6396433886650cde004c1e2835d0fa60f041a28c290ac6155c60d8c1f0b2206e428940139cc639640098e5300ba395c72f82fd0dca1f7438e83c5014b394c02e8e590ce219941ae83c1068a212c377919f0592395200ac08b000e01ec00a8dff1d6239f474f805d04fe4c6c052865b0dca0f143ee86fb062e05840be8e45069249e213fc27f000e37fc06d8e7d0ce2199475b853f0c3a0d741e28e2921f239bc19c8e3106662e045cc834906d639140be88f084ff39f474f805d00f618f41e280a5090a15d42bd931b01a2119c0038dff01b6196c37087e10ee609fc18b8d71093e075c14b8449088102960e380a48c7b001c6ff80db1d3e39f43508e211d6e14fc1e286c108f21bcc747808505920a5431c85c3003a07fc31e46f38cca39f40038dff0de6032470c80450e23436c34d46f383ee11e4236805d00f619948d285af0c5e192434c46c19d6e38840038dff01b6017403d8eb305fa1b8c37287e30fba1c0c37d86c11c8a03b41a4819d029206b40b081e68d83036c0dc46b5809642c230ec7511d3e19b433286530baa3ae43208dc0888348a470c427f890a18ec323862f0b863ae200ac07b0116001c0e48015088242d413f8e011d023a8c7658ec300ba11ac06880b50dca1f7437d83c5062e05840be8e47219e49e218bc0db03ce4894038427f802a022c22090b5062e09fa2f9c3c10c3a190c2f98e828c3b1a846498d050746309a2f9c85d0c2610fe1a28c28862f0f14338866506ba1ad42f98742851b0a341cd8c4685d71a841bd82ea84ff072403d86a11d5a3a2c769805d08ce034405a86e30dca1f8c3ee87030e4e1c7413f8085087e0f048c38317047109fe0038e0901b6072403d8e9d253607dc13f82970536388c9148813035a187471c46bf9906186c9094587800e1a846fd8e0306f617dc4e14441802a022c33886650d8211047518ecb1d8e1aa41ae90cf078230a2220c6c1002a022c33886650b0e11041ae86be8dcf001c6fd92652642381a360c08b07891afe1e086b48d7b1a8423b929125451ad62f9885c8b0f161c76d43838d5233a2058c0850d4202c414840158116005404282c90d420a4414a81ff07060aea31ec26f00e517d62f58072802b022c33886650d4200547518e9306f60d741e290cf088f0f04603443181b601c217ec0d108d202d200ac08b05fa42d422386b50bea1af43e980450d6a0dec07190b5039214fc00a87e30e9a0f0407190b503924afc8d48430802b01ec38187270c7a005235ed0b50116001c93287d28beb0dec04581c900f61a8415b85f5053603245918827164e14fc2178e87016a07dc95046b5a16a1102223d0b5088d1a9e37380b48883161c75442fd8116199417e8441090a465a220c5871d0d0bf604582fd088212148d0465b88ce1b02220c05d03921104223837b03ee161c767846701b601ec75480d1016a1b8c3f187030e4e09fc31ec2972452204c0d68e370c3b03ac0cd44478b0e3a62220c6a30d420adc22f844106f617d42238ea51d9e0a6c29f8b228beb387c2c3c53f0fa5111e35084491642326414d853f1d51110633886650d42385474c8e950a7e112464c8d4f07460d7461d42fd839201ec0038df91c0637ec6fe805d01a2119c1bd81f7016a1b8c3f187030e4e) (ReplayFast.packedGroup 6 0xa8c01d82390e421c643cf87e10dd21b0c36f86ff0e5e02d400b809302a20b841e3848b09e242bc82c465b80fa07dc379865b1f791bce0fb807d00ba0d2c379834b0ad707dc03e805d06f615aa379cf750536203a377d02d200e3f1c7bd807d03920dec076829b05061cb43cf8709033606bc373d0f91f3d1b061d286bd201a3f4c35f804502da437482d46bf869618ac37b87e10e7606e41ba46bd8d7a3ef40e6834b0d8207dc03e805d01a6467c38e87dd0e520a0414b81650d7d1b060fb807d00ba034c8cf87210e3a1e7c3ee86ff0e52052414080e9052e1afe8c28f988d7b07dc03e865b86f60a1c39487dd0e3a18f602e81a1233d18ae0e4805d069649e21d2c04501a640b48038fc703920e94068904521b6411c31e92050c5518f67e380ed06f601f406982830bb20b540d681a1252d18ae076805b0e521f7437d814b09e213cc73a9048874b3f1c076902d06f60e940d681a10c3b0f0494b43a581a648a42ec82970e4e1f8c39883c105b9063e0c783a5202117d602e85f5081a1b2c2d787e1242917d60318037257641da220c029080d063e0c78441206240b478a90071f8e06842c345d980fa0204143828303ea0a5c91e901a8b0f03b40e480cd00b20dec03e85870346066c0d68565209217d406a85d88beb0724066805906f649e437b87e10d96016403e92090f3e1cb444682868bb305840b58569208d15962b086b902a2159437f8477075915862b18561255a0eb22c3c05900fa1c1438387dd0f921bec39592790506058c14b88131f3d11060c781a1088115d62c884b4888301742208f09201e40347de80cd00fa07dc0e6919f10661c740b187dd1f321ca440982970501110602e807b08820dec0fb856b850e4a143944441888241422b4c58903d111060e484408a670a1c24fd2210e0d111e07184b0831f063c1d281c90342111c818902d1e2a3f1c1e080cd02d24afc90484778f3e1d4a223c1c9088e3c8c7eb8f7f02d2031c419444783920f0414984419fa63c7c21fc0cd259d0a4e02e81c905264afa1d2d03520c63c9c7ee80cd02d20e0e0e38317869220ca0dcc3c120a106d60e4837b233e0eb438e87dd0e9d06ae63581a1868a0d1c7e3418fa00e4044784900f1f7a0d2c0668169039a20ca078d1bf001503be3ab8770816301248874015808e063a009c7e10e01002e00386710cca1a84005818b127e004c1e2835f02ce00547008eb11d46391c95983c1180e02c49448e9304f60e9415b82b5008a034c8e140b18ce21994005893f06be004c1e286a1002a391c9598ea31d620f0460381cd00b6001c700818b02ce020c7408383239e46d40d58e1b036a039c0648e3301de47747498e71016209a416492171d9503be8cf827b238d0056005818b02ce03bc07892891d1e17dc00a875081e3002c8e780ef1c3246d40da8e310072062c681805b00263a7c0038dff0d42020c0d58027035a01fc3388665127e0d7c3368e7d069203c40d08e8f241a0a5492b82c904d21d4432985d51d72190435f8c88834303248cf829b220103c6077800b0316340c1a480071bfe1a8404181ab0036473c3388665127e0d7c0b3831714ae10b452840ef801646d40da91cf031619c4332893f06be059c00983c503421da4217842d087e4a2415b80ef01e206e412d8e11068e0e963508b09160e0e6c58e41b9801624fc00983c5239e46d40da818b0ce219941af81670ed210bc216843f01de068435080830356006c18b8347037103c6005893f00260f148e791b5036a062c338866506be059c3b4842f085a10fc94480ef0342036c04186a308ee0d1c16681b9018611e422f40efa5120adc03f86a11c8638947068e41078200e4064829b01de2ccc58f83a501e110fe005818b0ce2199449f835f02ce004c1e281a10d42020c0d5801b239e1a8c2b481b90e22117a1c1c34914990c5e35190b708bd068603f91b5036a06b48e7893f000e37f46f992311bde37c402d81cd0072068404786d90fc61b8c32d80b51c0611b485a8e068343001c14b829b241a37ea077d28910ca00542b540138016062c0038013251203bc2ec825f1c0237ec2fb80e1062e3822077c013001624fc04186710cca1a840d58027102d004e005893f0316020c00386710cca1a841b291cf236a06ac0da8027070603bc0098d031bfe39f470c8e311d1e099493d833b1cde495c1a4843e8027020c35081ab004e0e0c0738029236a06d407091cf0316059c49f866d0cca06841358441062e17548598012851b00a400d83fa802715a4351845f00260a3472381651c65110649f818b02ce473c04186a10356009c1c191b5036a068400d80e1232110fe1998af487071a8491140ef8016473c0c5893f0ce219941b281670d460e0c6818eb11cfa386474785f70ea203bc1a48eb308be112452843838d42020c0d5801b236a06d407091cf0316059c49f80730341004e00986a308be0a347498ecb1c8e3b0c70d807d039a052423580cb23ed0c5e04182eb85860c620dcc1b90ed1068600386a31bf238046f98df11bf606841a585f703aa0594704890901de10b422f890283431da400386a31bf238046f98dfb069610b42fb81a11c1203bc22f428d8ed215ac21681a1069639e42fb8e8a837310b40d0c28d182d066602490c88027016c02e8e3e8017004c94481990026001c332800b1bfe)))) (q (q (ReplayFast.packedGroup 6 0x1f5e09490c2836b01740da47d580fa49d23e7c54f22151f3635091148f9703840f6438580f20e123e4c007217d019e02c806680c70164031406980b201a2032c05900c901ae02c806a833701ec0cd423980ba08e2049c07901250a1603e8284850301f4140419d80f606720d1c07b0345023e03c808e886b01fc21a423f80ba08fa11dc05d047508f602e823c82a3016c0a8414b80b6052a0a6c05b0299053e02d814e8293016c0a4443380fe10ca21bc07f086d024603c8090850f01f4143443980fe10e2141c07d05051f0e3ef87d48f6b1f7c3da478b8fbe1e2a385c7e50e151aee3ee86ba8f7b1f743de473d8fba1cf238ac7dd0e291bc63ee86f08f571f8497146b38fc21aca3b3c7e10f851d663f087668e931d643a447398eb21ce2387c7590e1d1ea63d587a88f2f1eac3cb478f8f561e3a3c1c7ab0f051d963d5876487971f3c1e547b78f9e1eda3b1c7cf0ec51ebe3e787ae8d871fa436147b18fd21ec23abc7570f991f063ab87c08f431d5c3d047798eae1de23cfc79f0f951efe3cf87be8e831e7c3a047178f3e1c5a3cdc7c90f351cfe3e4873e8d6f1f8c35b47138fc61c4a331c7db0cc51f463ec86628eb71f5c33146c38fa2198a1e5c75b0795005e36180168d771aec00b46b78d6e005a359c6b3002d21961bd81c9074d217e02e919e90bb03b402d91d490af034c022806e90ab11d467d48538d164562426c0532211212e02b90c69093037c85c484781c64342050c08101410a56042829485170214145428f810a0a3a148c0850521209e04290aa871f1a841c7409f8102027a04ec0810139028e04080a287231a841c8438d8d420e3240bc0832149069604181a48353020c0d440f1885203c2407c689223d1f4e1ea90ee8ee7037c714477180964372393c0071c111c960038e068e3b001c7024719800e3802380c0071bf91bee0038dfa8dcb001c6fb46e3800e37c2370c0071bdd0e760038df485c7001c6ff418f808a06f40c08710816b05c4803865b01a640b405a82970ed248a205ac04501a602040e3805b206201f417183bf0dc206b40eb839d05020a0c0028379031e0ed43ee80c1059e1b94399904d016a0b84235863b096a41121cec7290e4e1f743f1818f0e6200fc170901b073a431c82546e1808a034c36cc081013e1b3e85481ec85c7061c8238161008a034c04080ed038e016c818807d09160b748c781f50e66119480d87dd018601cc13486fb059e052c82684f305c64124822865321a1196e02280d300e10e763208647209a0184822418f82ca03b40e3805b0de21bec08a836724f105c60c7839d02e240d2245cb6b050105c682981f7202201ec831880d1f5205c47c080c9053600e40d7916c82e340444068fa920a607dc03d90631b7e3c9c066817102c2122a0b8c80d1f5240446df8f2720c6414c0ae865b02e2141c83f465b819a07dc03d848ba2fe1b2c3f0872525c90e760c7865b0e020e743b844478a0e3e1a1cec39d201a3df478f880d1f4605bc0d7902d1e3e033402e81c900f600cc8bf86cb0d9a1b3c3f087e30fba1b8436c8733016a024422381b905c9111e22184650c76122c2239058873b203403e87191f32401c7848f7500ba07dc066829b05021ca439387dd0fc61b3c38e87310e6a467c16e8161073a055c01486e28e3301f440681c906f61c643b947939de606bc774477380fa3dec7cf829b01d606bc141849f03351c063808771a01e40c43a9d0510ea301ec1bd871983ee1d42380c65b031e1c0478f902d019a017404080d50ea605840bb81b91f460d148bf86cb0d9e1f843ee87190e6608e416e81f3052e4074027809d0ed307043524753a05a06e40ab80f31f460574066850720b605c48bf86d1068a1f2439f83748ea30a1c381c7290fba1d42380c07d0cb6063c38081f70e0605840bb87510fba1ca4143837b1e123e6439a874384fa1d0a3a8c71d0e8701749314735819a45fa381c1f700fa055c0ae8027003600a407380fd01e61c0c78480cd0e6a1b8c140833b052e0a6411890028e6b074428790188dc7017403e87290e4e1f743f1871d0dc63aac05a87098b5e1194203470381aa020429981ad0e111c0606a807d0cb6063c78a900700b203340e4837b0e0605840bb8f9f006603ac03186cb0fc21c04392819b035a1762381c37b039203540ab815d01ce03cc7cf87030e5b00cc066805900fa0efc0f381ad03361c143ee86cf00c605c4390c507208d1c0e01980e700360dec0e480cd00b2035403e8711035a066c38287030fba1f8c36786e30e62018c03380b505ca05c4232863b091e411c2ba90448e2303540408709813e42a40f4465b8cb6063a383c03b042d1bf614087270e5a1f8c3cf87310dbe0b7404783bf15a90a4e1a282928def0a6c14c8f768a6701f40e4837b0a66066a379c3c521cd1bbe8fe87268cb705f40ab801b02fa10c20c7c18f0cb640d4831901120a63f7435fc1f701da071c03d805d0d7e3e0414d82810e521f7438e8349233d1afe0fb805d0692467c38f87c90e3a1bf43ee81490e5205941408fa9052e204a32dc65b201e40c48288fd700f607241bd80ed03ee0d2c14387290e4e1cb43ee87e30f3e1bec3a687090c564afc0cd8161077e06b406d81e68cb71b04377865b201a3f4c7be807b039203b41a586e9203a012406d92050d7d1ba6064805d03e6) (q (ReplayFast.packedGroup 6 0x3dda4c4c039011d010603c804103ee01f406a8813037a0a5c24583bf03ce06040bb87e790963bfa36cc7e70501010603c80d500823bcc35f8f11009e1b6414b809d0382262236cc6bf1e221c640fb807d09160efc3b4804f0e32035436c49898e321a92020c07900820a5c92881c10cb605f44b0c84b12c125fe01380fd15d5258672386a490970d24322c85f23362172020c0d502e201e40fb807d0502122c39491e30de24914398823905c225841a4836712fe03ac35f811500821914450817d1f8a212c7f34645808a035432291a91fe925fe02280d523523e4a4b0c1f700fa122c1df8961008a03540d686d892371e3c3e848e181a601ca446c379077e0ed2426c07d05ba122c39980052432018a40ac3cd07f51d4e0fa80350e430a0440a8062891300ec0fa82d5811e443414040b5852e06b4928409380fa0a640fa848a80f305c405a8f7b01920a6c16a901b01263e7c0d7803900f2023c36d921909123c540b7806289133dec7cf8039019206bc04786db23ea1bc407583d302c205f408a8fc706ce21721e9c0490861024e7bd80c9053643e478a803107a6058403186cd0da639fc36280930c0a0b821e9c03105aa406c02980c905363a0424483bf0ea602dc05c888d1f8e03cc406815906ae0f4c0d6808f0db6486403181750e410f4e0798053109a07ac86b84c30a8a14ac100867909ce0f4c016488d806205a4367c6cf06820eea3a9c03103ce06b404786db2432018c3a0c17502d2411c7e386bd81e64cba244c03100b2032414d807d05ba01e439987310e5e06b490c8e7f23c6018c0338093050605d40b4818d208e3f1c3d580f321ae0564244852b208a038c0f446b18d62018a16ac0c9053601f401d81f50502122c394929f077e48648fa87150dbe085c04781ad06da0d9c42e80631f8e439c78a40b5816a0d040b88e810ea63e7c07586bf2036013c446816111c2034406690451e2a436c0be90471f8e217437c86ff0422478c3a086bd077e0b541408005123606b408b84cd09a240fc22a83fc9237035448bd0c103d923860b0804f01aa020403e88e11e2a00cc03186d30d8a245c48d81c1013e151c0f643d187a60f4433c491b9d021a9248bc0d5077e075416e8297013923860b0834102fa3f1c02d81c710ba43dc353846501860b3c45cd04d08e211ac82490b5208922361a087531f3e1afc80d804f1d0221c63b4871090cf072c234921e8ea73a04409818f0fc20a5c78a816102ee03347e381c72412217494f90f705021b4400280628d9f018c358885c816b02d478a80cd01aa3a043a9901b009e219c7cf81bd0fc2027c36781610306018c0359047006e107481f84552089219e80d80cd1d0200cc0b780630ed21b3e36986c5009e0354740809d013e0a5c16e83bf0d9d207e14b82308ea703347408035053207d435f82811f3e1ca43f0921902c2018a05ace81031e3e7c02286bf203636fc7e380b501a2411486d87730d3d1afe14c803f074915ae22b86a4874b07d41998281042e06e638a872882e3002c0b883a50372403c828906303ee0dec1a086be891f036c9014363835e161a153c7a90afd06e60058171074a0d8c806856b1efa0d6c0649053039201ec02e83410ea63c7c01881b9054e1c6c4c191bb103e39fc3698ed10e5e4074033806308ca0b943ef8175091e024482d90590886219c07184ae854f414c7be835b1e3e06e41a0823903e6407415387df835a06bc7d1817701e61f7a40fc03101921c6c3898e7f03e60a8c10c860907090a9e01880c9054e01e23a9c0db02fa1886310925d20391886064803b03e60a8c11c871b237639fc397808f05ba06b41df90e686c70e942b5800b02e20d040fb86211eea0a6c1b182808c4307dc1b186208d83491442f4621850e0a041bd829b1f0115ae1d2856b20c61d4c807456b8ad60e9400581710d82403478f80cd20a6072403d805d06820d6c40f816102ee06e47d187350d961b4c8dd874b0f561b1411e83ab08ca0b942d786210c7618bc830481f80161f847d1816f103d219e2c4859120ba11a482c481f819a414c39a86d30d8a0f043f4c2e50c0e0b723f2d0c109691f8602687e08fc7033439a80631f4600bc3f0c1bd0e211b061d2856b00161b040b8474d850e478c3a647df909a1bce0ac869306b91b060fb83410de63c9c42f871b1306478c3698281052e204c3608fa88de70d040fb885f0e36260c8f186d3050e0a041bd82971e12204c7cc86c182de1cd22c3c0eb0a6515ae1d2800b02e20d042c39063201e15ac82846bf850e0d8e394924504710d6e1ad866b06c5161e02280d30b0e414c8d486c08b0f011406991a90b0d1af60b983748b0f0e9435e8fdd0d7e40421d2c00b02e20d048039035205a40c41bd83a51ef60a6c141872b25560f0443243a5a06a40b4818800b02e20d041d28f15200e161c7e380cd03920dec379816102ee3e7c1e08033074e018c90c874e8de7401c0e4837b0fbe1bcc0de8f9e8de7401c1bd81c90de61f7e06a81e70bb20efc396c72b25560e9a379d00701d603542c38fc7019a01640e4837b00f606b40cd929722de1cb4949815908ca18760148404874b401c81a902d06f640c4005817106820e94379818f035a3e7c075861c8acb07442b2456183a2158203cc07924011f7602e91a48d8f017436347db808e01c23ecc07d103d) (ReplayFast.packedGroup 6 0x417c19884bd06fe07ec2d98384831f036c0b88079002e4034022848b031e07e60e382d4831f3a4c0c78fa301d6011404080db00f601741ca84b3047208f400281fb03f207cc80e86fd2526487c108916f23ea05247e9817d24ce1c4413481ad20be06740cd81170b660dfc25e83848dfb119422380c320b20b3c3b990610b62417a259c0db0e3e43dc0a482d48917011406d834905ab46a47e9401780f201f40fb84b3053603241408729248a005c245836b10bd005e03c81f709660a6c1408729248a4864064808900fa005c245885f077e0d041a48fbd101a3e6437e80391e120b54398c1ad21cd12ce00b8f750966058472e80d50fc23e640b788a11e111b060bc8070896701e400b8f751cba07dc25988130fc20a5c0bb82811f7a1ca41a486c08967005c7ba807909663c243989003009e03540fb8f990e6a1b2c9158281052e02740e08e5d0d4912ce06a8045181a011406a8e5d03ee0d2442f871b23c612cc1404c158a1e102a606d1a91f7930261e68b22980f070c3524b9981e6055c09b8341065a2a26544885e96eb0d2442e4489853e12225b5c31306fd2cce31d85f0965f152c27442d585360b5203cd00700f240b2591c50f08092c8623a84ae963f03543f247978f2e150206cc0d90386115c04f4b09879a1404202497f80560fe2426c41d00d51f9e2d88641220a08ea36fc0c3059e41c2331c7ab2629111e232846b01860b3c83043858e92198a14ec2cf0c6d01061e6840c802f010400b80cd00f205c414e80b901c60e140b081df160e1b2c03186fd006205dc56a4385819a07dc223884d0fce25fc14d803105021b64394929f24321b7c0338493070925fe02e807d02ea05a47c38f71101a03cc1a0850310be3e24433d24510cd21360fb897f053621349158280909b1b2c36b80cd053600c41c2808f0db2019c0d784931f65111e06681f7109a111c36591bb245608e414083410536203456a444780c601ac0188ad51f0a03cc20e844702b121360fb86fd0d9646ec583823906822132583c1f7237648ac4d4c239050e1c861a0837907691bf6066873500c600c47ae429d8082005c066807903ee05c414e86fd02c205dc56a829b00621c8237ec1f70dfa26a40ba81691f0e1af47b849a983ee1bf406680070e623ddc0298ad5101a03cc1ab834f0682056442f89830da6018c03580371f060f444d48f8715d7138c1fd49a9800e108420e8f8b1f0a11d428590f4922f108420f8f870b223e1214ec01700f2245c0b0884b053a26a2535c50f081926a60b081f724660a042d7872924322c1a48bc041002e01e40fb86fd1eba245c1a0885f13061b4c4bf8734922f01e40fb80170dfa01044bf89168dfb033403e829b00621bf24bfc16f1eb9245e03c884d10e307bc53581e6909b03340fb807d077e122c4d4829705362b540ab801b12fd1bde27885af0819127e0cd849f050d0b6e0ab80270461010600b80cd00f207dc03e80d50082058416d8813037a0a5c0f383bf09150b6e0b78161019a001c43882db1f351afe90c806680830354066800703ee1bdc0208813037a05dc0c18297109a0a041df8729243201ac4258ff3122e107438340418dee010402780d5019a07dc584871b1306478c36982810e6a01ac57582970142212c22a8f931f6605fc35f4b098dee07dc45185af10962c1c365922b053a0a02583c735160e05fc7c94b07819a1cd40358aeb1f6a107485e8fb280831cc44258fc502ee0a7402046f7853a1bda575c0cd0e6a018c01b8fac8def033442683bf0ded1cc606682990ea51bde06a81e703de152400386a48d7f10747da4041819a07dc3a982811f361ca490c8734802f01e400b873102c2010406280c91dd249747bb86bf21f23d72020c1f700fa1bdc0208ee88def058406d925d0ded1f9e0fb807d1f0a010614d80408def07dc4d486f70fcd21c60fb829901261f9e140836b0d821ca2398c01702c24a0438c87e11de61afc78882db809e21c2020c28109161ca4922836b0471005e03c8017018a03240208ee905b601248d48ad485b703240fb86f71eee0a04394924504720d0456a86bf101a3d72020c017018a01e402087190fce013c16d84b3852e1da404e42db82e201e402087e701a23cdc38c80ab018a07dc14087290e56478c92291d10e6208e41a0884b1dfe203477980eb15d60b6c16f83bf122e06b40cd8379076d0b6e0688f370156031431d82db160e06b40eb81d503360de41da80c10966026c5974b07809e1c642b5809e95d7013c38c887092c343040f747e783ee3c4414c82810e52491411c834112c23bcc40687e692c31afc788404181a2031403c804102fa2bac0e0896095d705f43838045013e262622b89608e0f212c7f84041808a0314038401780f201040fb805d00fa1c1c774829b24660a042d78729253e47d492286df04720d044c4880d1dfe071c076814b1da213c4232840d078e0f3400b803d1e552626774879313123bca383d0f90e0d2a2638f873f06dd1c1e06d8707009201c40be8ad505362a2256ac84b1ee12a260fb8281253e1b7c4258f931ee200e40d7808e93870b3c18c470781b607dc4d483bf0dee1b644e18a7302fa1c1a539c1ef14d715240e249c383ee1bdc36c89a9077e439c383c1f713520b5c14087290e2a491411c884b06ce3f143838f70935301f4049848b0536))) (q (ReplayFast.packedGroup 6 0xb041e18119203600d42ec807882331da4658407980c61b341088119037a3e7c075807887c3035c78a83e1037a3e7c07580330a661b7c0f881f50e0a406c90c86f1009e0ac40318069022a0284067832d208a08a422a8267207e106482546df86f607240cd46cf802e035c040803d1e2a40b480381ad1962406c1f0903505820f0c08c85d9819e17e4822411983ce00d40fa805900c604647cf83e582ee1b3c7e341198d9a1c4c10886cb00f603ac19986b3042e086c08c829707ca1b7a1f0cf151962406c01a80d71d020dec2ec87292432018c03480cf208a0f847cf80d9809a03621f0c5d90e521c5401a81f501d60ccc1d287d904360a5c1f086df813a014481f46d787720eec191839289a313440cd40d981b21a92310c04501ba32c41588357a15a02820dcc1f5050206e410c42858272050407b8338807b005c816803d06ae3dec14281811f3e1884242c039090918860cc901a850b0f0c16080dd0162079c80d81ad03ea00ec14f828501960e9414090451f3e1ca435a848f0e2a40fc13582190b52412a142c29f007607d404786d724560a14268c37907710d5e1e182c11d0202d40c08f9f046e406c1a7c2651bd108de01f83a502e30a5c3b49250816b0374450403da05a401c00b903506f600f47bd80b520360994024926706b606841c88a4a816b07d41b186e6807b401c81a81c9205a0dec00b80b502fa06047e381a11f3e03b40a4803d0df2406c8b78cb1035a066a05ad02d200e40d41bd80170162215c80d803d1f3e204c0de82f321ce0e441ad81a111fd00f60fa80eb007e14cc05a83a4802f005c807817102c200f4791817502d205bc8368fd70d7a3e9201ec237018a05848289281007908de82892811efe0d5c0b0843082e3005c807903102e208dc1a78f22896703cc0af434fa0a2212c7eb84b3018a02b406780c720d63dfc040806120e241447518475069e16bc45187230eae188c31d8b1e869f11d475190bd080e102c83383d907ae1444283867920da0d3c20b880d1f4a13ac2688d14896707dc03d805d09663dfc01880630d961b348dd922b1cfe084442f828106820a7c406901f1f4a03ac0d786b3022e02441e384cd08860f8c833861d80ae0fda259c1f700ba18742d78621096641ba310c0d5010201ec0e5862108ca11c436f4621a5261eac8f186cb0502018c14b803310263e9230ed23311460a5c4c188130da63e940198062891746ec45143858c3a056211bc0db002e4144818900f10963f5c0be8385046e00f67bf80cb20d61ad4833803d21f201c47d28049203e121614f83a4870b005c8289031201e212c7eb817d01b608dc7bf807106af011c0248fa5203e06bc2444237802e4144818900f109636fc7eb40c9807e01e61998114802f01e400b80c902c208dc78f82db82ea05a40b7905b1fa61af47d14237a5023df406d8161046e3f4c31080db02c20d042b782d5803601c211bc16503f343e47d1418f8d8a1fa2064c079002e40340b8818f018a034406480cd20b23df478f8081008a122c16a885d070a1bfc4c1823903e640743b9905f0b62270c830418f82e201e400b900d031e3c7c1c18fd303f23df401880630d9a084416d81cb20ba08dc0bf817720b63e8c07581af022e13441ab9056853b121414e43578902302211bcf1f07063f4c11b801b0e6908de78f803100c61b341088e7f0d9646ec1c18fd3046e08e40f8801103e640741ab8fa301e61cd6287815886af3c7c01881af022a023c196881e85b73c7c01880630d9a39fc36591bb07063f4c03d805d0f561cd41ab801b02b2055c16d834104791cd60bb8fa30e2306bc374c0910c1a023a1abc05d00f63c7c01880630d961eac23291bb07063f4c11b823d0b5e0b6c0ac802908190b6e2d784651e3e143c82e846908e2416483090bd059e141c82b905b082e1fe489542379e3e00c403186d30d8a1b34108834102ae20340738fa3035e045419982db203907e600b8079201a063c78f83831fa605c4749808101aa111c0fc80b3039641742d990610dd205dc7d180330e6a1b2c36691bb0ece08dc11e85af0902143c206802907b20f5c0af8357069e19e211bd00d01d601ec11b86230c8642d482c423780ba16bc11b86b7078e120453546fd8b62190431143cb87961d6a374cf1f07063f4c22381f90396417474987e30fc21c4436586cd0da63e8c0d691bb04221b140758033022a0ccc80e82db047a16bc25945b3859e4392259c48118290b6e196834106ce3b5416d444780f60174017804d009e01440318fa3203a415c36680eb03e60ccc10887130d6e04641bfc3e5043507e606a808107063f4c03d805d03f205dc7d187350d961eac232844701864164167906108e241740fdc58b21f907e606a808100f63a4c02e83950fc61f8438886cb0d9a3e8c0d680130f5608440758033033a066c2328115022e12f40618331059e0dfc830874708e21e5a0c7c017201a036c0c78f7d096607e40fd44b3805e011c0248fa3203a03ac0d782a30666023c08a86f10db507ee00b818f1efa01e4806807b02e20e54218817d03023f4c7d180ed069221740d7803903f61ba437c86ff203a39fc1088983011e045411c8297065a07c41144385869221748cd823c83f700e40d780eb00f60d2442e86e90df21bfc80e821122de260c1348115022e06740cd8239047a) (q (ReplayFast.packedGroup 6 0xccc00a8fa285433c7c82980dd201a0a841f184c1069e4072260c081068a072403d805d03e608e44c191c51da10f8e78f83e30333066480e43e3858641840608f1f068a072403d805d03e608e438f898321ee3b4431584711fa64174287817d07090df607580c88543414c06e900d077e0a8480e82650fed0a86022834503e608e438f90f70e7e18ac1b78fd3066606363608fa280f300f400b8079031a0df41f18f75006207dc03186cb24560a8414043e386fa001c1f186cb2582018c80180331962301c7cc43e385820f0c58343cb8232400a1bec3cb06fa072c1f180d701020b0400380c30232120481443e3858207dc96086cb237648ac42f828706820de41de43e18842107c7c38f85079a141c857437d86fa0f2e160800701c20f0c58386cb00c600c40198ad50fc63d721bec3c301ae020416091c507c9063603c818d007a0df48088f7500621d0c031437da02207dc1a2885f0e36260c8f186d30502018c14b803310263e620c6c01701c206320cec6d50ef212820cacf7106c63e4a0c6c079007a07dc03e805d002e1fa40ce81c906fa3e0401880630d961b348dd922b1cfe084442f828705020d040c68195053e203404886b320423ea422183c7022e13341f1861d20ed0df60e4800703ee1d4c4098fa901d600cc03186cb0d9a48ac1088287031a032408c9020833b005c01e80790fd207dc03e805d07960f84143837b06fa3e0401880630d961b348dd8e7f0422217c45183410d0a06744068fa8833b004c0ce43e180fa017439491e32432491494980631146119401b80310b5e42ec7c143cb802e00f403c87e907961d4c04081f700fa01744098fa901d600cc03186cb0f561acc23283c701860b0c2fa90850a1e11c484043cb83ee01f402e837b07c20a1c0d6872923c632c490c924525264b0403188a308ca00dc2d790bb2049067607581af0d66067404881170b3213041f183ca8fef32c40ea88d08fd307dc1c18fdd06f60f8414381ad0e52486496080631f8a00c46588f708ea70a5c1588753204101e600b873500f11f8e1e181770fc307bc0f387d98a921a923cbc3c305820204061846507ca072c2408f3a8f27212c7e24747808e1b0239ac2c107861b5a396c3b50ade03f41c943e583ee01f402e921f1da2491494f89a880f3005c070803d002e01e480883e51e11122e2a7845a87cb0f940d687031eea122c2448fbd200605f40584703837a3e641a287031f7a05f4058900310be0ccc384c71f0e7e0dca381c345037a3e640e686f981d2052437f898310bd0f960fb81ab1eea122c7de817d0162400c14f83e4891707dc1a581cd09163e64247826510be400c38d829f23c60a02245c1f700fa017401c80e902921be437f90f70d6e260c35383c70e1208fa0d5c1f724a20a5c1f24079807a005c03c81f70dce06ac793837b06c60a941438ef31dfe1ca4245880c835712240d5902104ca01249338190835707dc1bd8533050e039c39492450c7a06ac2b746e7811207dc0d681af0c9a3c9c3c9837b050e1ca439591f5255618ac3678eff0dbf05dc0f3464d8c9a3ea4023818110963f7487383bf173119360fb837b03920a1c394872b248a4aac31e90e707230efc1c8419190963f7203cc191007a07dc03c8f271dd20dec29982a5050e03ac77f872b1de605dc95581bd0d9e079a03cc191007a07dc03c8f8106f614cc152828701ce3dc4394856f091749140d5c34110bd01e60c8803d002e011403c81ab037a1d447d485d909163f740be80b1067e408419988f88917020403e805d038e471490f4079802e01140c8803d058601e40de8751210a3ea4075884b1fba05f493380b104d6408484180c90b62122c37645d981d61bc48fa80c90506408413292668ac30dec3818286894707dc1f2c70305010e461a283a6832306440d6803d03ee01f402e81ab1e4e3ba41bd81c901020a1c8f191c5252506ae01e81f700fa017400b81ab1f020dec0e482870e52478c8fa92930c5611947b8817d01860e443fb41ab83ee01f402e9251052e0a0439491e323ea49140d590e70c7a0a0e5ba8fdc8357011404082f324ce030c23292930392071c7ee4191835a00f403cc017058607dc03e805d07ca07b403c858b03223c9c79e8f3b06f6072423880a48323005c16181ed0b1601f402e90e706b617647c08f8d1f123dc41bd81a1035611c42b0819080f3005c161807d09460a0c2ec8f2700f23cf22ecd251008a0b9c03944a3a0fa3cdc1bd90e706b606841c88c1087cb07dc1df82e907ca3e041bd81c9068a1cb414343e5a4a20a4c793428380fa3e047c6807986f6072423580a4807b005c816803d00f23dec14190071e2a0f94063803109461b3473f82a1011d134600984d08947031c018806287cb0b040638031035a06bc7cf80e107860f940f34283807a3c54816903500f23dec063828307c2401a141d007205a00f478a80791ef6031c018801700c603840d78f9f035a40d40e4837b018e016403d86cb0daa48ac3a587ab0ef20a1c14181f5052e023480d85d90d9e0c1418582670c76412c25190450c9a413423890490b1607b2251c41f094615ec0f646cf877e21941a0880d0341176616188b888ab152c35243e187c21b2c0318003000a14ca1f0c37b002648ac36f8011050d01e600b80d7010200f478a8e81205a401c36783e1206a) (ReplayFast.packedGroup 6 0x37400a8f7b06c640d41e18870802b058405a4013802e00f401880c5015600e474980151e3e033c06390591efa03648068e9301d23e8c749808b05820f0c00990c1035a07b2047c27d0475022e0f98fa320a60ccc1a287090471005687c803d006200e400a8f7d201a02ac00b8fa3035e022c16083c30332004e07581f306fa1bb400991bb03361c8411c408b8072403400a8f7d1f4600c4062803d002e023c053808b1fa5029e829834b0c561bfc4c1823903e60f8a047d053035e0d140538265069d005687c8017007a00c40628039201a3a4c7d18015058218841e1901d03e600fc199808f035a0df437691d723762dd411c8fd306821cb2047c1f321ce49447e98297011e2dd2074c119203903260e080a388b6028200ad053068a3e8c00a80a3035a0dbc053d01d03e60df411c91bb0dd9028e8738cb124a23f4c80e82970c5607cc01f8333011f085c38b86fe802b3a4c3b483bf1962494480e82f3002900e601880ab018a00f400b8039000e033c063808f202a3dd405180d91f31028e04080a3058217e2051d0110066001c0fb80a31f7a0d1442f871b1306478c369828100d20a5c053876903ce02740bf8051202e105c80940a7877e2a2419983ca81470d2c37c408f806200e406380cf014e02ac062803d002e023c7c280a301921cd47c040c983ee0dec143872923ea491431581711ee1028e7ae80eb0ea23e041e182c1006607dc02e8b070d961bb40348ad5014606b424f80c9022e0de47bb83b50682217c38d91e30d6e0a041ef82971f060c141f082671f15028e1e182c103ce07b40bf89171f0e3e2c20b864f1f060c2c85e82970b5e48ca047c0310072033c062803d002e023c051804d037a05e404f89890e0d028e047803d03ee204c14b82810e5247d4922885f068220340d08282811f005c39a80310072033c00380c5007a005c07481a700661d44047804f20420e9414b87690145023e06287691962027404790208147001c2b580a2834f07dc2b08fa881d307dc2b0907c807300c4055803d002e00e478481a71eea03a487c8f9881d3121407490030692099402492671f79069e0d39011018a06ac1e181bd0302079a0d5cf991cba188411b9002834f06ac0d38f75030202c4801829f094506ae0558f99034e3dd41a280e9890a217c801871f04ca012487b92671f7a03a40a441a78e0606aa01cc0170e6a00e20bcc3c3037a1b7a045c17d14e6439a01dc2c10dad00e601c8017007a00c404580d70302123c058826b02f23e048109083019600ec14f81b920fa16a435a907682f307dc1bd82870e52491431e817190be0d04406408b820e06f432680d6807300f40fb80170062031401c8195011605c40bc817d016206463a88fa91f021214810417982f206420b8c1f7008a1d447d485d90e5205c414041959e4e161c779417983ee0a940ca4079834e0a1a01cc1ad01ae1b9c01c8265009232c49338ad48073035c0d686e7007201e40be90e7077e04541498f80822b4944179885681af07dc2b08f26812b07dc14b82810e52491442f8345074a408203cc79300f22b5401f9251011f0a5c1d240799e4e3bfc1a58644807319347794031807a005c03c8039011e045404a8f7d0062018c3668e7f0dd1025604a8fa31d26301c06b4115812a3e8c80681ad01ae3df401880630d9603841e181e723ae05dc1ab40d7812a3e8c8068e9301ae111c658809d013e407414b81f3006a4b0436586cd23ae1c4c5ba82171fa60cb40798455027d0256806803300c61b3473f8095022a1ba47be4115a01a00cc03186cd042202541be901d1d26046204ac03300c61b3438981ad035e3df406b84471962027480e829703e64962047c03900f2403401e801720a60d141c1808f1fa6407404a905f04ce0a841a2808f203a00cc03186cb0d9a46ec73f823903e205e401980630d9a08440758447056232c411481ad065a045204ad053068a023c80e83831fa60254150cfa305423df401880630d9a39fc37487df10190a861a2808f203a0ac44094095868a072403d805d0066018c36586cd23761eac73f823d08ca16c483082c3012a05e63888f7c812b020499b408f83e64b0413e8238807301e401e8017012a0b0478f80dd201a05e47be82a107860c1415c848f016240347be82ad052e3e8c01c808f0db605f48fa835796ea3f4a156c1af091e3e8a150c0dd04ca09ac80e905f05423f4c260803b03e601ec02e80eb066606bc1be86ed0dea0ab435987170dba0f1c10d80910b52110c82b804b07f10a86132901d03e60a820c6c483080d05e60bc85f31e3d05e678f80dd201a05e40c681c723563f4a0c6cf1f1d26188480e804501ba0d5c398818d058203ac06484d10dd917d618d833886af3c7c7498621203a07cc7e982a186922dd437f8983047105e678f8e93008a0374179835724a1025603c9053002e3c7c806803d068a0a840bc83e3068a072406e807b00ba07cc11c871f130643dc768862b08ca3f4c0be809489831d1c7d1417980f23df4829803d002e0d1480680c1058641840bc83e3a03a0dbe024826524ce0d6c52f4179839201ec02e81f3007608e438d871f130643dc768862b08d611c47e9905920ba143c1c290af02f20f1c7d180eb0d6d0d3e02480b103aa499c247835b1f4606bc4c34015868a07cc11c871f21ee1cfc315836f1fa6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c0a3851b021a13dc88d84d48dbf1ce43c246dd91220e8c42746db9002182c40346d98102021417d82b68daf180441a46cf8c0a180c43a46cd8326223a35dc6bb10491b0636086030bfa2292360c89b0bf6227235ec74907011aee30588508d6f1f0c3f646b58042055c8a1815e8c9b0b1410282508c7b0afc0fe825904a1083655a8aa307d22a42105c20b041a19e231ac07d1da118ae0fe825d04a118862c485768c3b03b41fe45f380fe11b43d545d983a2487a2e7c129067d05ae0b5814e8b9715f42b64587871606a22b4c67d0d591586241840a8517193c23a84b080df0af415581ff0515012606d804900dd14ce22484451eb513462ca859718f5130e7b0816b1e99130607180d51ebd128e2fb8014893f10742098fea8913174412b44858bee1892223c085058e030a1fec05b264d0fd602b802c87c71674348867887c307d414c828087bf030405d82510797007403943b58c860b921d2c0fb02bd0e4628083838902102a0fcc47b03f10c3e1c582c707690c1e18780b9060d0dfe1d7832307190df685386aa86df14ec34f4363868e3f221abc4bb0a2e1352152c4bb05490d3e25d85170ab60b6e8a584d48563156c157d1450fe50ab63d487f0854b145c3f984d505431dfc3f64293824a0cea141c66b067508de2a286a484531514273414181ea06a209dc141003604ea10bc70b0f49084616383ba83f30f5420341db87ea007c1fe41b98d161a6a0d7c5570b0106ae18e8392834f12ec0d0c77d09a5064618d819083371a4c1af4199898613aa0cac4c309d10646349815306bd05e63be855b0f4a15fa0b8c2c70771046e11185f4823304c4276411785f6195208ac2f3078903ae3d28580814f029c0d08349206903a603f846f0f550366040931c81af1edc3ad40cb80a2027a064c4810a12205c0ed8570818f00dc066841900cd02d6022809e814f06847ee40a581f615ba051c0bb017218d204ac3470291024606e804b08a100c6115822d063e0cea00bc41b0bc9005614c81f50db1004e00b8013002a40b40188f1f02c20b6a01fc05515d500c60b0803f20b200c406580b51ef900fe87c816101ba3e8c0b9816520b63f4c86d801b00ee15bc0ac826b0d261a62018c161016240740f9805d201a416401881f8807701ec02e81c922cd00c60b080b1203a01ec0758173007e0ccc82d877120ae02d47be81af089a024436d86f10e2a1aec1bf811a802b004c00b8031002a031401d80cf018e001c0b0809501463dd408c816f1f31028e0038161014604640ba87511f0e3e042c881708147001c0b080a3014e05e406491f281470f0c4b04095800e05847c28119022d00ee01d809521f23c2204ac0a500770054062801302c2005c01d8f091f3202c40b99003202e00fc3b883a5090a0a5c7ba92510382011486d80a28077005406280310026005c04a873501d2058406b80b1032200ec0fb8161022a06b406c40e982c216440748171878607ba074c16101ae02c486d80450321025600a80c50026058400b8095078646fc3f04095802e004c018816101ae02c40c880170026058401880d701d204540d681c10129045608a90e681d305c4052c015018a00c40098161002e03a41e191bf014905c60188013002e1cd40b887511fb905c60b281a681d343e406b403b80763ed40b28ff2807705cc0b68f928073172c2e78678802b0054009803902de3e640b0817502d2405c35e8fbc8073005c00a8031002603a401c803b002e004c018801501d200e40b880e102c207bc2c881798ea205d483f403983ee05841e1803902ea05a483f86bd1fb905c600b80130062005407480e1000e05840b883c3014905c6070817900ba01f40b081ef0ea241f40ba816920fe3f742c48171101905e60fb805d00fa058401c907d02ea05a483f8fdd01e62034281817186824204433885e8233038440981bd009a0ac404f8455050903a639a80e8822f05bc7d940e98ea2029a064c1f706f60a1c39592ab03920e42053c16f1f5102862a686a4802b00c40fb801302c2005c0708015014e43e438c8f0901422582053c0e103ee05840538f091de603240d68195078607bc2c881731e71032607081610192035a053c1610162029c7cc900301d206b42448f75008a436c0b9901681d305940b98fbd202e164486f40a782c202c407080a7035a03a41e181ef0b1e22840e240e983ee064402290db01b3069c075853302e641fa053c0e103ce02c41e181150321005600b80e1006207dc0098161002a43e438c8f090142029601e81e681430f0c793803986f61d343674015802e038401881f700ba004c0b080a7002a3c2477981731e7200e40d6819507861e5c539403981c215a40f38f3b0786072c23480391e4d005600b801301c2058405880151f32400c0b9803f202e0e942428771052e02947ba4015802e004c0b080b10062038406c801503220f0c5394015802e00540094095802e004c0b080450162038401881f7034e03ac2999021007e05cc04a907f055e028206cc1610162038400a819101930f0c0f340a781c2058479b8fb30162409c01f8173074a121484a82971f0a1dc4052d251008a0322045c3d907ae19e2018c0311e2a004c0b0816f0e823e7a01ec1bf0d4900c600b801302c203743ed8030807301f41bd80a48063005c00981610162406c7cf900703ea) (ReplayFast.packedGroup 6 0x692575c66109a92b5607184b4954719f430b86aa9523060c34f4a8983061a6a539cd890c2e360a535c36714c5278e309861b1b0922de088810f116d2226292888893b302ec0f6432b805a0cac26586788d6b1ad489184d29353158c6ce498981e60d824b0c36718cd198e0688662925b11fc32a491b8c22361a48bc55b0b010d5e088835691ff0fac88c480b8a2e0444405835691c317f42fd8da491730d9c64148a786ce3182452c6170ad122864fc860313f9225e6b3851d1a25225629185171755224617d83c4911f081416282949113148c28b892c910f17ec2fe8a04910b17ec2fe8dce910317ec2fe8d7e90ff21fc5fb85fb17f121fe30185fd1801201e33e8806876b03441da45d980ba17622e5c4690b951c0e0e5870285170394145487985823b6204ac1cd012920de02b88368867119c2194873830e20923fac54f0fe91226166848890e30e7c8a0445181ba1142003c00721d919b62e0866c808b01144704827858a209a434c5eb080d219e16480c290cb1204584485d86460d72374c10f0dd121662f6912490af0afc12a485183fa094a3c8c34901a509f611e827d00c5096612c8790909f07dc11f46dd8dba213c30286031aad213e36e8de10c12358a36ec5fb0db905ce0b98eec9097212c8818d349097185c3098d3090832eb4689811113b10a9608882a4907f0fb41f58a8e907b14248b4483ba336053a069c1f3047102d606980b4906f099c15581ff045920d633c83d11063167c016482f879a42ba219c3c9088a10ca416c393077920ae2e1818c90530d14363482581b601da021c043082216a41f747e181c21f82019c033019a018a318c1fd04ad18be31780c10c6119b6333866d0ce609848ab82bf04a1086e0f9823904361c4c38d481f9dee05a47cb476981ba1da203ac07700ea02ec00f8404902f152c276480d897a134a405c77d0f4a16120d0c4bd034120261a0830e900f185c2da48018c2e0e7c2b443fd819a1eac1fe86cb0006018a3ffc1f70fb91fee96586fa8ff303c438c47f79e6e112c775465d8cc2197427a47f58136118a30ec1c70c390cce19985ac8fd312ec8a647e38d161a623efc23f233605421bec37d0f451f0e35782a7854e1fc23ccc68d0d311e5e341891b22991e4e25d914d0afe1dfe3c387a28ed309ac03b431782d20c5a107c6730cee083a3adc1f304751d4e09e81370ea3153427346bf8d7e1dda3a6c04b00e91d2610184068c5717243154735817605fc0f74731817602e431c472d87820b92381c53f03451be60e892ee81db071c07681508deb016c0e78ed082ef05dc0ac46f181fe142c0af46e7839a054216cc07f0bee07dc3ee823b24661c8c16c87570c451b762ff85fd1ab11b6e2ff8d5e8daf1b5c36d88b1021e278a36dc10b0222251a36bc8f5136604345e446cd82b2008406146c184a2008c06146bd8d421a9235dc6930cf11ad62ab85408ae3026c15b40a7814e1b64360452b8be21a62257c22305650fde29c869a814f029c2958828811f023c03340a78d6a1aec05381dd0e561cb41fb88310ae21a6c257883c8ae3200404380210032020c29b853b027220bc3fa84bb021a051c3738f8f1f2614fc41a44af8d6a02fc05e8689107618e41de883f0c360e8c7f2834920790fde39681dd0d6a02f404284af101209ec1de880b07460fda257c72d0e561ad405f80bd010612bc0c983bd0af21b342b8827b110a158c4534571810a020c8028345201512be36e84af04f6223a257c72d0d6a02f404283bd07ed10b608686e887ef40ac1a48fd0814f1aec35a80bf016e020401280190e5a1af4053842d0ae21c0c0dc85150df212bc1fb86db10f621a44448873097a0f9c26986d70ef644842a084490e820d2482046db8d6a1aec39686bd085a15c401280190df20fdc05f80b7095e1bd439886db0e6a1bc441646db8db620aa39ac49107ce41041a48fe88e631b6c41747038d7a10b437a88310db742b438145718102020c2a68853038a075409987fb06d22102216c6db014e1af439686bb0d6a02dc21680bf010621fc2b887348daf3dbc1a48f78814f1af405b80a70dae02dc21687308daf21fc216d14303d1029e3a4854f0e5a1aec35a80bd010e0ef4053874d0dae10b4439855710f11d3644a888f0aae229a3a4c6f50d491cc64408557110d1af639886bc8e831d047b984451edd1d06224844b1fd11af635e87410d751be62a786f88e8f075429e474189e21cb435a80bf017a0ef42bb81d50e811cb605e802304ae1cb48924741810a020c366873907460dec3ff81471fa91af627886bb0d6a02fc05e8023010615c435e868904ae0ef439886cd0e720e8c36e819310151ce67f0834920711af605b869b0d7a14e40f4473583261b367df834920111af635a86bb0d7a1a6439684f1017e15c436687318e6222242b188968e6315542ad88908d9b1ad405e86cd06920d1c1de90388d9b02140418fbf1faa09ec366472d817a008c12785ed04ad1af627880bf0ae20c540418837100220bc41a8193097a15542a18fbf068e1af43cc472b8a6206e2390d0a70d591be60438081004a006437c47118fa21e0c26947098f061f42383c54f08bd1c0e30686f08df30fec230452b8c1621620cac5450a56065237ac0bd010e0ef400546cd8d9a2022378c60b10e91bb629291328dd312ec28d84d48dcf)) (q (ReplayFast.packedGroup 6 0x264c21383b11362088c3dc89f8876327444c983b1139e0c4c3b289fd060221642f78ca313f61a6432989c50cfa1a2c307836913da22bc6f489d713c212ec4fc85951d6a035e06b85b48f73182c4ce43b193a2201445083010bde32d432c865307623a123b2c60313f1109e4e88427132516ee3db87ee884f27e442c89fb0cfa165430189fd060217bc32c85bb0d3e09dc24387b90a2a017c4eb87651d6a109a2ddc85913f60c042f78d5b0ca608d430785ba9d6b176c42c89fa9d67015c73a423381a208ca758c05926113abe2e490ba808711140214ead8692217a755c085058a030a754c5951d4f1a0c3884ea58efa1d82751c0cd00cd3a8625d84f49d3f0d1c1a28fca9d3b044426c4e9b86261b0a74cc2fb0ca53a5e8a4822e887f0d2421f45318d1614c268fc09b1a3d38662a68e1882ef03cc0bb4e958d1a38e22b2c05b0ac92c0602d8b009d270d140694e918d8a1cb2747c413006e0192746c71f0da2018c002823a8c3b01ec30e4e8b85f20ba406145318a621a72744c22306713a1e190833a9d0b038c92d4e83844643c2386c4bd021a135438691509d030aec15c82e9052939fe2ab91409cfb05541b046678cea199c1af44d7897a135a730c54d1bde049c6f84dfd8d2637f2511c1fd1c5d0f8e18d83e28dc31c0451186e083df39840f74e7b9cf641ea73ac0871ce939ee84786a921250a4615e8290848309042024e79818202ec1824a23944649ac14d86fa903f207c0b781651e0539de07d81569ceb0f3c01647558eae1d52739c2cf07791fee163829486e30dc43fd42818bee0a02738d317001539be0ac83609cdb054c717819b1cd70b2c1284639859e18e2734c481080d1aee18d86ba8de71bcc1ad410589960412733c92d24a939965318a77072e2a32688cd11258a2932731d06520460a6482a4e6181720ee272fc1210059397618f8321005939661928e589cb713fc33c4e59864e00b2688c39f074629921fec05d07f9225644a8d111785395e25f85632299395652b855714b11c1e04d87069ca7049419f4e518aae28f270bc36d1491250e70b895b0ac62542444c8891285393e4b289598aaa2562726c55b0aae2afa645cc8b07463062725c8c1145e28cc1b588ba9adb1a346b64e4981ee03e433c4e47817607ba6b6c32706b9347e2a7846094d729245358a8c9a330e8c39c493787362292482c937120a149c28c8958926f35b44a685211a31241668f851b126d23b6482836711d938167028bc29c8b175c34f42418d1e1752107c241041d390e335869a9c830f342044e3f897a12ec6cb4e3d89762afa718ce31067138ee30885b48d5733545e7836718ad198633f86610d551e5625f87949c7314ec34d45498a921af271bc54d09d120c62ce88309c6b00ac116466190b613da2a1c6610a8538ce3be8c929c63087c112802c9c5f1a4c8a944c989920f8a716c0d124811e5634381470f2928b61098a2c8f2b1e542a14e2b8e12135a713c52d0d3935162b18d449c4b14f434e4e2386d231524a7cc5906d2253a710d0ad1681387e8a286ae9c3b014c13f4b6596ca17ec30085fd16cd0df61be85809c37155c2ad8d969c33049c29c84e89c2f155c2ad894e918323041b6836711793856670836d12b9384e67c836d12ed38465848b409c1f0d9c6364b1386ce2c4a706c36d12e938261b389088f2b1e5427b4e0786ce30fa702c3671891380e1b38a829a2314745d449439286344428f892a9c031a1c27b4dff8efe1602649c7a50fd6324a390c3950e421dea6fec4c90cf111ce23992549287147429489429bf7148c0bc91189b831a6434f868b0a79324e33f855b1925346e2ad8aa280a301440e24cc99b8233223aec36718dd08461c98211071d1ace33e8d1a87df1acc3ae83ee86530ca41c64df982b20d6a6fbc54d024e14e4274866907ed37d624a8497174d37ce6f98be90aaa2f726f9c55b0aae2f426f8c0b703dd37be041808103892306460836914992486490890b06da307a490c36706d224826f4c5390d3d37562eb91249457016c5154dc7854e1aaa6e2c483080937061b38c4a96df17b487146b5897a1ad23cac78b0f292d965b786070c062d925b7cde10c162dba6dfc5450d7930362ab8c0c99e30e7c3f94c7798ee0d9c6784db38d22167c33c4d9d8a9a1af26c1c2c7051d35961098a209ac7158c6cd4d618d2220d26adc5ef060209ba4d0c9a10c16280a6abc10f09a9324e3558c930afd267e2fe899e9a9f186c33e86aa90bb092442e4b038c162c0a69acde30c123592698c5fd0bfe356a68ac10d11f932662a38c989a07156c3554cfb8d1a0d72672c3110d0a1b0a65bc5970c3616d25a6cb4d0c02182c6be4cb586020f125a6cb490bfa2d32659c78f0cfe12ec654c55b09e9329e3488360994b14d4345869c9157043c455499f8c02267a575caeb0669328e3468c6a993312a42c94c978d2244ba649c4871923183c3284c6b8bde1a625a0cc6b1681320619183af071d2176348885c968332043058609168132065b2860d1aad31ae2ff85fd0c022cf2027c04f013d24b6239892c98c30bdc32c4c2597ee18245df4c15897a12ec6c84c1188e612d2606c55b1b2104662a583f3023130263018dcc980f00a400f813c9803186c6db4bab803e08ba5ccc2f305752dd669b86031a552c7e264802c9613153c35e4b0781f6) (q (ReplayFast.packedGroup 6 0x5a476f80db02c201dc038801f24ba3d4404181cd04de3d5c12f826b1ea63d942d4821b06da0e9c1bc916a84df0b4c1e083ab0d523d9c241818d1056030c123826e85ab120c06d808510cd066606d84471eaa38a47a8819904d63d5c0f9823505aa08e438d91e307c23c8c7b385f71eba17b40fc419981b6111c7aa8e291ea207cc03b8873136a01cc0be8f5b0032007c0178f4d10f20d247ab82b304720a6438d8a190e26101410c819907d628721efc4331ea6098c2e483de886711ec7ae84751ebe120423280db1e463d9c2198f57012209ac547443381b638a47a881f3046a01747ae807f1ec63d7c06886431f063d6c29982d504721c6c3919245260a1de490f84330ab243827c1cf5103e608d406d916102fa0b547a6823913061bd2791c2cf1056120c01280c2938737542d889c31ecd0b561a080db1ea60d247a6856f02fa0b5278fc0d11ebe0314451823d1eaa0d147ac8475088d162e2c585769b073d9c321846b01a216bc06084f11b063d3402d81cd0fbe3d4c1628f550c6a3c263cf8f1e8fbf073402d834b0fbe487c35c9245002208fa3efc00d001e1f7a6c1c4011e11198e321866285b33d9c2378f0e84f311bc16c416b9e9a073c7b181c71e9e02cc2d784f103ee3d840b58f5905823d5c1678f670d1e030405e8e0b0802441c7ae85f71e463d44100802d020243d47b28d830fce108476f416b817207341a5823f0e3e43dc0a7816b02c201c476f40658b5e3d8402580571dbe3d4426180cf083a019436591bb04f23d54162875b1ea509e67a885af04f23dfc7a982bf048e3d5c159829914313e067a683531eb13dfe0fa823a9d0b055c7a6488d85323a14446925e9efb05a40a74f7b8a1e3d8a7bcc3171ea52a3e4398f5b08ba14cc7b0840f151d1e462788f791eee16c47b287730f223d427bcc71f21ee0d240a74f77869208f27bac5c907be101a281c07d243d09f60be8edf015a11940a98161068209f47af846708d63d747b392bb138a3d6c2d785d11d1e3d4c36591bb047909f60be8edf015a11940a981610682382c95d8eb9080a3d6c2d78691011600dc1a8827d1ea50fd60bf850287a30f441fa4f7382c205d42818f6080eb061c1c8850110b201d21e5c0db07953dbe7aa8f511eae0acc14c8a249edb07f412d82509ed3113c7ae4f3d819e019a79dc0d10c8e128279cc29905c11ffe03e87fe9e4f036c7144f23853248ca6c1c6410b62360c7aa88a30e461d5c78fcf1f0c451f9e05585b111461c8c3ab87e71e3f17dc787d1071eb90a3e32085b103e2003c00281f71eaa0b1c1478295052e0e2c1708f4f0e6648640338edf1b063d8c23881cb1ae1360e24080db088d1f9e6ea86fd08d611c47af8f630fce07dc7aa82c722591f9e32085b10fce08ec39187c11e1d35c602e87dd1ae207c40fb82971b063d5278ac5b1266a023e000800f011d10fe2d784810ba2170c7a98f651baa3c5489680c31ebe036c76f841f1e3610fc7ae4f1b80fe119c99a443f8902170c7b28dd51e2a030c06d8edf0ba23d4c3e9850f087e3d3278ac5c31eca17447a985af059e0b243168f591eaa228c9228733108e3d7c323872c88573d34261842a9e23382c3524f0f8c161782786c7bf0bc93c262358405080e13c428785070b5e3d8c7b086a903a23af631385cb0f361f1a434c4f10a1e21a47b184b508e21aa40e88ebc9dff11ac0678643033a01aa77bc33922923bce0298138993733341cd8c9a9ddb31fc67c8397195d323e7768c210746323a776c39f0736303a74fc50509fa19e24f2c5090a1a455a14fc9e504a90a6e14d829f05323db214dcf6905363f0a68ac0cd019e3f624f2c63104ed253645b894c937739640cd48058a663eba225c8051f66112c7af4805889a11147ae46bf819e1afc4024775888a20142fb8775260a10d2402c445100922a645d88c5022222a24dac04b00e51ce674f8738916722cc4f2810f136922de45b8d15137506a608081a89653182c5944c9d98ae32741cb8cd48d6719fc35942a185422032719c4bb1c66134a775c53b0a6a15ca772c01d00560fea6f7c1251bdd3b8e04080850571375601280210032008c6ea87489dc31a3434e4edb9db63b8c77082991dc93b8e14d829f1e1d3b7634f818505070a0c34c45a99ea216a47ad41ab810a020c0d54edb9dc63c341518f1a9daf180c6d34ed598e23b4e3018c749d9f181c58b4af58c162bd2766c6031809235e30588d69d97180c5c24e4f82fe0d7a475c8f50c1223aa4ffc3b113fd351e30186051a8d1a5e34b86509287250c727896e93f303444fc42f585ea0aea764c24f040e0ce2763c5010fa525fe00e897e9d8b036c0f44e3b8bba38ea742ce8525810f3e73883cf00153b0e02a84e69d83445c376c4bb2239160e37691370b053afe1a2823c9c8b14547224ebb85920a5275cc47508153ade2f7869e80cb00d40324eb58d8a0b72742d2bd05b939b68da839c966b181c3018b3493db006c4f64de9862a0e02511c6e30d4927e68c683b493db00a41fc49e181be01da477c8f311de156c47e49d7840a0b1412749d181ba0afc18649cf81f605624e2c47b07aa10324d8c22b04fe267618d80530675264e2d8875b0e461f042f048af81e6056a450c5550b012016233849c8fdf015c11847b98636288c73647658266452235bc6b70d5d109e1d983c48763) (ReplayFast.packedGroup 6 0x3d4c2288edf0bca3dfa2d4c46b070a16bc02d85a90bbe3d4c10285c91eaa3d9403e863f1e123b422efc5a90046177c03e807f1eaa3d7415e847b1db117968dd86cb2581177e02d846b070a07c490f9245069208fa2d4c023039e07347b18f59090221e2281c46b08de3d7c4308f5c87eb11ac90f403b80ba07dc03e8385068a00ec42f8f4f248a17642818f63039a3d3407d83f51ee621347b0458b9eaa1d0c7ac455f870a121c7ae844b08ce126a2accdd51ec910c6161925a87bf05fc90843cb869620ec11e43b589e210121d5c5071e990e160678264863316bc31b42df803e01c2147cf671eba0f54415427b84160a52066c0cd04cb005c76f425fa17a3d6a122c5c904a108d60b48ede833311c42378f631d8e3d720cac2ab0611037632082e481a34aec7ad40b19baa030c22382cb05823d547a98f5700fa07dc4e1823b019a1f7439187e70eae106420f86fd1eb63d7c2fb8f68814b1194240847508f6189c7b18f5f1eba107c0678f1b0abe128203bc483081901d631f86431eca09847ab4043868e3d3200bc0b101a23d9400b8f5704be21cc7228f60802f036c0688f651baa02c402181951ece05f413280171eb219040528077078201d2052cf651ece19041698f5b08ca120423a847b1ec63d7c32b8f5d08ba112c0e8841100fe21dc33140758162096c7a880171eb203447b28dd501b6030c75582451eaa029414c81f51e9e0b7c37787d4808702c400b8f5901a23d946ea80db1e9a010c7b1807509023d849888f5701ba0d1c1e0819881bb02c406d80d11eca375406182cd1ece4c447ab80751ec2005c7ac873d0e661cec8eb81cd068e0f040b683b5029e3d7c278858a808702c400b8f591e9a073411a8f670d52037412f80431eae1cec1a383c10e960eaa06ecf4d046a0a3c2d780b1002e3d647b386a9039a036c4398f6109e609ec3ce85cb1ebe0374859427b816219347aa82351ece11c400b8f590d5203447b2879f04f611d423d8f5f1eba18fc242427b8f3e11dc058864d1eaa01f411a8f6708e2005c7ac86a9039a016c0688f651baa036c1e5931104a63d5c1a086410df21894242827b1eba38b41ea82d5a1663d7a021c0b1002e3d6412f8f57068e0f04021428f8162005c7ac8f4d039a03447b28f670d5211c4147825f1eae0d1c1e0864107561d54313428f9ece11c405880171eb21aa47a681cd01a23d944398f6109e60a3c23a8f5f0c7e3af2147c4710162005c7ac86a901a23d946ea80db26223aac7ab86410c4e1f1c3cd85cb1ebe45c490385a91edd08d605880d11eca375406d8195859a0c62058c0d11eca036c7a98195046a3d840c3877105aa437492e8f55003e00bc7a885a903ee06346e285af0a0e228c7a6871b0e26086414c8f57069202c211ac0d10437145434f41959ea603447b28dd51c163d9c2d8821b0ee2012c7b0826502c205f47a68349032a3ddc20d871f1ebe43dc85e882f08ea0f34347824109e219cc33a814d01ce20d20cac0d11eca086c7a9804b1ece16c411a8f510eb61c8c3e085e50c7618fc1e68f5f07f642bc0ca884884cb012c218423581a23d947a98f670b6201dc1328f570c820a3a10dc0d11eca3d4c7b385b100ee3d6c11a83851ec2105410d82651eae0a3e2f287bb23763afc11d8f1f051e3d621c2cf67046a03447b28f530b620e147a885a90eb61c8c3e085de870b061c1e942359eb603447b28f530b6201dc31d863f0c823d7c7ab82651ea216a43ad87230f8208d47b08591109108d620a85e284373d442d4899280ef036c10d818700ed086e34f80d181b603447a982631eea037600f807281a3036c7148f5101ba3d64068826b1eae0d1474983c10e3e1cfc10d8f671056007c03890dd02fa3d840cc8f4c8437036c7148f5101a203747ac8e930e3e1cfc1358f5707820d1410d8f4d0087010c0cc8f608437036c7148f5101a203747ac8e93248a1ccc1358f5707820ed47af84750e3e1e6c0be838500e2007c434419982da0dd2068c0dd1eb208d406d8873136a01dc0398f611eb605840be801f1e9a0d6c415834b039a3d9c527840f1ebe1e44857401781b6034400b807281a3034400bc263002e3d92068c01d0596094400b85c91ec9005e06d8dd50596030c23a8f5f09063d9c31f847b1eba12047b184650bae06647ab865701a2005c7b087711eb6117429984111a19005e20d857d09421ddc3de85e7002e16bc7b685a9079a012c1fd8409032a349a0ccc0db1baa0b2c061848308ea175c1e1825f0ca2274206ec3df033102c6705818701623d64069c3c30fc102c63b8818701621da47b285a91eb603740a1839501a6437403b84f1003e097c3e990af06b611742258c3e81a702c47a880dd043601dc37f825f1306034c7a9443383f23d721d3c41904df101c1e68f5a808707341e080431dbe033418b81691ea6482423b86c507560e9c16e82e506f20a5c31d88271eaa01f490584650c323d9c16685d10c6d010e0e680db030e01d43b8925d00e201dc7b18f5b1ea2006400f80430e9e09ba021d1f5248a1d7c10d80d309e23d4c3e990af04c63d747af8f650792010a10dc1cd00b603b40a786e71e9e05840b480e7001a000c0088edf00ea1dc406d8f6324ba01dc7a8821b0e9e11dc38a924501a63d4c131825f1eca3d5c2d4821905323d54755846508ea3b440688f5e8437)))) (q (q (ReplayFast.packedGroup 6 0x3d640e680750c6a0e5c36282e4829700e47a6834900f102b613280391e9a05a410480ad0166119408285af00723d34073802900d61014278814b21ee3a347a985d10b923d9c7b2819908710826014846501ce02cc01c8f4d0d96475c1da814a83933d642238f54820b00a4082840682a318ec321829d1ecd053601b83850d7e12747ae84430879041603c834100723d3401380c104ae03b61a48f5280f301e42408f6300723d3423281cf08ea3d7c1c280e708f63d7403f8b0102c202ec00d8071046901e613280791eae00a420284cb09e2101c01c8f4d01ce03b42808f63039e054487b8169019a16bc01c8f4d1c163a347a9856d0ba204047b38f4f08e21872076c0791eae033401484070b5e101426590e900723d8428984c301da43dc3688e8d1ea617247b2842100d503fe066806a81fb3a8c002823881db00e47a680e709e21404261814c811f023c363407980723d34073802900f20afc16082bd1ea63d647aa8405080e13c42d786e72336213a03cc0211db101d601080751eae01e47a980ed033d010e01c804281db01d47ab80791ea60afc01c8f4d039a01f402d802708ca120423d84830d4e3b447b18f5d1ece4aac3cf85f70df21aa41a086290b5e095a03cc0391e9a073403e805b069601e4232848109061a9c7b18f6725561be203cc0391e9a0d2c0fb80751eae073403e805b01ce00a401080790e521d3c90f8287075a187c2978f6680eb00e47a681cd00fa016c0738029220e3d7403a8f53069603b403c921f08ce11b42ea40ed88ca120424186351ec603f47b3407580ea3d3c081810100723d340e6805b004e382c2b680ed01821194240848304ae18d47b18f67068203f623b86f881db382c03a8f4f0202040c2b68440816315b42034079a3ea49140a886f7109d01d678780e700723d340e68075034601f407d80b11ea60d2c2b28f6303ee00a407e840d09e21ae4076842f00f103f62d78279087e3d9a07dc48108f63d8c29f8f5c816301f401c8f4d039a016c0c580b10d4e43dc31a879f0052009c07d8f6701fa16bc2e491071eca3d7432085f70c4503f601c8f4d039a039c014840d09e20d1c35c40fb859a174403b40b1807200a4013846505b212242e88327020a103203ac0391e9a073403e805b0e0a47448fa86a700ea3d4c05882cd05b102c623280391e9a00a40108027018601dc2e88f6708d6130203bc257081a0d0427880ec80eb1c1492281f700bb0d2c11c403981ce00a407d8f4f00f601d405881c91ece0b0c16782c9059a3d5c7ac8f551ea603341bd805d007201dc7b182091eba1c0c236876c807307247b380ff01fa382c01c41c980ea07247ab82c1057a0afc7ac8f551ea6172c38d85df0b5e0d1442745df80ea030422045cb81f63d3c03a81c91eae0b047ac82bd1eaa0dec15f8f5303ee030401491e3050e17dc2e541c980ea030407f80fd0052009c70581c91ea6177c2b6840d02aa094a2efc1c91ea601d40608029048e101a2eacf5f216a3d8a0e4c0b100ea030407d8f4f00f600a40e48f6308e246b406687ff1eaa0b1c4148f58887310847b042d5a66a3ac42d7826f806e09ba0e4c075018200a459140b180ea030405c80fb1e9e03fc07e8029004202cc0e581c91ec63d642d980171ece3b7c70580b10a1e3d94879840c80eb03ec7a78029087201d40e58b231ec501d60108439018613042ea8f671db23d5c321846b018a0b547ac80751ea603ec7a7807b1ae210e401491ac8bab10e416a8f5901fe03f470580390c7110e603a8f530bbe17547aa846500ba03ec7a7807b090211ec2418f631eba3d9c0e5853f0bee1bac07784388bbf0e141a945d581f63d3c2ef81cb0ba9177e23d80fb1e9e01ec23280751ea6017435391d101ce009c7ae829506f21c0c2eac4811ec510e62328029003610e421b83c908860fe47ad45cba62e3d7203bc50f00ed0b5616a80ff01fa00a4705803903190b5601082d506b303141c280c306a711d47af42d59ece03ec7a781c900ea3d4c02e807b06a60d64353879b0b5213c407d8f4f039200a428785071ec63d8435485cb05a916a6014840886b303f407d847108de3d8c7ae911113890d4e2d78f6701f63d3c0e4839500ea3d4c07e802706a63d543ff80fd01f600a4238846b1ec63d7c88890ae86a70e3c14a407581f63d3c2d483531eb203f407f8e0b06b219e40aa8029004e17341288077138a10347b38f5d08ea12047af8f6300ea14fc3548ca31b9116a607f80fd004e382c12b856d8b9a174c33c4149806a1ac40a445679ec61c0c7ae447f81c23d5a104c47f262d081e0b0815880e7114470589e51ec6081c1048e9f1ec20814015801d080e3d9c7aa807d070a02ec23d8f5d0bee137476f826300e513762be846b00b210744258d391a4212842b38a1488a300ac20440a58b6208ec39187790eae029211fc60f03e200ac013801d1c1616bc2cf856d06820c946d986910496142c2ea8f5302b2114411f81611dbe46ec36590af1ebe0e147478f5b12fe0fec3e984dd08bd15b62cf85af0c1e009c0118e0b0482057c3788f5f09e2100c287868f01ca17e47b1820b0402455c2ea82c108e23d547a88f530c9e3d6425a81d10d5215ec7bf856d0f421c8a120c59f0b5e183c0158027003a382c1c285a91e9a057c0ab86f108061a3c0b0820b0402455c1208f551ea2) (q (ReplayFast.packedGroup 6 0x11ec7b18f5d00fe0f0c7ac85d9248a3a4a055c0031eca067c1338f5100d23d4c06e80c1011e3d7c10c830b052e3d7c1c28465002e3b7c01a84811ec602ac7b08215040e0c5c7a640ab806a10740ce86030155081e23d8f5d00fe12047b18465002e3b7c02c8039042a141c10391d284330e1423280171dbe099c7a880350b5e016401c863b03f212047ae8f6300fe06747b0821523a60c5c104c161036b4cbc7a640dd833e16bc06e82ef00dd037606e8f5f002e3b7c0018f65033e099c7a8803500d23d4c2d790bb25d23d6c15c841306163cf4160858a81bb000c7b2864f01b9067e2d780031eca07e40cf8f5f0c9e0a2c85e847501ba11820cfc0031eca067c0da8f670b5e07e47ae846f00fe005c76f80591c160e1410482bd25d20c141868481055618ec7b18f510d4a00d40ce8f61042a474c0b087e0842b073c7a6858d0e69067620e857d033a3cf2104c38500063d940cf81b51ece01a47a985af03f23d74237807f002e3b7c7aa81f70bee072c7ad83cd217610247348e791ec60a5c14084dd253e3d8437a83aa839711bc20983c916661dd20dac64b05860c320cfc5af00063d940cf863b0c96193c17882fb1ece3d7c1c28503077e005c76f805900de07e42408f5d1ec601fc1e18f590d52074435386eb25561d5c1d4848506f20a447aa419f800616bc2f88f64815707cc01a8f3d04321c5c369406f80de030a047c5af08ea17e4037c025080d01a62d780031eca098415f806f0d81000e6ea80030b5e01a47a9819f00df0afc00b8edf00ee0d4a034c0031baa16c41758f66800706d47b38dd5002e3b7c0378f5300d24ba40618f5500060b0403e88a31eb21c7c92291bb25561b2c0e5806b02c202ac7a684c3039a0d2c0cc808e8397005c76f841908423d6c7b08865033217647b1406f80de06d47b38dd503964c42102c16102ad072e15f8dd5007217e41ff8f5f039600bc101824b0481072e00b8edf057e37542fc8f5f083e18fc79e8f0d0da501be6ea80171dbe01bc7a982bf0bf201dc7af40a5a2ae0942037c1b51ece375400b806925d2030c7aa8003114646ec36580171dbe0e9c00b8edf04de019a034cdd5002e3b7c06080690bf2120423d8f5f1ec63d7431f841f1e3602940e581d103ee3d3c7ac8f55071601bc0f98f5080d3005c03441b59baa0baa0a7cf7b1e9904067ab8647019a120c23d8f671eba04040fe82051ea2128c7aa410188f63d742408f6309063d9c066803904ae03fc13280ad883e02b207fc1cf03a23e02056c05900fe11943318eb10a6600bc1e6820280ef017c7b18469070a382c31e8f51006a01dc241847b1ece3d740568f65083e18fc03386bf0d961b547ad91d70ef20f34250857d1ec21024278850709fa14147a69157039e095c1a08f7c815b0984039824480bf120402f82bf00ef03840cf80ad0ab1017e1c88f61083a120402c8e0b1eae040420684f10a1e27947a684c301fe1b2c36a921923ae1de40da825700ee0d047a7814f010602cc0e680c31eb2017c0a88f65029a3abc7ad41b5870a0b2c16282cd1eb23d547b381cd00fa0fd2080c3cd1eb600dc1ea8f5d07223d8420e8481070a019c35f86431ece0b34080405f9eae06d4368873f0bae017c28a80b902ea0a7c1a0837507823d641aa869c836b03140ba806a81fb033401c9219248a01ac07e816109860d040ab418f879a033479d84a11eca190c4158f6682973d942e18f66820b3d6c01b841d02a21afc21941039e9a073421541018daa1de423390bb1eb614cc01b86bf046618ec3198f6681cf105c12f40e581ca3d9424384c101cd03b60c786d281cf3d5c324847901ce3d8408080c3010a3d540768f530b8a18da076cf61020203343248479020646ec365801701d9040e18c88a28203033416782c9059a3d647aa8f53068a0f0442f924523761ccc36582dd05323d443b980ed9dbe05d403584171eb60f3441540e78c9211e42ba40e59eca192423c8e0b01ca1f9206ec4b10a8e12d2056c2610d8101a60668f57070a3d7c6ea85f900073b7c0668f57057e3d4c1618f670b620af47aa88a323761b2c39187c10e3e4aac39f82c11eb20e147af8003015605840bf8f61068a02b421083730bc601a41968215005e00dc7a8822f01ce3d6a055c03902b2055c28783411ec61aa437c81b506f201e2001cf4d019a3d5c15f8f5305863d9c2d882bd1eaa228c8dd86cb0e3e43dc1608f59070a3d7c055816907960254278800300d210644178f5a815b3b7c2eb80ad04e63d4c1a28dd5019a3d5c1c28f5f018a10c47b385b11d7e1c7c8dd873f0d96037417382ed07be3d840ba842100d20dcc0178037065a3d6c11880e7847e42f206ec3851ebe375406685f91ead02b66ea80cd1eae0e147af82bf0bf101e68b58f4e80eb3aac7aa86d30d8a1b2c3b380591baa030c98882cd05963d5c7b38f59019a190423780e901ba0e8424240438072008c00c80251baa3d942e18748807301e401c80431eb100e601c8f4d00b602b4705810502963d4c0768f4f038e01ec080929322de01d412385d30b9a01e41a080e70052006c0108027077a0de419581a301f6441c2bc8566820301d4082814b1ea6091c010835881db0404081856c80eb01e401c8f4d01da02b40828079068200e47a6805b004e17442e4881d13ae093c7b38f651eae3d541658641019a) (ReplayFast.packedGroup 6 0x1a47aa806f1eb600dc20980671d621b2c03f800f23763d7411c847b088e0d147ac406f80d23d54042803b1ebe010c00180171dbe033402c83cd00de487c03f8f5d08f6111c0618f59059201cc6c187d280e701fc7ae847b217501be0348f55010a00ec7af800300de101c22380c3080a3d641648d8280df491400b8edf00b2000c0668043002a3d4c23d8f5d00fe4a4c8b784811ec617cc397803b1ebe120c7b3864305ca0efc06080691eaa01bc7ac83bb02e20d041bc838b04723d3c00880fb034501be00180cd002e3b7c02c847b1eba12047b185f30e5e00ec7af84831ece190c396406980763d7c0218003002a3d4c00b8edf019a016403e81f70ffe18d490f85af253e1e7c90c80671eb60f340fc818d080e3d747b380c10bee190c4fc82870c4a0efc1cd83e51eb1019e01b84131e7900ee0218003002a3d4c00b8edf019a016423a803b01ca375406182c91eaa01f4033921f0ffe48642d780c704bd019e01d847501ca375406182cf00dd00ee23a80171dbe000c00a8f53019a01a403784471eaa01cc2d790bd1eb600dc033876b24324914031803b10bd019e23a80730b5e101c1e380671eba3d9c034806f088e3d542fb80431c1610d422190c1164101ce0338f5d1ece11d4034806f088e3d542fb80151ea607dc021803911461c6c39191e3260a1d5c143862306f218ec2588443086e065c03c406980ce3d7403f84750086000c00a8f53019a01a43ff8073039101a600180151ea603340338f5d00fe005c76f805900861bac0778f6701d21cbc23a82d50b5e42f420380e71eb60f1c7b0803700d2474a039c043000600547a980171dbe033402c80390fba1b1c00283410696474c1028f4c80df3d6423a81cd03a23d340fd8f6280cf07e42d7801523f6000c1698f6700ce0b447ac83d5010e11d40218f53002e3b7c06680391c161f4c87484f10fbe3d3428585070a1e082c7b08f63005a0744017806f1eca108478a406f80ce3d643e980430006033400a8f5309e21f7c7a6850f1ec61aa40e885071ec20f5423a80171dbe016403791d31d1a208c3cd886880df005c0ba8ede80cf0f5423a8043002e3b7c00180151ea603342238f55215e07e42d7844f11461ffc7ad91bb006e1b2c75184171ec2141c7638f4d039e3d8a021c2d900e63d8c00180151ea6033400b8edf00ce01bc0818f59008616ca039c003002a3d4c06680171dbe019c03781031eb211a4238846d1ebe3d9c7ae82cf23f501be23281991ece01bc7b1846908da3d7c7ae91fb03f218b42ba406f83323d9c0598003019a140421f856080cf005c76f8003002a3d4c01c8e0b00ce055c0ac83410a16141c2878f611ec611a4238846d1ebe3d9c7ae80e500860f548fd842105923d5442f91bb0d963a8c063802f1eb639646b090bc80cf005c76f8003002a3d4c066803902c209f40af85070a1e3d847b1846908e211b47af8f671eba039402191fb084201ac03082c90b1500ee1a0803902c205147424015802a3d7c01d82cb1eb20b147aa82cd1ece030400180cd002e3b7c0338eaf0b923d6c0fc803708263d7403781ca80cf00ec1668f67000600547af864305963d641628f55019a0b4c00b8edf1eca195c20f8a9f00ce091c7a881f900e9019e03e8059006a0a640fa80670d961b4c91586c507c2497c79c82dd073218543d5401580760b147aa82cd1ece000c06680171dbe01cc7b2864101263d4400a8f390bee1ccc7ae9219089e031c7ad4093800600ec1668f6700e63d9432082cb1eb201d400b8edf019a113c7ad80c71d221b4a03ac1fd0006005c76f803b018202f401c8f5d00ea031c7ad805700ef0f34016407380760b147aa807d05963d641668f670006005c76f8e0b0b92215485981f907b23d7423785f700e6097442883411bfa0d447a681cd241501ce7aa80cd1ea20f04049406f819a005c76f825d00ce3d4436983c105323ad201dc03b1ebe11d406180251baa3d942e490b280d305842c89211077e0b9431d8611095a110c21a403b80060b4c01d8f651baa030c08080171dbe3d9420f80030c8e121c06682d300721744240847b08063d9c32b8f631eba2a7c124824302be01a4056403b8006033400b8edf00b200e42e4862b00be3d447b1803508d200ec7b380730c86095c0ce834101fe3d840fc8f5d00fe482c10491d280771724241806e8007005c76f8f5700063d9406e8f5f00763d4c15f85c900ed01a60e78f4c807703747af8f5700d2005c76f81951ea202ac7aa88a30e3646ec8f186cb040e067c7ae808701860b0c1608f671eb211ac01d419f832a3d440558f551eae01a4451871b23c646ec3658207033e03747af80031eca005c76f846700763d6416080c31036170c7b385f71041081e0fb819f01ba3d7c7ab80171dbe0304232847b090600ec7ae8f671eb20a041e192a88157067c06e8f5f1eae000c7b280171dbe4ba4055883708f618ec7ad8f5d036b00dc20986be832b03747af8f5700d206520cfc0dd1ebe3d5c03480031eca099c1308f511ea606560ca86cb23761d6a0cac0171dbe00d41c280391e7a4b0420e816102d206d47b040dd9eae000c7b2864f08ea382c3f240ab857a0652034c0691e21023e243841308961afc1e48f3d0c221b2c3ac843480d3000c7b2819f04ce3d440348f530b5e02ac176808f1ebe01bc1c284650902))) (q (ReplayFast.packedGroup 6 0x56474a815e826f158c39240fd81fa21fa082d11b09f103f661280fd193214ec47c8547026e2e840ee81050d4904de0948ca3148904a61b58b88820b26dc35081671722064c5f241038b2a176c2da40fd97ee21143048bbf095203f4080c5ef148903fe2dd880681fb1a5c32c408981120a6c7b540178d420c8c1d78017190103ee13682cb04ad03de8a88217114103be721833881db14dc34f40e98f7217d2073d1490bea04a413f40e587361fca070c2f70ca503763f58745036e150c1c040d19e5a112479540b38e823f9a057c0af01662aa2044c08905363f041518fce819b022c20240c9803a009c09c40c7975a03165d383ed175102ce10680af07ce2a62058c12f024220c2057c83f041902b62f68798815722cc055810d022223da055c94902162f2a04ac0f9163d024e07a81a4811f0354026809e81070c840ad407f8a9634d42a58d3080fb155c1be40798cca1a9203bc027003608b203acdbd180236e2039c2fb0cb101be72e833c80d70fcc40b4069933a17d2033c31b0672066c11381550059019618d8e2e80c700a400f813680bf017c086810f1371017e4f3810b1799017602c89df02162f1202cc10d021e26ba021c08708fa030a020c0411f2a05bc780404182ca05a477a403b8aaa36b201ccd930ab636c201bcdb51c36372201ac6690cee0d7a017cfff1e96058c7dc40178d1a1e648a38cfb06be0f143368e5b139d005663880118c162c52007c227026a0cf2006c339067e03dc02681c3013e152c09c4005903e05b40ba817280070b3c0614001801e3d3400180c5002e3b7c00080b309823de400b8edf08d211ac7b18f670ba2017a000c00f1e9a005c76f8169000a00340008f5300220d3400184c1001e3d340e78f63038e3d3c00b8edf1c16017c064856c8023000c260800500861b4c3df86c50d9648ac0078f4d038e3d3c00680011ea600ec7ab80c50172005c76f8039002a3d540088f5122f618c412e85af1eca191c20f85e10c160b8200ac58703b20c3a008c1f51119001600680011ea6001400180c5002e3b7c02c91d3005e00dc01a80651eb5001601c807d00f63d547a7838b22d500060078f4d00023d440f980050d9646ec1a48238800b00047a880171dbe00d40078f4d000603140b480628003005c76f800f1e9a05a400180c500763d5c00883bf01da000c06280171dbe018c02180010009004601d8f57001a004400280430d961b548dd87790006003c7a684c1039e3d8c0e38f4f001a02ec05b80171dbe00e470580c9002a01047ad814d0c8e190c0a581508083015c1e6802d03e2080411d850d0b5e010200ac003001e3d3426081cf1ec6005c76f84130029010e001800f1e9a13040e78f63018a005c76f8e8f00d600567ad841d10ca3d82002c03b1eae003c7a68003018a02ec00b8edf00b2487c8e983fd248a00142788979047500460078f4d0006031400b8edf00fa01ec0578f551e9e2024419400d8006031400b8edf00b2003c7a68f59039a003490f924523ea1eac36580bb00863d6c00a8f5306961b1c02e85af00221b9c2788040802b003c7a68f59039a005c76f80590006031400687ab0d96010c7ad8015005e00d4032cf5103fa000c05b803900ed00560078f4d1eb2073400b8edf00b2000c06291f1001b3d640078f4d002e3b7c01c807d00fe00347aa8f5d002a3d440ff8eb31eb6010c36591d702d20252021c003002e3b7c03384c0802b3d6400b8edf001e3d340b480171dbe00340078f4d039a000c06283470291003e00180e1001e141c7b080171dbe000c00a841d09810056007850f1ec6141c7b080171dbe3d5c00a8f530006031407e877700863d7c234857d093612840c78f3b0a66190c1478f648087038c0014015807200540ab8351001e1a4c00180bb1c16142c04580b0802b3d5c0078003018a02e405b80171dbe00e470581530a0e142c288850f1ec2455c7b18257091210042e48f67005a3d94238802f0c820674260400f807229d400184c1000611fc00a8f67002e3b7c7b0841d0072057c0ac827d02c2000c06280bb03c201ac36a8779001e3cec0c78f651eb6170c4e2855e802b3d8401d80151ead00ee0708002802b005c76f841d007205640b080030176078477f800f8afa15dc7b14003802e3b7c01c800300763d7c00780150902120c7b18f67039e3d34021806514ea3d8420e857d1dfd0196007801509023d8c0e78f4d080601ba021c00f002a12047b181cf1e9a005c76f803902c205d40ac85071ec1005600a8f53001e010c7a681cd1eb2111c7aa80690d9646ec756404380ca00ec7af8043002a3d4c00b8edf0072057c1a080690d9646ec42f8239047a3d5400285af010a271402080c31eba3d6c164808f1ecd01a6032803b1ebe005c76f806701a1019601d8f5f002e3b7c00180151ea603340348f59088e3d5403985af114646ec36580650a0e3d840ba884c80cb005c76f80151ea600ec7af80691eb2111c7aa80730b5e228c8dd86cb00ce3d6c0078f4d038e073c7a78f630106142428080c300ca05aa039c0691eb2003c01d8f5f002e3b7c001806f1e9a073c7b185011ec242ec082406f80763d7c02180151ea6000c06680171dbe141c2878f611ec610742be81f901fa3d743bb849b031e14ca034c00f039a07440a7400f80763d7c0218003002a3d4c00b8edf019a) (q (ReplayFast.packedGroup 6 0xec01b446f850215da236c5fd15cd11ae19c833b00a64352234c2810969119e16a8b6488cb125c604444f88ea2b52217c4db0cf108ee217833e83970bcc11d8e830446072c14242e79d060b9a226c0790d31112612e85c11cd511163058b0e8883180c6804045808a024415d443f8c06334a037c22100dd0e1e1c3833a887b2b943018aee887312445e043f58fea39d43834219921a1824481405f8432017c4a5430b892e3542176c2ed0616269a1ebc40907ae139a1c3c67707e90b0e18e82c2832f19fc0cb4287870e0a1a21bc31b1ded0a8e34182a2886b0744219c6030bf631ea218c133067619c4050442f80aa0a12215c8af1d0e056a1ffc23b026a3a0c17983fe830308ec741822305e60ad4447818104d910363018c7e85eb025c17a41cb809a011c0e5826c880f100472e42e7844608ec744831f08060a1404c82bb05ce0ae2201c2cd053a0b9e173829487ff088c15a888f1d12088c136865b00e212bc05c8198879b167c1e643fd896a11721fac31f06ea01ac72e427196ca3a0c11182f304e10fce25f92c885870b0c89d43ef844a173a1f6c5fb1bb50a7e1888c12846b303411a42799942155464f427184f209c2027c04f031909d614f8274807300e42ab89a883530c0413b82750c620b2c1e241418352050419d421f87ca089410f83e087cb0ce419f812f1cb90f8672e82bf06750f7e1ef8b170bfa2c621efc6010c1631ea1edc339067601dc77943d9933e2682182c31f0609018632983c500c219621eac04f056903d607a8210879b0dd419d43cb901a2f9a1e4c6710fb10f1e1f38d5886070c0c1e243b59c9204e21d6c3ad0db6379a1d6c5fb0c0a35721d5c0c10819013e02782b687530bf40c440739d3201cc0308890874f12ac25380c28743182c59b43998056007c11640a5939e0d6a01ac035014908d611a8dae872f0c6c2fa89b106b90e464d8837c871717f451443899aca28f21c2c37900590e060d387ea86fb0d8418d815901e60cea1bac13506e9047e2a5837d09d2139c1f8811e86fb152c26290a3023e0fcc27742eb86460bac1c743799d8613a21bac12300590dce3038b6286e30e6c2ad8e1e86cb0e5470f4359863645243eb833886ab0c7419c82250f9a44ec07a813881bb0e8c73f8557032603721a9d17d03d103463048c2a80a3014404d80d085930b94164435189c20cea1a6c32301420e341c7864d160e0d92195c36d11850c66096914882cb05a40b28ef883cf02ec0f340d18a9a13a426381c4816702cc0b480d10fee11142268ee8838b45ac0e2430f861e28d2028c54d09d213bc26384c522d6014218bc5fd15390c3e1098a1880a301441fc430b85da22aa182c0c906790bbe1b38b0a85db044408688e885d7273c1af42e58bfa180c69b42e189763aa20ddc4bd021e06ec6ab42d98c162bda16ac18304750b4e16986030c162ce2169cb351a590b461ca8114859b026c15c42c99a5a0b162fd8d2a8587047471842c187e244a215fc12f1cbd0ace079815881a3034477342ab8b1a1a92151c5971c750a7604d82ba85370d1c1a28fcc846708cc81d429989761c420a7c599029d014602a8050851f2d9c3068d58851744d433583f6850f0b1c0cc428181820ef213ec0db030e26d42774279911e0ad2139c6031799031e0638bc907ce2eea11ccdf304722f7a046c6a9210d0006046800084b7096c17e426f8aa21a92132ce9d022206ea03dc07b1455097e338835e84970c6c1af424987b60f8a059c74101663dc42268ff0848f06543f88d1a848b1a341fb42439b9e36942ad8de484832fe47068cf6847f05a40b28eee82df3e440b78efc8477088c19f41a9871206a211ccbf30ac62f4a11acd631ba108ce1a48fe2846328b4524421980be22d408888fa842f00a498b42158f4615fa106c51d097e15543cb420b8a4a1c32104c603189d081e89b81ae840b02041594201916e25344f4810b179d04fe014801f027d07f60c984bd24de37a20fbc0bd1cb207da0fdc057102907de349899b1375017602e8945022223c20facaa90c062ab20f9c65b0e9a278423141a383462a120f8c4a90cb107868a2887083a331f42fe8c84839f31141b38bc0839b07344ba85fd12f9073630185fb12e5072e130888f0565072649d8603128106ee36f8334834729041b688cc833f323c776419d87361dba0ccc66b0ce219dc13d4197897e158c27a412b892e124c6a5411f823e04ac016406181c601820cac519196503862f780e0831f19fc68141498a8a052203cc54700f102a605486e0831b0bec15a408f837a023a0b9c6a106e105c61e683d709d9032e06a80ca82d7014c89f416781ea06ec0d2414d8a8a14dc2c9414b8afe15042438429091504a62ad87c282031a2c71340fd90fe03f447c812902021a62094c14d02522e8207ec14b01fa2fbc0a68ba122862f640b3868d18062e242ad914519e1059e5ec912f17fa1a0c5ec814b01fa2fbc601855b0b021e9c3c584f5097e2f920a7c5950b360fba0a6c87f17ee05340a5c14f02962f620a6ca4518d617bc345814d17b1058e1f58ec0829b03f45f78c030ab60534581414b82962ec20a6c0fd17de05343cc86811711054e0ff8eba82a3155c3e1414b81fa2fbc294814a829f03f45f7851d1761053674c80730c1e121c6e3414ba28623e2094c68d0251052629b84e8828b) (ReplayFast.packedGroup 6 0x884865800305161a241e2845321f6036415b919500761fea017c0030d121a6c01784e309be11a2017ccb100060bec17c828b07fe1a2434d8537023a117417482210ae60504127842b0ff21a9401d80a309c201fc1e181630166010404e812b005e1ce40668613188904ae01b812b092e35120b1c003051610ac2b9894300060a2c39c88bc82831a2434d914909c21a948ca800a823b12b425a854b08c202fc1c340f9a2760ef204ecc2b1a1e325468c8d0f1a12158c683407390b203e2009c0131e2e105c8204013883a103c7894003813a027c001809d060a17d40098073060209dc2f580f881f74244844841f1e5d01ce04e80ef01f6000c03940fb813a004c0c68891050e0ce204ec00307a6027407d800300261a6489287990cd606a41ed40fb813a013c009409d823a000c00980fb1d6e027207dc013044e047400185e901f61a6a08ec11d0006004c29e85ef0bd216342c883c5076601cc35e8e73022d0476001801306020bec039809d823a1a6a039c53d0b1a11641ed400380060a0c0018a90809f1b64039400380063c9c2424003802617bc00140319e32410c209904e80070b3c00985e90062145434d866b0676014c027809d078a145434d81df0cca17a40f186d90005013e28a869b0cd60cec02985e905f60272018c0130bd200c434d866b0676014c027809d88a208b2049c09306920d147ef409386c640da027c71d0bd2078c36c889103be000e00180c101260e9c59040038db20bec2238003056e0f542b581168063004c2f4804f030600c400f8408809f004c17d889103be060c19d8671050e1a9402782b708ae024e2b081168027004c049809d0d32370433581e524ba0ce204ec09300260504134809c8127024c00941418026027c17e801281270b742448edc8027024c13880128127004c04981cb16c9024e009809308ce03ba049c37d0027004c866869e802709640498013067e0a1400f853d0282058a12cc01301260cfc142804d21e20c1474041418126004c19f8285003e43c42fa84ae823b19ac1ed40938026024c08e853d07b60c7c116801f0282058e1e281e5061203042024141863a12ba08ed14900d203241164093844e004c0498699224a03ee335847f0675024e0098093050214f2049c0130a7a024c35082aa8127004c29e858d08d2004c34a85f10126089c09c8029095d033648880b31885024e1c8831b019a0d7c2e283c306ed004e00982e6811738d41fd40138026015440a40138936024c5ba8b650026060c89d4013802619c41f7403388c64952009c5f108ee0964049853b0b5e089c1108297065a0efc0b085150fa6022c19d8321089e03ec1e2815f050e05042378013006604742328c851b5637b46f08d89006e1a040b1411d9e823c2c29f8d9481f714ec07d408b866e0474045425984b245ec1e2447783064522236c029003e04e2229c0b903d10e46215831b08d50df61118b64819b0c6c348837c813f43e419f408b8b8e022c10180cc8127024c16e809f0946024c16e809f09390b761e682fd0909027e04f80ef067219c416e82ab0a790b7604f82cf867e060c077409f8126129c344869b013e14f416e83c50b1a0e4411384530b7a1714167846902ee04e43e28e4887231a241c883db063a0cdc25844538126129c344809f05ba1a6c29e858d08a611a619d84598ce21a92229c2270d120f141bb869b0a7a163419b817702720d8401486a50d4212ba1bbd17b0b8210ec8a48e49086d0b76253809f0d121a6c29e83c30503163435287d3001508f685486dc83f718244ba409f894e1a2434d81e3013e060c19d8671089e03ee65887d303f6117413740cf8bf611b204fc4a70d121a6c04983c503060cec14391cd0d121a6c0c1833b0ce20f140ef913b229212c422c8281044e0a5c8bd81e308d205fc0b085af077e0cb415b8081013e1a94001845301f600ce1bb873b0e7a1cfc8dd87330da208f40198413019e0b74817423d9d1a08f41a48d14806740cc0198fa081f703ec23b846d092e2b641f58ab288b3076c3528459056d12c6018801f095f0a0420244a7812617c2251cdc10d321994155869e813b0cfc02382848127216404981e3013a1a6433583390676089423fc5a90271027604981e310b2072c1aa809d228e03bc13383c50502102a07dcf1d1e6a17dc795409d812607940f1847f0fb6216404981e308fe079434a809d003e006c00c81811c6103e607d83c4813b072c04e8139050a0c8407c85a104ce19e4250c0a9078911fe049833b030319c4155405580aa015c19f4093812614f46e0914701de072c23f40938302024c24ec69f09371a6433583ef83060cea049c85909120fbc8a3869b01de19ac133822306760f14889840b0182024c416448984d212160778185067d0fbe24d8489090a0fbc0ef82d5013a0f14054826e8937077c2428469878a060c89d914908d112261f781df05aa02743e9845c890b099c173c183067d06060ed81810a7a3704173914701de11fe1aa826708fb0d4c1e244779e8a3cdc2fb8f20830306045b2442f89024aea09ad25d00e204d419f438789c60fc41c343cda3fe012419f40a38516028c0f4403b83560c7489d83cd085d00de01d8036872317d418d8390876717d418d868d076645cc1be43cd8cea16741e644718cfe32da01bcd9f1bb2158c01b403b9c36))))) (q (q (q (ReplayFast.packedGroup 6 0x85c3028d5084cf181c3018a2484b712f471e423f8c1230da112cc4f043f180c62a412d825a087a111c6031575087e57381fd8c0a2aa20fac0df18fa181461f412d8c1207d208dc60914a101a6096868b00d231ac08d8b64837f06fc0fe42118a6e451a096c12d00d20c6c8a791490bea048411f412d80d2096c09687990422088a096c06904b604b410f8224825b1a3418d8123025a39bc2fa825d0f31087e03491470a6e3a5410f42258d1a14f411282111dc1096e8a48068847f1a3434c825d1cdd08ee249830a844b01a418d846b06c1087e10f85f484471a3418d836102f6451a10fc68d063611ac9468360842f373c3048d52842309742fa40a5814a0e3a101c25b031107f66e7860716b900c6301860b16350036006803083f707ec303860b19ed07ee59886031659072e06082568393158475c8650838314e475b41bf8c16180c5b0400d801a180c46f418d82b600120c0c59101b1032e608846080db01b41364069830206fc034818d215101a60348223168101a603480cb030105be11f816e837f06fc7448b64837f06041e48068830301a40c0831d1d1238420d2c0c10775060603480030302087c0d2854f1cc206fc36e418180d206040e041bf9d6e31ac0df807e81bb03744f18a72838301a436e802b16ca088c20141bf8cd60a4a0d2cdef1be1066e856818d8cca31aa0c0ceb718d619ac149833b026601fa06ecd8d1236362a04ccb29197501a606e81ab01320b0c014831d000601a20b3d13b063a1a8410881670d4905d661b8609189d037606e822301de037416a809882db180c6cd40dd813203745b281398a763ada07acc9d19160e6c1cf8c0a81bb000c07a8139033e0f641ef8b4d01ba18045ac8b6916ba2c942ab81fc81bb32b46f18dcd01ba36e209cc3d907be17f43058b2716be2d6c06e8b7081eb0a2c04c40f192ee180c4c04099813a000c04c831d21e244ec1128dbf01ea04e204cc09901e2088c07740f18132027475b869b0cca03c204cc09d0132060474440fb839203e630281fa813302742c68469013a163404c40f1a15200f206fc6090c06311206cc0d91fbe05a479440d982da05d477e40998b22204c00183b703ce0262044cedb02d2022204ec00303d5026601986a480ff14f43458c6a80e7037c32c4069834a084201ec03d0c0e18143018b3c807b0a3c304860b168500c6471800d8c0e182c4ba4003800619c400690f90675000e00181d5013e0032001c00d00620bf40068031000609a43f14031801a000c19f8339008e19ac33a914310a60ed2006c031001a45242fa803d0f3201cc133806905f60f0c03f4069806217d4001800d007a1e648a48073024201a413385f1013208842008203237e39c204cc0fb07324c5c3fc403d8062003401e914880e706f42504031801a01cc338833b037a441c0184073801a026403986a505f622440df81c1056e0b1c07c4073813a003400180990fc6035403984010be103561f28221044e0f82039c00d043e088c179802b00e502a624b8c4481333884006408b9226180c4864055878e35fa006c0030e56000c00686650ce20cec19c80552286214c34c80c908d6066c1b0825d1cd617141e1843a80ff19941cb40338d46002c1e7803280ab000c8a1800d0ce20cec19c80530d42000c23e87f910a643ec10b81388063002c38c80f10151003600191430d16214c34c800d0bea4524034831b01920ed4235866708920d82006c003228600c4006912700fe000c3458c6b0d4a214c8a180550006450c89387cf03f2035202ac055011608ea006c00301321a2c34c9143006217c406c86a504462e6417a800c81b3000c3458699013217c4001885322860d54001914306a60f1417f81e88133000c345869910a6450c0c6809906760ce411380d8813300c4001818d063a0c7c0e5822701323a0213bc96304e3180c4ae426f98da09663018c66849f180c6b942379af2180c6bb422d9566155c55841df8c0631c20e5c00310a6101c0b1c02507f6058a0c6c85910a6450c1ed831d266611f20b1c081010e02dc05f83fc81ab12ac06a845c819f033c21e41418c06296a018c00310a609ba009c013006104d663f812b8c12311a08ec97507d6252a07dc0c101760c2206cc68f0b7e0ed201dc0d90076108420a841b1e5900be0178f0481c7112c4028fac81b300ec06c8417081e3d0a06ccf33083a4232066c0cd0922125c55640cd95be124c553409f87a6027a059c6990cca1f62001c00303ba02ca065c3c9067102ce00181d5016610c429e40b38d361994335833b007a000a053cff7093e3c0a051c3eb1bf500ee07d803b0822104c7a4403b9e7e106484d402f9ff2104c7f6400380060a2c01780db026900be01d83390ce2000c22a802f168100ee01d9127014617bc65181a8814700ec893802f0732102204ec1ab014d00ee5b2802f800600bc01d853701dd00ee001802f06720c7c33586710cee43c41458e8100760ad4229827a80770ce4338828b05f20034352402f800600bc11b866522b900be0178003051600ec03fc2fb03d2038c3988654807700bc001828b07fe17c434f800322ee1a64352866b06a100be3e9802f00fe0884001803b046e0f1433891950676020406583f106e901fe0178221000601fc2a28237078a1af4337919501aa1fec11483d50b22116a03fc02f0077) (ReplayFast.packedGroup 6 0x165417e85ab0665027601980950162449c8a1868d0d36145434c85d7037a0584081834107d6027451d8a49070e290a04ec3eb06661d843c487b3013a2b2c57684bb0d063a842ca8423084a13e42db855d093220ca0dec1030379027604e820f8bfa2b1a0dec5fd157102c60199143012a040c05883ce81d7087447f40b1820602c410780eb0c060cdc1bb8ac881d7145c2918a928163040c111409f8c0635e204ec55b07d60ccc0754095848a00ce081835b0206081c13691490bea0884113809d0d1a180c04a80330f321a6c2f4851500ce027c1a88609016203362fe8af08163041c2fe8ad31556160c2438308813f2af455b8ab1157219f430d807c806709b41038103013a180c04a80030d1a00ca04ac09f229217d4110831b0d1a14f444482b30d3a1c74407831d153e2aec19b8af3159209240668dfa80671a648a485f5044e088404a85f1063a02c435d8e4715aa06f48ca803282b305645434207813a040c166822d078e1a3434c85e90d361454081832b146a290c1e88a390c1228dc1f582ff14722c2402e820714790bfe33e8a3314620e6c17f432b8d1a1a642f485d70d361454081832b06060dc41e8432b865629e21b8c3eb06e20db454385950cfa0cbc5404371919e165433e832f11910c0e53e836d118908b6136809d0d1a0b34081869b0d3217a42eb8515045a2a5c51f8ab315b62b841f585950cfa0cbc566422d91220e5434d86990bd214541168a49148619f417fce511c3d08b644883950d3217a434d8515045a2a8454d867d1c3e155c54a422d91220e5434d86990bd2175c28a822d07d60ccc3d287eb0b0a121c08b860f0bfa2bc428a81af0ad22b42116c515157a2adc33e822d1c3d083e3018af2838f17f4577409d838e1d9404e41c784da0b3408182ff07a20f1c34686990bd21a6c28a885307a6083c0e3839507a9083e08188530d1a1a642f482ff07a20f4c1e3869b0a2a083c5198a3b06e228c2107c10310a61a3434c85e907a61a6c28a820f118e0db453f420f86060db45438a7914ca083c5404303919e22fc46483750b2a0c4c1f942ff8d1a1a642f4869b0a2a214c08182eb05fe0c0c57042ff90a622441ca83d307aa28fc5608adb14da2b342ca83130ac60bfa1eace4d1c3d0f4e33e867f15890f461e88a8c85d3230c53c836d14690b3608180ce8333026c352829d059a0ba48ca819887a3385c46a4159919e0db4521412194fa0fac53c40c986360484064833d00ee04be737917502b20d7a090c31b0bea4524097812104fe39ba1e7c60315bd0f1e4658a3f06da2a0a064c0c905670acc73589891cdd0ace159835e8197032c256430394ee2bb456b8acb1492083c5504035a24e0c0c060803486b717f456e426d820609b201ac68d006a0d6a192c5571595009e0138325078d05c60318170840b0974130820485ff12fc3cb410399462d9417f81030797216431786dd05e6045400486a503fe025c3e74327864e39f215fc603006d07fe15b82bb03fe0afa1e4cd6d1bf10f1e53a835e85ff0f1c651806905fe0db443f43c79946040c0e643bd8c120fac5da432f897a1c44406832f0f021ebc2d643b587d60e1a1d9c8a10efe395a1d3c60312c50e5e1f5839682073a5408143978a320df21c8c323075e393a1c5c49702510e061c0818e8207328c0814377a22e08763be83748207450c30180ad043a01a408183eb1a6634746938bb31a76165434185170b4e16ac17e83758f4a245a081c0ad048a040c6bc421da286180c1ba80ad00d208746938d9f1ba62fc425d8683223216542ed8354843b09141ba80ad06ee08742ed82e486ef01a41228375015a0ddc10e437d89763a9a1bbc5950bfa0df433e838b1766347425d851706ed0e2e6d583878a4619f42ad8ec086fb165469d8c051b5a12ec3418355223108766998da9043a148c3be87a5122e37aa1bbd11706ab1e043c187af06a90dd612286030bfa3622081cd8d1a2e35ac081851d0ab644f2081cd851b1a19f43d88d1701ba040a1aac5ad065e1f42167c4911bf50a2629184bb0ab6453210ecd331b5244646c2420f86260b3a08fc53916dd014609385391c32047c028821d0512083a1a8c5fd11a10d3630588d881e7329c0798e6e81cf01a407343338f5a1df426984d90cbe0cca19cca470c0e284219bca9f07d62aea0fbc1f707710c7e06d8188863b0c6c23585c9194d0c161828ee28187030c745842680cf1a4c18d833904424524236846b00ce0c2e8ba8360861304841fa42eb875e0baa182c023003208ba0b1c01902c50bfe2fe844085fb1df439b87ad0b5a2bac19884cf25910816042820482e705cc38042f980562eaa17ac60b16090b9e3018c8885ab165467242cf8b2a0832163c4970b090b0e2fe80fc853f0c4c14f42c18c162be2069d1bf01a50a5603487b88507131416041c78d420d3203dc1c700f509f687c827c825319fc094427b86220c4c52541c5850609ea02ec4d9101a016402e88ac8333223c0cc8295004e1bca098c54d003604c40e242bf875e1fea14bc60d0c0a2dca004c2f300110a4e1e58bcc851f057c0c440db81b626d2143ce790ca900e601c8617006d0a16304860b16190a0e304860b14350a0628f891684f728943068aa88493048418d8221057e0f441248d1e81d301a4074426d8c160e2a037c887140500b6037802c842f)) (q (ReplayFast.packedGroup 6 0x144395809700b201448a1817280b3025c01a805110a6450c011814503ee040c0f5817b1c8e2b5402c8154835744dc8994097812e1b72056c693064d025e01a805105e6045404b809b03fd025e1798115228607a404b81fe80a3328c028407b8a3a387a02ac55b032901460288e950459014602880230472015411c805100f6351c0118217015a008c697851d047618146aa8d3d1a9a15543c9407b80a2351c0118051042e08b403d81d5047201440d58b6f0a2a08ba0d5c55b004601441038239035634a4689851703f501566e78da51a5a356402a8d7f059e3792117c67f0046156c10381290afe0e543d3885d0f163a8464d42078476125468541b18a3a0eca028c22d1d2a01420cec11109a901461168035004601ec0ce8dcf1b4a34b402880ad046235fa0cec023045e00d403d822d03aa0144056816100460d040d88beb1a4a37446bb8dcb19d6146425d819d161232aa0cec6170bba19fc49b839b0fd61fb43a2878b0f6a06745b584f90c8a16e20d8c03500f6008c1168051015a110c0d885fb1bc506c6011867f03562eb4436886b1a52344c30b8d1b0a2e12ec1a783810fd604240898331040d06ae2ad80230356125c0fd83ec80f7008c1168161068208e405682411b9e36946bf8d2d17f228146ee81ab09760444405868309aa123424c877b0f0a1e1c38784f900f606c2120c0230482091e6978dd1140e369c5fd8d81092e202a120c243048208ba121c8851b9909061208d1310820d3a120c55b092e06ac0fd8d7b1402202c5fa4239848a08b2118cde5036e3772117c5fb1b4505ce01182410c0a05ca116c22d004609042fd81cd10fe0db467a422d879600d2113c55b038b125c0fd4035806a071411380231d2a068a113c1c5006a077401a82111d2a008c36b813b228e21cc2c68a22843b216c55141f7928e33341b68bc8838b328c5b241958cfe353c0acc5bb196d03ce33e8e1e81cb06543f880e4806b07140118ad9043a00d40e2815901e506de29181f681e71a340118ae7224e1a6c8a185151586289430680f282972fec5e481f717e903ce5748a4115c62aa456780f3156a096c1e983751cae3b041a781b70f160f7408887a7029626520fbc55b03ed088e2ad81fa843b07141334207829e4b220fdc57f055a2a8a0e2c0352286328c0ac81bf19460b4c6518023035602b40e28ddd1b4a37941218d7f03ef1fa43c587a7122d0716011860716d22d245b1824716a906ee0ca87f08357148c44b4159848a00d20aace1517c101d600d802902aa07dc4dd4035804600d40ac807482f7384c5fd417392762eec1b68cc282b3008c65181a2828b2fac675836d12cd01d60fd800d06da01d2081c5250a4624c2069c111069d00d60118035224e2164021407595fe181c5fc404384ce2b9a01ac03516ca328c1154035806a07545b28ca3006a451c439804301a60564710404396ca00d46518023002e2b641e280c90f32192c17881d9228e328c439868d004642b4338800b05c61c9c148835f008601d437d893f0e4a0e742ab837b195d00d6346814507ee450c5b28ca3228e008c0bf8035072a040a01acca30d1a097c01a414596ca008c0a28ca315b2328c00b8023132a29bc4668ab504162b3a0a2cb6519460714651814508aa451c999887302b305cc3724145a6660f12061ca0701862fea081cae91482265456c8ac3054a2ad2079cae90aae2b3a064cae50bfe2aa2061c1111b01029673a845e813f08d411c8943140e042c5038caf1ba236f407b8da6812b1a4407940598fea1c1c1ee84290d6900ce19182eb06fe0ebc348864d0149008e081868d0066008c00c80bd00b2025418d82cd224e1a6c128836102f63a5c19e4095820600cc30583051021016601980bd00421a3402c831b0356000c04a872b028a0ee41af4095800637c202cc033017e0094103872b080900ce34680330d321a6c29b872b1d2a040c16685e900b2017618d80c922920acc11085f480b300cc39581030d1a1a6416685e9012a096c2eb869b0a2a3a5402c809f05d205641e883eb0b2a0f4c269832f0ef628ec3c38e5680b31a3434c869b0a6e3a5400b805d05f607740f288730b121634352813b018639b4371892d06a21f2402c405d8e5617a42eb85370a2a06ec0ee805c83770c3c54a88c3146a299c18981ba80bb0fac02e87810ef61ebc3c3821d0b2a16b43058231143e395c1c4421d8c16289a04ac68d0d3614dc28a872b1d2a040c04a8ab114722abc55b8017097e165453483130f2e158c55e41858d1a1a6c29b86991d2a0c72013c017228e1a34352809b0332128411783c3004d027e4648a8106da28f204ac303147100ce3468103006602548a485f5013a061434d91490bea027418c868d0a6a05ec1258395013e180c6ec409f813e180c6cf8d27006e23fc33f86c90ef5027634691270d3605ec04e41858d1a1a6c1368095006617d41ac9149020e0c6434681030a2a14d40bd8185049602741ca821d0c06363471f84d50efa1e9401b8580843b14d428a83191dd6180c70d872507c612e416d82af1ad502c604e817b0be21a7204ec31b0616092a04ac0330d1a040c04a80b1224e1a648a185d7013a2acc56d8ac1147e2a5c2ca8683097623fc0dec3eb06a9027634680b10d32175c34d85150066450c8938095020606f404e8a3515422a4c54d86b306ea) (q (ReplayFast.packedGroup 6 0x145434c867b020a0da43358007022e2f3c5e589ab178a158c72b87950f1e062c0c987f1171e2a8c1c98bcd03ca42840d4925d1ab5045e25d8147016603b401380030d3e145434c867b06d213e43c4877d085a26bc89988ff0dad04161b48985019204f451c40278166001c34f80ed0d32145433d811700d2054c1b5898b14fe29f4013842d097604120a9c11700d2001c52a89870297294c531842d0ef61e1c0cb8a56828b001c5274117828a001c0a5836d13462df45bf842d0ef61e1c08b8ea08297001c5bb8c1b183230a4374877b0f0e065c60e414586d20dac4d28b95172e04f625d842d028e041208bcb7f171a158c5c040e3837633c2039c8fb117631ac33290a900e6001c47288bb18d623f43458eb70a2a239c47988ef03c101ce47a807305f6235a039d12701c6001c45d85ef035201cc035d12718d63adc2f781a90cd201fc03887db00d5038e25485470d7a038c46b88f481c7001c17d80e3022d04de0038c4e826304c416583ba826304c40778131026e275c09e8e63056a051209ec067027a275c19441459422284c1b38a16827b432c1294137a196215a098d0cb10a104be11b8ab3025e332c43d8060825f001c6268367178e01a4559400990b2022408a862f001104b61b38a3882470a740a9857082430bb449589d502162ea2081c98d1472042c46240f7854239fa074c003119a001c52d836b1509039e0038a4906d2298a072c9530c06255a071ce730789035603482dc80df1a7c0dc806e819b14848a640cb8ab60a9c0c740c994760da4463402f805e032477d85b11e0d032620f84191fd102fe0128e4108123ae4014815b014d02f614d8232816f346c3f887a9122d02c630182c4815b0b94696409d8a4a016204dc007076d025675b85ef030e06a2044c5ef009d018618085ef00c1021e51d836714a9021628b80818ab645140c7400b876e002a03ac5950b6d01be2e1856080cf34447324065943e29fc16b8ac880a3079c2054043819a2ba201ac121150900ce4a5851912ad009e526814714fd0096205840901760b7a011c1710811008613482ba802f017c10086170155001e00b9143002e3a5400380230042328c40c4021802e001c0118819000e00940118020804b047c00380231106224c445889910de06c444f4021913a058c3674017800e008c3fe802110c6005c42c881880430db442180691031005e0018023000e1ff405f80b7010e020401280210032210c40c8ca3002e1cac42984b510fa04f41fd845d021e038c43a4017800e006405b80230ffa20640388ca3113a1e6444c8dd5017e02f444186cd0d06005c1e48395113e226c0ac88a4802f0204042820504ba09840448838800f001c0138033002e1a8401a80030322019412683b8806b001c01386930066214c34c831d006a100406a4017804e001c18d80330992005c032835901cd005e0138007063600cc26480170e5600d406a81ea806b008c00380690066325c0214033804e1a4c003831b00d200cc350833b0bea014c14a80170e5614ac4298075086e00d40f7835c806b19348ba863d04fe002c2b88e668067009c00380e9004e1a4c0038069004600cc429869b006a014403390ad019101460138693000e0c6c1b084ff015a01a4028839902d500d6003802700d200cc429864d006a1a9403385f5038618f415b4035800e01a470e8050804f00d401380330d222a2201ac027000e0c6c8a48095049a1a4400b80350d420ee40bb835e806b00d43ec806e806b001c037914900d2041c3b28023006901be00380270d2201bc0c2831d1c4901be00b821103d5017675c840b0ac20a1a028c5f5000d00d65618ad915d20d3c55a4033a292001a013c007004e00cc0349149013a17d2019c007004e1a340349149016217d2013c31b00d21a3402e9149024604bc2fa40178006001e00380510046451c3958ae9158616342c488730d4a04dc5674007804e014401180f7004e01bc028803500462b648a18799228e214c5748ab50a2a00cc8938ae703fa005c3cc80230136153c3528199159e465400582f914e2155c00340338be222441ca8acf035e12f42ab87a501e61df45fa8d5712e1009e072806f00a200d4011802703462b0c8938245156a04b456c8a9915ce125c0d1809b0a9e2ba46fd83dd0fea074c065402780de009c3a39146804f01bc01a80e500a2449c12286dd00661e642a6809b033204c4538802681cb014401180e515b2068c5618a9915d2091455a81b715c5039602880350f3217c444883950205025e24b879280df0144011806f01ca068c3469127048a450c34d8ac30a2a2ad456c8ae9012e052a072c02300a2051442980e515b10516037803511220e5402881038046451c28a8ad915860ac457440f7a286068a04fc557227244ca037c02300a201bc56c809f01cb008c8a191470dae2ad428a8acf00b22ba204fc85300dd025e069899480df008c028806f15b22b9c54c84971586147434681a3048a091c55a855b0cfe04a425d857f072a1e9c3c584f702860d7c1918a8501ca29ba037c68d228e025c1c883f70a2a008c121806f046a09e46d38a07018603dc6de406f8b021e94037887f0efa027c60a819c813f22046be409780a200d40118799228e1454019853d0dba11543378573013e1c948ff8049008a205a028cca300a101660d581ae80a3) (ReplayFast.packedGroup 6 0x216087811100b606e44c781d50361016e02d80850222043c08481130316016c0428111021e04241df81b703aa0ec2089ceb703aa02b44fe83b51409042626681bb03623adc4b6811d070d021625d80d10d3619ac083833b02f6145c2ad808500e637fc25b40858ab6145c25d80d10d36041c33d90cb0d3e451c0428dff09ed02160a181891c3e0e541a5836304c6215c1e2405b8d3619ac083833b00b602140bd405b81a21a6c33d81110212044c087805b03aa02c430181e712cd016e18883bf13fe185c25d85170ab6346c0f38381044619843f5849500b64b24401814e81a303448a3812b0236052408889cb0d3619ac083833b0c0608020a4c14901a2451c112412b82ca0524068812b0372451c0ee81ef18923154102812e83df077406881d502ca046c09581b9228e043c4838207121505960a4811b2196451c6288111021e27240ea890e82930344083869b0cd2432c8a38b2f029231043028c8282931a6c3348107228e2cbc0a480d1025606e40f8816502eb31142ff8c8482cb18140f78c388237451c34d866b020e0cec0688b8b228e1a6c335833b1d95034634d866b020e0cec34f91470bde28bc34f85ef020e1a6c33481b9228e034459784eb13da045c3a6815b000a086208bc69f0d3619a459784eb13da17bc0dc914702ca15bc14740d18d3619948a380d1023642b408b89c08237451c0ba80d18d3e17bc34d86650372451c10880d11872182462e40d18d3e17bc0959147023603440c3411b8222046c4e38c3f03ba068c6384211822242b44c3412b8d3619ac083833b0cca19a48a38b8d18fe04ac62b81110c1227348568c4682572cbc0954207821e451c04281d51225021630b8084822f1a6c33581070676432c0dc9147022e081c0398b7d16fe2e345c381e302f6156c28b85810f4e1e2c1448b78840f451c0888c4f0bfa314a102c1e7185908065c28111138d07fe3018c2083fb001c52c41fb94360b5c53d41f78bde31820f8cc3d0c1231c2008ced3011200420f7c60303ce061a0f4c367000e319a0f3c51d044d07961b3802683a7070c03941c98af600bc2f781b082ab16340aa41c78bde0bdc0f841bb837624d20e1c069036106ee2fe81868367040c086810f1309033625f8563043a03320d8c351119906be001807283570d142db419591a6001c0ca8a60834f001c664409d821a02720d1c3e7059d06760038a6a8333001c4604197838e2b9a0cac36b06d22a2c0018a4683271adc3f585a3034d064625e870909ad062e18b81878316061c5d6418b80d22a620c3c00718620b241b48367126232ec54c8185a24e02520bdc2c317d505de3018bea82e72bf43058bea82e3001c52c8e03147d05ae088812e82cb0fdc29c831f0cd213aa0b1c6130195056641e822880e723d4301807311d505562c7806f0ca9052e5178a130426296a059c2830709013e33f84bb1c5500be0138001000e00bc4908369224a1a644b788cb12d219ac497804f072a0e8c48c838d071e32d48508e7712da177405e404f8002001c0178921004e0da44b7912512d224bc34c868b12a225ac059896d009e180446e40b3914a16ec151402f805e000401388f306d62e6c8928007147e02cc0d486990d160092059c001005e2fcc01388f3224a2fb45f886170d321a2c5e98147000e0b242ee815d0ac24002035cec504e900be0008069119601a4013800106d6000c54140278002001c013802f12422e0c0348a58805f00040038027005e013c76a402f8002001c00a8027804e01ac059802e81d3182c509402f805e01a4074410594c201a45c540b38d321994013806b0002182405984551b8103e63018c2681bf001c529406b8006009c082814b0d321a2c33280070c0601ac02780df18c501ae3058001000e054c018828506021964255806a81bf180c003804f01be2e2c22a80f918a9052e34f85150d321a2c3329125000e31e462e8003170a03e452d8c4f0ab602844e3810b050203cc3d287a7072a1c2c39b878b022a06cc32e8b1705520cd2082c00718fe1a6433280011b82182422a8c468203182c58e40a9892202a207cc5250ab6452c37440ed800e30a41b68b8d00d2298a059c007182e0db45bd806914a100be0038b8506da3082013c0071222001c48684a31202245408089070002242c2ad86990d12243c2ed819480030004013844d1276180c0178940804f009c017c5310d321a240e4402781f2000629880270166001c0769125000604ec0828001137e27244e089a3021e00ba090c60318b900060038027224a04140a5812100020106641860318f100060038027224a000c05980ed027604140008117005f001c72080251d72102c2048561018200ac0ae8257008200bc0b4816508223bc20a5c0ed020a1a7c28a8007029629520a9c0071425048600380250351045e086810b16f9000605980030276001c1648121009e293c5858301035207c432d80011855041605980ed004e000c09d9125000e0da408282c9024228d44d38301009e06a40f88af70cb600045d3410586d202cc0768027000604ec34c867b0d3e14548928105022e2f5c4d68bdd178604340a98bdb0bba185c3178fba82a7000c05989ad01da04ec89280070602013c0d481f115f2196c0008bb6827b1dec85387810f6e177430b86ad068a16e208bc0b301da009c89280030d3e)))) (q (q (ReplayFast.packedGroup 6 0xc4433d81911b2d01e6009806f0d3e02b401b803300b6175c03c81e301e204ba03cc05b002601bc0568063062200cc03c81e31bca06dc6e740798b2a0e5a031c06f0026451c0e8403780de01e4009869b0cd2432c0dc80ad045215cc01b9129015612b40fc80631e8e426484781b5212d018e0318417081e3d02031d08b083a3cc2019c079065a1a6c33490cb037200cc275875100c61022019c01300de02b40dc914701a201ec1b4803281a3004c03780ad00f20cb400b914701a2077409d8fb101ae04741b48c7c81a3004c0378017219606e406840d79f6204741f58e2281a30cb401b85731f6e0206603840880f7318c489851b18a901be037807b0d3e17bc34d867b0372451c0d88369014e01ec34f85ef036206e400b807903161a6c33480d106d20cb4332914703ba08a4040813b0456052c7ce40d18a4e14842948aaf04522b02037c07b0d3e17bc8a3806f14b501ee34f85ef00b6175c0dc81e300f62ba456180d115b101ee34f85ef00861a6c34f805b0bde078c33d81b906b617bc2eb860b01ae01ec10740d7943e015451440a78bde029c07440d180aa2b92053c5ef14aa298c03d8a5880f3432c0dc8e4080df0da40d840138372432c72091470026103431d82c900de451c34d801300b6079c3018c710c0a01e461f406f802606e48a38120802718ec02d81b9002601bc16481e70c0623846d1406f8026432c0dc91471dae18ec16484970a3a3ae420480c90052413c0af83491fed004e31d832d00b6005c34d867b0cd206e4164801300de029c055812f02da04f428c9130814f0cb486580130372029a037c013219606e403780a783c60092037c6031ba1004e31d82c900b61a6c33490cb0372451c03780d70c2e18442048eb9019200a400f801302be0d2405380db01a21d4a06dc4eb0312241206bc4091d720324014801302be0d247f78ffd081e3fea068c1e31bad0326204840b0056072a055d0f909d5016e86580d11d6e016c6ef86031bd5016e0dc90cb0d3619ec02d80d11d6e032405580db0c062d8c6d08187022a0e5406b40db9b522db4056855b0a3a0d9408a40d78a3a0e2a055c0ab1b95032630580c881a3432c068860b15c5034602d869b0cf6432c0dc8adb15da289c56280cf00f7156c448818b072a01ea064c6071bb902ae3018dd2810302ac352405b81021a6c33290cb00b603240688b3f0c163552068c6090c1a2d8a064c6a5019218240558ddc8193357c055c2fb02a9020686586050c06355402dc0790d35005e00b869b0cd6041c19d90cb00b60b0c5fa405b8192005c86580ab00b6075406d405b8102032400b90cb00b634fc06886051b090346064805b2196005c34f85ef156d016e06880810156032402d8017219604440ea89db01ae068c4ee40d183c602aa040c0c9002e1a6c86580d1010201e406b4081a196005c06480d10102036e50681111b0d035e0b589fa81030324068805b002e432c34f80d701b6044428b8a0b0102184c50440db8d3e432c00b80c901a2035c6c286031af5035e2f78ab70222265a068c69b0cca42b2055c0c9002e1a6c33581070676199486580ab215a032400b90cb01a234fc087893c81a3032400b869b0cd6041c19d90cb0156077402d80d106d225244bd8969034624ca064c0170d36041c33490cb0d3e06e48a38b2f09d603242f7811701b627b40ad8005119d032634d8669020e2cbc00b90cb0759016e00b869b0cd6041c19d8669219606e45eb805b1ad238dc59789f11a92042c4aa81170c0a36a202dc69b0cd6041c19d81b92196005c5eb8111021e27c40ea8954802f1a7c0dc801700b6035c2f78aaf0d3e035c2f7805b01a21a6c3358107067606e408b80c881af06e402d801701a21a6c335810706761a7c33490cb228e035c71b8b2f09d617c44f6811b01ca09a405a8b9900790396083828f06d2039206bcd6b010b180c6b3405b802e041c02d8eb7010a1a6c335833b0cd2432c0dc80d701872f343018bc8810b1a7c02d8eb7002e041c2eb869b0cd202140618b2f025e0b24078c0f11b1a040e2fd8d8a81e3079c02a8d888187041c02d8eb70372432c34d8669002e021406180d79c8213aa061c12f0592030c0f38d810c12350a061cd410c1235fa042c69b00f203441b4805b1d6e078c07d405b802e1a6c335810706761a7c02d81ad010a2af408181e3025e175c02a8ab8810b041c34d866909d62cbc0dc9147019e045c4f6874d031a06c202dc05b002e034434d866b020e0cec4c6898506d206c408b80ce80b7005c068869b0cd6041c19d86691c6e075451c83691189005e02d810f0222005c34f80850bde23540ea8998810b016c0878111002e1a6c3358107067602140ea80f0810b133450786030185016e00b869b0cd6041c19d8a491d6e30143018bfa802f016c00b808503ba1a6c335810706762614086812a810b005c02d81dd0d3619ac083833b1d6e02144dc86031365005e08484bb00b6077426680d10d3619ac083833b0d3e175c33d90cb06220444087812b1d6e078c45880170b2a035a095c1e30361042602d81dd037204ac088898f03723adc084412b80b6077434d866b020e0cec0dc89ad010b04340f1807280b71a6c3358107067606e402d8085147606e475b811b97b6044e3018bd4810b016c0dc8111021e021475b80e503aa04264f7860313e5) (q (ReplayFast.packedGroup 6 0x1a4053410f883a0262086c201189d02c61f58098815b0d1c7004099800e02b404c8c33016232f404c8367031601a45d740b1830e0264164818b01120e8204cc0990162062c04482c88163061c05885fd021e03f2058c007030e17f461a8367197d02660c581870162026408682d319460bba058c06905b1026604c818b00060b2400881bb0b5e328c04a40ad8162449c056411381e605ea087c06903150436305818682170044476410986d60152082c9bd02222dda04bc63b0aaa025c1644101802206c207ccac50202336c03480f917ad04060808b570c163682080cac5011236a43018da081f3001c1b38c5e80ab333421f8ccd01f204bc8938ccf14fa31ac3458cd5198e32e42ed805519a103e607c801114fa04e448e40f980d229f207bd1791d9103ce1648df5087103c63018cea81d7450c0d740e987460c5434084bb0ab61fcc28b8192818b0ef406240e78a3a03aa072c5390025036e0038013224e31a40188c67185e000c0088909228614ec29c8c5918ca0ed462540d1800e09ba066c60319c102ae67083b519ad02a64ec840a814f001c52b409f800e2e0204ec60b144101ee3048aa480df001c707405b800e2c4a020c537002500de0038e0880670da449c40319a4600be56b8dbd005e180c6e4402f806201a45f4802f0382328c2f78ca5224e35d46378d991b860fac18882e0806301a40088964805f2b5c0348be90a2a004c67480070eb900960348010802f01cc008c017224e00cc2f78007002206a4635868b02c20092008c03300220da400b85ef043631ac345867b224e00bc1b58b9f172e2e940a3855b172613ec3c6878f0f6e1fc45ce86af0bb616540d5401780220da41b58031005e00441b4803310b200dc5ff801700822f6c2ad81470d0a004c28a84fb0f161e9c140404180220da40198859006e2ffc00b802f17f2165434280130a2a214c1648bcd07d62f345f3829301ee12f43bd83430d8500de0088369002614540198859005e180c5fa8bfb059207142ab8be0806700441b48a4100220da4161402f80220da40bd872b005e28ec03780130a6e28e425d85150d0e051c27c87890efa10b40ee898480632e8c3018b9c805f00441b48161005e17bc43f4011802205840138007006217bc2f6804080630584008800714ba449c0a081948023027c0b0807b06da009c003805b015617bc07c80ab00b6058403d836d006e029c0038011006e01ec0b080330a2a009c05585ef00b60db4053809d000e02a401840ab80b616540b0807b06da00dc053809d000e09ec52c885314aa083452b405b82c2009c0038a5b0bde10d201bc09d006e16bc03d8007013e016c39580ab1496294c52a8063085a12ec3bd8e9b0b2a296a055c72b0216058401380070bde02ac14f8c6301b6315463e83eb017f165402740ab8e56001c3018c0f18ba313c341842d09761dec2688e9a80b7027c0b08037013a01ec0138007017e17bc76a810b0156016c3d286030e16303c8a88c668157304c62a820b18d902760b0807b06da0274053872b006e009c2eb8007013e02ac0738a5514a610b43c087b708e2297a055c16106da029c3958027000e17bc0558c7d18fe31740668c668157058401385d7000e16543018c8918c6315433e842d097606f2053c027000e14dc00980a6813b01ec1b68161004e001c04e80a7833217bc055409d82c2009c003809f013a214c0688a5901ce295433e81e7032a029c52d40d18d421154072409d82c2009c03d80330a2a00dc00380bf0bde02741738c7e813b3b5433e809d0c2e180c03e8c66813b315404e8c6c817f00dc0038a5901ce294c04e8a56813f058401381450bde0b2201bc037017e062c03d803701a202fc003806f130e2c2452881610066296404f8d9d0a79027e248806f000e039c03d8161006614544298a53021e027c52b40bf82c2009c00385ef01ca2c2405f40e582c2009c2f7800703e903460b0802701a217bc01b80070a9202fa068c0370d42001c3ec8986806f01ec00380d1006e01bc0ee8986806f001c01b8c7f02c2009c2f7860301b7001c644403782c2009c2f782c90e560db400380db0b2a180c6138037053e318c29b8c55021e0fac02740db800e30840ee89c681a301ec1b6800701a2036c60f801118e1036e0b0802701a217bc164807b06da001c29480ab004e17bc054800701b6180c76740db9636182c63e40d7820231fa054c0270bde0b24003811500120e541a990ad026a02a42c287a3214e22940ba40d180f60584003806f14b2039c019851501a2296c305815311220e5472a80f281a301ec0b0806f00661454073867d000e29640ca861700fa295a05fc9c70c06272a055c1ff184d01ee0038a2f02c2009c2f780799d960412037c00702c2392a005c6a10015018e341868714b9016e29482c68077390401d401383721a7c00980630bde000c51d869f00c6000c2f7801300b6175c86581b9228e2924517818b00de01cc0f1817b0006015407e40638006004c8a3806300f22e12031c1b900c6004c089803680c701ec164803700b6004c031807303ce078c0bb407b80262fec03cc603006d018e01b860302c2004c86581b9228e2f54031818680df0584031c1470a4202fa01bc00300260b0c5fc401780063012009c1b900de004c34d801700b600dc0318079015a35ac6d283eb0b2a) (ReplayFast.packedGroup 6 0x1a400f83251581007e03485550ac62b8200ec01b0006001c03480668037000c0038166803317a40dc840a800b001434f400f8aae2542002c0190a96214c122828b003600742f7869b0cd2001400783f909ca27b417c8045051d0076866801b0d3619a400784e5048a15342a5885313da0a3c05a80910041006e2a288530026006c2b9801f1506004c4298031001615142a58555013200f400984ad003a426200fc853001615142b9828b002609142a5803b008e12b4183801f00f6012c84c907501320192025c557052d011e4298013007b203c02e403b8a8a0a2c0098170803f073c009830703f602fc303907301322cea00ec07b017e331200dc54b00790066009854d0a8a07aa007c2290ea21a6c3448853002602a2002c01f10a6004c00284eb008e014c02682bb057242bc2028409057a00ec05d880f0bda0c32002c3790096139400e8019003602cc00f869b10a6004c335868d001e0a3c0ad800500e6066475b80fa80771a74344803a815b02b43f94121a22e3a94027c04f00e104760f180088233038c40641178bda039204dc6a10136001c03382e280b7214c02a400d9482296c1b38a84801301a40088117001a002411e4037806e078c02d81178bde000202dc03700d2016c0094037806e03a629d80128073000c01c40e581ca00da073c55b0b02026628e809881c7148c04c40258022009206dc0070261034613e88248167152c05940cd800e31da05fc497013100ee01d8098815714e408040a798d6040204dc6a1013502961cf81288147176c04c409f97f601a4574409d979201a455a409587ce0262016c5190131003e007802c80f7124404c407188460262037c53b02b2053202dc53b0a6e077402f86030dad00f62f7803c80af24341b38922807306cc454403383b6015c1468547014900c666c85fd19b900be0d88a5906d62a0a012c1e500e5002e0198099001600bc012805b03ae337c24b8ce70062036c02a40318066002c6708031000e30740178099004a016c0eb8cdf092233045848c8d01d204d2012c0330016338401c8ce7001600cc54080310066026400585ef004a04e465281c119be335c0518054804b002c0198025123d016e08b800b0066034201cc03300160332019c03300b600e43028dba8073016c0378039000e01ec567405b80de00e401980070132016c03d8acd092201c203dd1270026025403f406f800600440178df700dd016e02d80990066110c01c84ad07d2000c00881db074e004c8a18eeb057e422a038c031000602640808ab12286028c55f405b807200cc02d809880df00cc304895c80b712442498db4806700cc01cc1dd005d00ce0198003002200bc0ea8276806700cc345914318d600de0018100806700bc0198747002500ce009852d005e37dc2a68033006e21640ec819b0d4a00bc3378119006215cc31780710e4a00e43934037800600bc6fb8100806700bc6fb8003000e30ec0198bb88017002c08e800b006e2f82005c00b014e002c01b809e801700dc005805b00d2180c5f3405b8c06065c005c02f001642b403d802f001642b401b80690c122ee2005c05b06820efc01786a1001604840fb80e105ee048c239405b806e016c1b581d280b700c404e803700d204e40e0914302e602645e280e317a100de1b381e9006e001c52b806f0272016a037c00700de312c0f48031006e31948a1809901ce3162037c00714ae07a401b81c100b7180c0374037865a004401b404f8bba0262017c0ab0c16016c3048603005e013c09580bf1982339c0e38a80825704ac0278be71772071c51e40bf800e0d9c0378a57038e30ea02dc02f02562bec02d8b2a8157001c017812b17c22584670404f8256004404c804f025602fc03980ab178a070451e40ab825602fc0398007170200c40bd80ab01c6450c5e840bf800e02fc095813d0022242209ec367015502fe05581e9000e00c4055804f005e02fc1b3914314ae026462c81c101ce069a09ad14319ad02ae017804f015604f448f80db83822a02055c02f00aa036c017804f224e338c0188cdf228602ac04c40db805e04ac068c011123d02fe1b3800718c9013e09580bf009e2f9a05fc0d1005e02fc1b38ce0817f02fc1b380d0817f00bc3018ce6805f001c05f8013005e14ec09e81c912c502fe009802f0a7602fc12c836904e102fe095804f8c062f82017c099025604d40729143017e013c5e28bd1005e2f9c24b8be1014600c2017cbc5224e2f845f183eb070e00ba027c141013204d405f804f01b6450c6c88dbb224e36dc0db80308283026409a80bf009e450c0098515092e00c46c881631b71036e0728d6e809f04d4072804f049e182c5a380891561013e0188135017e026430183eb2286036c02789eb132206dc42c89f6809f00c4340831100261454027826504b6169438840db81b631b2027c60b0026145474e877b022200c4188868104ca1694361804f1c7e02245a940bf826a03948a18099025605ec4fa8c65025e363c1888111159a21646d88daf07d602fc01741358256004400981350a5a06c403f8276826b050409a8030828304ac4a78bd0826b04d42ad80990026145409e81b110b2257c0e289630112257430588da827b04ac0084135825600444ad412b80d20474090c5fd15a504760348ace822f000c00380691502295c1b581b0814f))) (q (ReplayFast.packedGroup 6 0x39041eb403d8bf603f2007c00f000e008c0978013007a000c2ad80550132078400d8b7c807b000c097805506ce039c3d190a7031e183c529822501c200ee2228c4e806f04b452940238026008c01b801b1471008e01b8007004500de0038069006e04e429d836f16de175c01cc00300aa08941b38bcd17962f24400859501fd00de0018069000e042c02a400f806e003c09b40378006003c02a8367013900ce001805506ce08fa011c00300aa0d9c52940138006006c00386aa801f006c0078007043e000c02a836704e5003e0018055000e006c702800980361a2c8a180a68007003c011811d00060024009807f003600cc00889748067000c0118013023a002403f800f0bfa00744be400f8c0600242fd801d12e5002600191430012003c042800300460474004812f001e450c01f800300460474004812f0026145400780bf022a0e540948102801f000c011811d006600240979143002614546b58d8d1afe0ac43058395022a2d3a004c0490066450c011811d0012004c28a8039001e367c01d80591b2d003e01c80490066002400780130a2a12ec01b855b0b021e943be911706ae02c45024037800e008c08e803d001e004c28a80371b9e31d46e984d505aa1dea01cc0410c0600e2020d143004604740b68049228600f407c8617005e004c28a807d001500e60248023023a00f400985150072372c02082d1056100e625d8049228600f401780230026145405b8617006e00e426a87210229012600991430046047428a8049009a3b5c02580b11ba2025c005404ba22e012c3c0404d807a180c6ef404b8ec6180c02780bf1ba1012600980332286001c01e800f0a2a32246f58de51b5a011e18886850162165414c4041807a004c28a80b706e500fe01f8b510c16360201fc003007e181c5a2403f800600f40098515016e181c5a54039804604740df8033800e0614011c01b0202450c011800f00062abc01f803d01f21a1418880130a2a2b0c05885950e2212f400540238006010401c8abd019e008c01940398082002401c877b0f0e1e043db84bb008200fc343803d002614540228aed09f20d2457480a300e901163c390a70ab602b2020c03f000603a401e800f0026145456d8037025e12ec26a877b05aa2b6201fc0e903fa00fc01e8009001e004c28a8003000e294c531898700c6156c37683568073003c0098515007100fe8a1800714a900f642c803e8077006c001805f2286003c4f981111ad500de01b8009001e000c1df812f022227fa01cd11706ae02c44ca4033943a182c55a402f8cfa19fc07c400983aa002400fc01b002f00440e640098036075408080030026002403f400f803e006c00b80390066046c00d801701d205ec0078039006603cc42c800300261454017803b17822ed40908bbc8077006c00b80e902f600bc01c88590006004c28a8605179a2ffc3418ec10ab6301201cc00f003628dc3048a40805f003c00d8003018a031a010c01b0201003e00781d5002d003e010801b005e449c5fc802f10b2008400f80130a2a006c5ea8bfb001e05ec05f816301f900be01c8021003e004c28a801b17aa2fd45fd80b7005d00e601c8021003e006c5ea8bf917f6022401d800f81d2003a01dc01b004605ea01cc021003600e44218061148100e6010801f0026145400d8039023a05ec5ea8bf917ea02dc5fd403980360ce2019cca30309005e00d8016805f05ec0748009001f151c00740238026145444883950561008600d82c2801f006c001813b0d4a07cc007401f80360044075400f800600e43714003803e03942f781170026003c001853910a6008c2a586dc803f003c009853900824ccc0098539001e010422980e510b21e64035400f8142007c2a68013000614e402088530cde002c276857303b21f6c007401f8a9a004c00185390082214c352800b0ae607648b0800f8e4a0044007401d8022006e0038069003e006c8a181b0803701a4010800302c200bc00e801f10a600cc292801b020e0164005401d80d22a341b580ec803703540b0800300360edc00e833b02de0c840ab40338212037a00fc033003e057c2598e86803f000c034803d0362007c01d80db03060cfc428803fa24e033a01dc069007a06c400f80030042145401d80b903da04941018e52803f00fc010801d003e12042bb401f803e3f8201fc02100d20074023803f008e01140018021012627643108739003f007c0054047808a01a4010803d03620a2c023800313b215dc39c84f3155e038c560404794aa296428b8a52808b01a401e81b1024a394c0228515075101160108069003a011401fc03f14b10116010801d0692002c2b9801f207100fe52a82b114c500f60b08069079a0074010800302c203640b781eb026614f201dc06901ed00ce0018032801f003c4ac896e801f158c0074021803a1cac06a8003004238e4344853b000e006c1db8665051601a485481db015e41ec792810f1d7241e2010c007004200ce00d83b68043001c010872b00d2070c019833b01060112019c1c3007e0084110872b00d222bc01d853701aa026c0c090a9011e00cc01e403f80421cac034807702b600fc0d88045809205ba01fc02100d20e64395807702b606c401d8537007e035404d90a9007b02bc79281691fb500ee034848f01b1008607780690006035404d82aa803f) (q (ReplayFast.packedGroup 6 0x7403988530032000c024801f0bde004401380a30192102c04480bc803f001429c801e802b005463f85fd190d005600a836700360b0c5fd401580060054018868b18d6001429a801d002d005600c80050a2a006c00e803b002a0164011805f0622165429c805501620df200bc01700c1008625d80050a2a006c2ca80b10c06445c02e8ce50ef500663449155000500260bc91168007001400d80ab0002001428a801b0202023401480030a6a02c4022911709761dec3c380cf224e010c0318ca88003001429d8001001217bc002853b003d0026002853b0041001600380050056006434f40058066022400d81b90012011401286bd0d36000c002866b00520e3c01683a50bfa024c52f40338112006c0dc8009008a432c0338003007e3904014802d016241ea015c009019d00968658009000e06e40124029806e0152012c25304aa00ac1d540178c060192009c01b01210046008802500ad002e02780bf00f10026003805108ea002c0288017010e2dbc004802903f2004a014c09d002e002c0198eb70036044c00680291c0d00ce04a807b025d00a6058803280270f74245400b80a2005c043807d013a3adc04480c116de006c014800b090e004c01e807b017e00d423d848309021c1c73d80851dca1fbc40a825700d900d60898c4506ce01da009c041017e301464483670069002e0148051002e027475b8b6f0036002442384790016004c020858501361e92005c03d0b0a1e943be800b0aae046406e909e8053014400b807d013a3adc00d869f0bae2dbc04b91430121005e34d867b0e56014404e869f0bae2dbc75b801b012200e404b801707ba076c2a384a50b26154c7604017802e075c040801b1d6e2dbc34f85d7013a1cac048809700720144044808f016200a4135826302fa024c086804d1f4e0f047d54029813a2dbc014408f802e075c040801b1d6e2dbc34f85d7013a1cac048809700720144044907b011e05f4014408f9f62006c0c48feb04d60d1c83483c1011d005e00d8eb7002d020600d8b6f013a1cac040809d21f22dbc0eb8028813b2dbc01f409b8342002a04cc17b017e2ffa01ec17b007a0264301806881330d9c0ef403d98ea0d9c01e4097805a00e601c801281230244301803118ba0d9c5ea409180620244631405183722dbc20540298372451c00d8051081200a409f828e81230d9c5ed4045808a00c203fc36718b501d603f80b10105003602a80b1012a01d2001c0030019023e0018104811b000c0b840678006019a028c00300a1022600181a4810f000c4ec408580064312041c003033d01fe00180f480fb000c7234079800633b2018c00300610156001805480ef000c66240758006330a037c00313a501ae0018cf680d3000c67540658006248a030c003124d017e001892880bb000c5d1405b80062e7202cc0031749015e001892480a7000c679404f800633f2026c0031841012e0018c1e807b000c677403b800630a201ac0031a09008e0018cf8802b000c67f4009803600d400a803b06ce00f4009839f0012012c011817a801300d401e801500760d9c00d80090185012e5e18895025100f6025803d023e14e401f403b800e0054026803d041231540fb803a809b00f402581c1000e10d201ec003009600d400d8015006e00f40b88853029a10bc037403d8006006c01a8015006e214c0228007009600f429c819d0af6026409483c10f9641ca022c007010d00f629c800510a6049c70c84c701a20a3a00ac04b2286000c01a801500360d9c01e8a49073e012c0038a3b005a04a40b8853b1c721a24029403d806a00541b3801b008a216401e8bf917fe028c0278bdb005a0132027c01b006a00541b3804f0d020e7c395817b01c60544005403d806a00541b3801b0079013e01a801506ce027c00d8045006a00541b38ecc808b012c01a801506ce006c00485ef0d3e07dc09c851502f6011417a809e808b0e7c09482c117a90056003801b002a28bc02281f715ea2e12022c01b000e01e400ac015000e10ca00ac007002a0114067800914a901160038015008a00240fb8c5d0c162c42022c007009600548a18c62802b00b425d804b000e01141b7804f002a322463a867f069e156c198857f0f4a1df496491170b4631f200ac04b06de001c0fb8015005a001c328860f0196035a027c00300960dbc00d80cf033a05c464880ca808b00b42eb804f008a296a027c5d7005a17bc0228c7c809b2fe45ed80458162445c7528070806f001c01b40358006011402580350a6a013401840458006012c01a853900aa14d429d851500361a24022915502e101160018031000e013c34484bb003601148aa819c809f000c3449155149900d686581b9006a013c0038053800615841c1840b213a42640d2808c806b000c01a8d050c0633e2027c0030096006c027868916de38e40b8809901c6016c018404f800600d402788530e56015407180f119dd013e001804f006100d6001804b224e0024018804d1d6e00d4027c02d007e015201ac0031c8200fc01a9088809b000c00385150a7214ec02a84bb009a308467c8ceb008b01142ad8214809b12ec05891170f021dec3b1804d014601c2026c003000e33fc67680451845012e001801d00360404039801f0bde07dc024802506990126001800700ad010600d8003019a05ea01fc00510a6) (ReplayFast.packedGroup 4 0xe000400280030a761cac0ae4003800200140bf80010006214c0ae4003800a14f42838001800a005c29a80030026000400a8003001e006400280170a6a00bc00d800b001205ec1b38ed48013002c00285150ab6002405b8ec11d4202c43c78c7d0fe233c2004c0050a2a00246ee8c79017e0292004c0050a2a006c0588009017e22e404c400b800a145400680110016014c05880088023156c05b801f00d5003603c80690042012a001c00f0032005400280170a6a00bc00080110006145400e80310046003403c8069008e012a006c5ef0ab60094058800d19263a843be878f06ae1fc403787f31612020a012c5ef1c65008e0028515003605ec02d855b003f02c4760401d803600741618005002e003c00e80b1000614d400080190a2a007c03f91170f02182c3b18367162a31cc0fb80a3090e01c200fc01d000a005c00780b1002a14d428a80030bde38cc2fe88a6803b003c00c8015000a005c29a802f0002004428a801b003a31746388b850ab6034c7608ea1138e02543c78c3f0fe22c2403a87f2803b003c00c8015000a005c29a802f0002145400d836702f62f542ad8cf110b63a82007c011001d005e00e8003003e1a2c6358017003600740398003003e1a2c63583670115007e00280010a7a004600d80050a72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41278 : (runProg 6 (evenMask 217) (s41278,get4 s41278 0) p41278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h23 h28 h46 h54 h64 h79 h80 h94 h99 h100 h109 h114 h117 h124 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u35 := (R u99 Z1765 99)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s41278 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4056,Z7292,(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z5042 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1805 99),(R Z5412 u117 117),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6008,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4596,Z7784,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1046 u23 23),(R (R Z5119 u20 20) u109 109),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5499 u117 117),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3031 57),Z6428,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4801 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1226,Z5203,Z1226,Z1226⟩,⟨(R u99 Z2220 99),(R Z5647 u117 117),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3441,Z6759,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z583 80),(R Z4902 u127 127),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5319 u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z5778 u114 114) u127 127),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3712,Z7003,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4176 u20 20) u117 117),Z7533,(R u65 Z28 65)⟩,⟨Z895,(R (R Z5065 u20 20) u109 109),Z895,Z895⟩,⟨Z1838,(R Z5437 u114 114),Z1838,Z1838⟩,⟨Z2842,Z6096,Z2842,Z2842⟩⟩,⟨⟨Z296,(R Z4693 u117 117),Z296,Z296⟩,⟨(R u54 Z1086 54),(R (R (R Z5137 u20 20) u100 100) u127 127),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2055,(R (R Z5560 u109 109) u114 114),Z2055,Z2055⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6504,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z472,Z4831,Z472,Z472⟩,⟨(R u121 Z1271 121),Z5224,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2251,(R (R (R Z5683 u100 100) u109 109) u117 117),Z2251,Z2251⟩,⟨Z3505,Z6824,Z3505,Z3505⟩⟩,⟨⟨Z624,(R Z4933 u117 117),Z624,Z624⟩,⟨Z1563,(R Z5348 u117 117),Z1563,Z1563⟩,⟨(R (R Z2556 u114 114) u117 117),(R Z5802 u114 114),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3757,Z7102,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4280,Z7607,(R u1 Z44 1)⟩,⟨Z945,(R (R Z5082 u20 20) u114 114),Z945,Z945⟩,⟨(R (R Z1923 u109 109) u117 117),Z5459,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2885,Z6188,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z332 71),(R Z4755 u20 20),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R Z5158 u20 20),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),(R Z5600 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3324,Z6628,Z3324,Z3324⟩⟩,⟨⟨Z492,Z4856,Z492,Z492⟩,⟨Z1341,(R Z5264 u117 117),Z1341,Z1341⟩,⟨(R (R Z2316 u46 46) u61 61),Z5714,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3586,Z6875,Z3586,Z3586⟩⟩,⟨⟨(R u80 Z693 80),Z4956,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u28 Z1611 28),Z5370,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2643,(R Z5829 u109 109),Z2643,Z2643⟩,⟨Z3800,Z7203,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z159,(R Z4420 u127 127),Z7677,Z159⟩,⟨Z1003,(R Z5099 u20 20),Z1003,Z1003⟩,⟨(R Z1975 u118 118),(R Z5477 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2947 57),Z6280,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4780 u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R Z5177 u20 20) u127 127),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2175,(R (R Z5626 u109 109) u114 114),Z2175,Z2175⟩,⟨Z3382,Z6717,Z3382,Z3382⟩⟩,⟨⟨Z546,(R (R Z4879 u109 109) u117 117),Z546,Z546⟩,⟨(R Z1391 u92 92),Z5295,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2412,(R Z5746 u127 127),Z2412,Z2412⟩,⟨Z3653,Z6897,Z3653,Z3653⟩⟩,⟨⟨(R u80 Z802 80),Z5014,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1715,(R (R Z5391 u109 109) u114 114),Z1715,Z1715⟩,⟨(R Z2689 u20 20),(R (R Z5857 u114 114) u117 117),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3866,Z7262,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4108 u117 117),Z7329,(R u1 Z10 1)⟩,⟨(R u65 Z853 65),(R Z5047 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),Z5420,(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6028,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z247,(R Z4624 u109 109),Z7808,Z247⟩,⟨Z1054,(R (R Z5123 u20 20) u117 117),Z1054,Z1054⟩,⟨Z2031,(R Z5507 u127 127),Z2031,Z2031⟩,⟨(R u124 (R u121 Z3046 121) 124),Z6444,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨Z450,(R Z4805 u109 109),Z450,Z450⟩,⟨Z1231,Z5209,Z1231,Z1231⟩,⟨(R u99 Z2226 99),(R (R Z5655 u100 100) u109 109),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3447,Z6773,Z3447,Z3447⟩⟩,⟨⟨(R Z596 u92 92),(R Z4907 u20 20),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1485,(R Z5323 u117 117),Z1485,Z1485⟩,⟨(R u80 Z2487 80),(R Z5783 u117 117),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3718,Z7024,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4200,Z7554,(R u65 Z32 65)⟩,⟨Z911,(R (R Z5069 u20 20) u117 117),Z911,Z911⟩,⟨Z1871,(R Z5442 u127 127),Z1871,Z1871⟩,⟨(R Z2851 u23 23),Z6116,(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4733 u20 20),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u54 Z1095 54),(R (R Z5142 u20 20) u114 114),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z2070,(R (R Z5565 u109 109) u127 127),Z2070,Z2070⟩,⟨Z3231,Z6524,Z3231,Z3231⟩⟩,⟨⟨Z480,(R Z4837 u127 127),Z480,Z480⟩,⟨(R u121 Z1279 121),(R Z5235 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2260,(R (R Z5693 u100 100) u114 114),Z2260,Z2260⟩,⟨Z3521,Z6852,Z3521,Z3521⟩⟩,⟨⟨(R Z650 u109 109),Z4941,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1577 u23 23),(R Z5353 u100 100),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2576,Z5808,Z2576,Z2576⟩,⟨Z3762,Z7139,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4316,Z7620,(R u65 Z64 65)⟩,⟨Z952,(R (R Z5087 u20 20) u127 127),Z952,Z952⟩,⟨Z1928,Z5464,Z1928,Z1928⟩,⟨Z2910,Z6216,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4760 u20 20) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R Z5162 u20 20),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),(R Z5609 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3341,Z6668,Z3341,Z3341⟩⟩,⟨⟨Z514,Z4863,Z514,Z514⟩,⟨(R u28 Z1349 28),(R Z5271 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2390 126),Z5720,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3596,Z6879,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z719 7),Z4961,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z5376 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u99 Z2649 99),(R (R Z5836 u109 109) u127 127),(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3823,Z7223,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4488 u100 100),Z7708,(R Z165 u20 20)⟩,⟨Z1012,(R Z5105 u20 20),Z1012,Z1012⟩,⟨(R u7 Z1986 7),(R Z5483 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z6352,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4787 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1210,(R (R (R Z5182 u20 20) u114 114) u127 127),Z1210,Z1210⟩,⟨(R Z2185 u122 122),(R (R Z5631 u109 109) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3388,Z6725,Z3388,Z3388⟩⟩,⟨⟨(R u28 Z554 28),Z4884,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1397 28),(R (R Z5302 u114 114) u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2423,Z5756,Z2423,Z2423⟩,⟨Z3663,Z6903,Z3663,Z3663⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R Z5020 u127 127),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨Z1724,(R (R Z5396 u109 109) u127 127),Z1724,Z1724⟩,⟨(R u124 Z2697 124),(R (R Z5865 u117 117) u127 127),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3881,Z7267,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4124 u20 20),Z7364,(R u1 Z15 1)⟩,⟨Z873,(R Z5057 u20 20),Z873,Z873⟩,⟨Z1830,(R Z5427 u117 117),Z1830,Z1830⟩,⟨Z2826,Z6048,Z2826,Z2826⟩⟩,⟨⟨Z269,(R (R Z4648 u109 109) u127 127),Z7813,Z269⟩,⟨(R Z1073 u117 117),(R (R Z5128 u20 20) u100 100),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2041,(R Z5517 u117 117),Z2041,Z2041⟩,⟨(R u121 Z3059 121),Z6464,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z459,(R Z4809 u117 117),Z459,Z459⟩,⟨(R u57 Z1239 57),Z5213,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u99 Z2235 99),(R Z5663 u100 100),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3488,Z6800,Z3488,Z3488⟩⟩,⟨⟨Z606,(R (R Z4913 u20 20) u109 109),Z606,Z606⟩,⟨(R Z1497 u94 94),(R Z5336 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u80 Z2498 80),(R (R Z5790 u109 109) u114 114),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3733,Z7044,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4220,Z7582,(R u1 Z36 1)⟩,⟨(R Z915 u114 114),(R Z5074 u20 20),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1888,(R (R Z5448 u100 100) u114 114),Z1888,Z1888⟩,⟨(R (R Z2873 u117 117) u127 127),Z6136,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4745 u114 114),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1114,(R (R Z5149 u20 20) u109 109),Z1114,Z1114⟩,⟨(R Z2079 u100 100),(R Z5577 u117 117),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6580,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z484,(R (R Z4843 u100 100) u114 114),Z484,Z484⟩,⟨(R u28 Z1291 28),Z5244,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u124 Z2274 124),(R (R Z5698 u100 100) u117 117),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3546,Z6860,Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4945,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1581,(R (R Z5359 u100 100) u117 117),Z1581,Z1581⟩,⟨Z2620,(R Z5818 u109 109),Z2620,Z2620⟩,⟨Z3784,Z7148,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4348 u114 114),Z7637,(R u65 Z68 65)⟩,⟨(R Z966 u67 67),(R Z5091 u20 20),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1954,Z5468,Z1954,Z1954⟩,⟨(R (R Z2925 u118 118) u128 128),Z6240,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4764 u20 20) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1177,(R (R Z5167 u20 20) u109 109),Z1177,Z1177⟩,⟨Z2151,(R Z5613 u117 117),Z2151,Z2151⟩,⟨Z3355,Z6684,Z3355,Z3355⟩⟩,⟨⟨Z519,Z4869,Z519,Z519⟩,⟨Z1381,(R Z5276 u127 127),Z1381,Z1381⟩,⟨(R Z2396 u109 109),(R Z5732 u114 114),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3610,Z6887,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z725 7),Z4984,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z5382 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u99 Z2658 99),(R (R Z5842 u114 114) u127 127),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3833,Z7229,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z4524 u109 109),Z7722,(R (R Z189 u67 67) u100 100)⟩,⟨Z1019,(R Z5110 u20 20),Z1019,Z1019⟩,⟨(R u7 Z1997 7),(R Z5488 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),Z6380,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4791 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1217,(R (R (R Z5189 u20 20) u117 117) u127 127),Z1217,Z1217⟩,⟨Z2189,(R Z5637 u127 127),Z2189,Z2189⟩,⟨Z3415,Z6740,Z3415,Z3415⟩⟩,⟨⟨Z561,(R Z4889 u114 114),Z561,Z561⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u60 60),(R (R Z5309 u117 117) u127 127),(R (R u28 (R Z1416 u20 20) 28) u60 60),(R (R u28 (R Z1416 u20 20) 28) u60 60)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z5764 u109 109) u117 117),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3670,Z6911,Z3670,Z3670⟩⟩,⟨⟨Z811,Z5024,Z811,Z811⟩,⟨Z1743,Z5400,Z1743,Z1743⟩,⟨(R (R Z2715 u100 100) u114 114),Z5960,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3885,Z7278,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4168 u20 20) u114 114),Z7385,(R u65 Z20 65)⟩,⟨(R Z887 u20 20),(R (R Z5061 u20 20) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1834,Z5433,Z1834,Z1834⟩,⟨Z2833,Z6068,Z2833,Z2833⟩⟩,⟨⟨Z292,(R Z4676 u114 114),Z7843,Z292⟩,⟨Z1077,(R (R (R Z5132 u20 20) u100 100) u114 114),Z1077,Z1077⟩,⟨Z2048,(R Z5534 u109 109),Z2048,Z2048⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z6484,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z464,Z4819,Z464,Z464⟩,⟨(R u57 Z1254 57),(R Z5218 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2244,(R (R Z5671 u100 100) u127 127),Z2244,Z2244⟩,⟨Z3498,Z6814,Z3498,Z3498⟩⟩,⟨⟨Z618,(R (R Z4920 u20 20) u127 127),Z618,Z618⟩,⟨Z1556,(R Z5344 u109 109),Z1556,Z1556⟩,⟨(R u57 Z2521 57),(R (R Z5795 u109 109) u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3741,Z7062,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4232 u114 114),Z7602,(R u1 Z40 1)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z5078 u20 20),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1897,Z5455,Z1897,Z1897⟩,⟨(R (R Z2877 u117 117) u127 127),Z6168,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4751 u20 20),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5153 u20 20) u117 117),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2083,(R Z5588 u100 100),Z2083,Z2083⟩,⟨Z3320,Z6596,Z3320,Z3320⟩⟩,⟨⟨Z488,(R Z4851 u109 109),Z488,Z488⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5255 u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u124 Z2284 124),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3570,Z6870,Z3570,Z3570⟩⟩,⟨⟨Z683,Z4949,Z683,Z683⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5365 u109 109),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R Z2638 u35 35),(R (R (R Z5824 u109 109) u114 114) u117 117),(R Z2638 u35 35),(R Z2638 u35 35)⟩,⟨Z3791,Z7171,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4400 u114 114),Z7673,(R u7 (R u1 Z89 1) 7)⟩,⟨Z997,(R Z5095 u20 20),Z997,Z997⟩,⟨Z1968,(R Z5473 u109 109),Z1968,Z1968⟩,⟨(R (R Z2930 u118 118) u128 128),Z6260,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4771,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1198,(R (R Z5172 u20 20) u114 114),Z1198,Z1198⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5619 u114 114),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3373,Z6704,Z3373,Z3373⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z4875 u127 127),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1387,(R (R Z5286 u109 109) u114 114),Z1387,Z1387⟩,⟨Z2405,(R Z5740 u114 114),Z2405,Z2405⟩,⟨Z3620,Z6892,Z3620,Z3620⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4996 u100 100) u114 114),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5386 u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2667,(R Z5851 u127 127),Z2667,Z2667⟩,⟨Z3840,Z7243,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4552 u127 127),Z7771,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R (R Z5115 u20 20) u100 100),Z1023,Z1023⟩,⟨(R u71 Z2013 71),(R Z5494 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6404,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4795 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,Z5199,Z1222,Z1222⟩,⟨(R Z2213 u35 35),(R (R Z5642 u114 114) u127 127),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3424,Z6746,Z3424,Z3424⟩⟩,⟨⟨Z574,Z4895,Z574,Z574⟩,⟨Z1447,(R Z5315 u100 100),Z1447,Z1447⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z5771,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3696,Z6963,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z825 1),(R Z5036 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5405 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2738,Z5980,Z2738,Z2738⟩,⟨(R Z4004 u100 100),Z7285,(R Z4004 u100 100),(R Z4004 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4075 u100 100),Z7314,(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R (R Z5043 u114 114) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1808 99),(R (R Z5414 u117 117) u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6012,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4600 u114 114),Z7785,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1047 u23 23),(R Z5120 u20 20),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5500,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3032 57),Z6432,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4802,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1228,(R Z5204 u117 117),Z1228,Z1228⟩,⟨Z2222,(R (R Z5649 u117 117) u127 127),Z2222,Z2222⟩,⟨Z3443,Z6760,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z585 80),(R Z4904 u20 20),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5320,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z5779 u117 117),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3713,Z7010,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4187 u20 20) u127 127),Z7535,(R u65 Z29 65)⟩,⟨Z901,(R Z5066 u20 20),Z901,Z901⟩,⟨(R Z1839 u35 35),Z5438,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R Z2848 u23 23),Z6100,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨Z297,(R Z4709 u117 117),Z297,Z297⟩,⟨Z1088,(R Z5138 u20 20),Z1088,Z1088⟩,⟨Z2056,(R Z5561 u109 109),Z2056,Z2056⟩,⟨(R u126 Z3198 126),Z6512,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z476,(R Z4832 u114 114),Z476,Z476⟩,⟨(R u121 Z1274 121),(R Z5227 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2253,(R (R (R Z5686 u100 100) u109 109) u127 127),Z2253,Z2253⟩,⟨Z3506,Z6833,Z3506,Z3506⟩⟩,⟨⟨Z625,Z4937,Z625,Z625⟩,⟨Z1566,Z5349,Z1566,Z1566⟩,⟨(R u54 Z2566 54),(R (R Z5803 u114 114) u117 117),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3758,Z7112,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4292 u114 114),Z7608,(R u1 Z45 1)⟩,⟨Z947,(R Z5083 u20 20),Z947,Z947⟩,⟨Z1924,(R Z5460 u117 117),Z1924,Z1924⟩,⟨Z2888,Z6192,Z2888,Z2888⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z4756 u20 20) u100 100),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u71 Z1165 71),(R (R Z5159 u20 20) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),(R Z5602 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3325,Z6656,Z3325,Z3325⟩⟩,⟨⟨Z493,Z4859,Z493,Z493⟩,⟨(R u28 Z1342 28),Z5265,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5716 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3589,Z6876,Z3589,Z3589⟩⟩,⟨⟨Z696,Z4957,Z696,Z696⟩,⟨(R u80 Z1640 80),Z5373,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u99 Z2645 99),(R (R Z5831 u109 109) u127 127),(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3818,Z7204,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4448 u114 114),Z7699,(R Z162 u20 20)⟩,⟨Z1006,(R (R Z5101 u20 20) u127 127),Z1006,Z1006⟩,⟨(R Z1976 u118 118),Z5478,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6284,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4781,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1206 u23 23),(R (R Z5178 u20 20) u114 114),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2177,(R Z5627 u109 109),Z2177,Z2177⟩,⟨Z3384,Z6719,Z3384,Z3384⟩⟩,⟨⟨Z548,(R Z4880 u109 109),Z548,Z548⟩,⟨(R Z1392 u92 92),(R Z5298 u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2413,(R Z5747 u117 117),Z2413,Z2413⟩,⟨Z3656,Z6898,Z3656,Z3656⟩⟩,⟨⟨(R u80 Z803 80),(R Z5015 u114 114),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1717,(R Z5392 u109 109),Z1717,Z1717⟩,⟨(R (R Z2690 u20 20) u60 60),(R (R (R Z5859 u114 114) u117 117) u127 127),(R (R Z2690 u20 20) u60 60),(R (R Z2690 u20 20) u60 60)⟩,⟨Z3868,Z7263,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4120 u127 127),Z7334,(R u1 Z11 1)⟩,⟨(R u65 Z854 65),Z5048,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),Z5421,(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6032,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z259,(R (R Z4628 u109 109) u114 114),Z7809,Z259⟩,⟨Z1070,(R Z5124 u20 20),Z1070,Z1070⟩,⟨Z2033,Z5511,Z2033,Z2033⟩,⟨(R u124 (R u121 Z3047 121) 124),Z6448,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z452,Z4806,Z452,Z452⟩,⟨Z1232,(R Z5210 u100 100),Z1232,Z1232⟩,⟨(R u99 Z2230 99),(R (R Z5657 u100 100) u114 114),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3452,Z6774,Z3452,Z3452⟩⟩,⟨⟨Z599,(R Z4908 u20 20),Z599,Z599⟩,⟨Z1487,Z5324,Z1487,Z1487⟩,⟨(R u80 Z2489 80),(R (R Z5785 u117 117) u127 127),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3719,Z7025,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4208 u100 100),Z7569,(R u65 Z33 65)⟩,⟨(R Z912 u114 114),(R Z5070 u20 20),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1876,(R Z5443 u100 100),Z1876,Z1876⟩,⟨Z2857,Z6120,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z304 7),(R Z4739 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,(R (R Z5144 u20 20) u117 117),Z1103,Z1103⟩,⟨Z2072,(R Z5566 u114 114),Z2072,Z2072⟩,⟨(R (R Z3232 u61 61) u64 64),Z6528,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z481,(R Z4839 u100 100),Z481,Z481⟩,⟨(R u121 Z1280 121),(R Z5239 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2269,(R (R (R Z5694 u100 100) u114 114) u117 117),Z2269,Z2269⟩,⟨Z3522,Z6857,Z3522,Z3522⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4942,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1578 u23 23),(R Z5354 u100 100),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u54 Z2579 54),(R Z5811 u117 117),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3763,Z7141,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4320,Z7621,(R u65 Z65 65)⟩,⟨Z958,(R Z5088 u20 20),Z958,Z958⟩,⟨Z1931,(R Z5465 u109 109),Z1931,Z1931⟩,⟨Z2911,Z6220,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z338 7),(R Z4761 u20 20),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R (R Z5164 u20 20) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),Z5610,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3351,Z6672,Z3351,Z3351⟩⟩,⟨⟨Z515,Z4865,Z515,Z515⟩,⟨Z1358,Z5272,Z1358,Z1358⟩,⟨(R u126 Z2391 126),(R Z5725 u109 109),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3606,Z6882,Z3606,Z3606⟩⟩,⟨⟨(R u7 Z720 7),Z4963,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1680 u35 35),Z5377,(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u99 Z2651 99),(R Z5838 u114 114),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3824,Z7224,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4489 u100 100) u114 114),Z7718,(R Z166 u20 20)⟩,⟨Z1015,(R (R Z5107 u20 20) u109 109),Z1015,Z1015⟩,⟨(R u7 Z1987 7),(R (R Z5484 u109 109) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z6356,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4788,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,(R (R Z5183 u20 20) u117 117),Z1212,Z1212⟩,⟨(R Z2186 u122 122),(R Z5632 u114 114),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3390,Z6726,Z3390,Z3390⟩⟩,⟨⟨Z555,(R Z4885 u117 117),Z555,Z555⟩,⟨(R u28 Z1400 28),(R Z5303 u117 117),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2425,Z5758,Z2425,Z2425⟩,⟨Z3665,Z6905,Z3665,Z3665⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),(R Z5021 u109 109),(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨Z1726,(R Z5397 u114 114),Z1726,Z1726⟩,⟨Z2699,(R Z5867 u127 127),Z2699,Z2699⟩,⟨Z3882,Z7268,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4128 u20 20),Z7371,(R u1 Z16 1)⟩,⟨Z882,(R Z5058 u20 20),Z882,Z882⟩,⟨Z1831,Z5428,Z1831,Z1831⟩,⟨Z2827,Z6052,Z2827,Z2827⟩⟩,⟨⟨Z270,(R Z4652 u114 114),Z7814,Z270⟩,⟨(R Z1074 u117 117),(R (R Z5129 u20 20) u100 100),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2042,Z5518,Z2042,Z2042⟩,⟨(R u121 Z3060 121),Z6472,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z460,Z4810,Z460,Z460⟩,⟨(R u57 Z1242 57),(R Z5214 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,(R (R Z5666 u100 100) u114 114),Z2238,Z2238⟩,⟨Z3489,Z6810,Z3489,Z3489⟩⟩,⟨⟨Z609,(R Z4914 u20 20),Z609,Z609⟩,⟨(R Z1498 u94 94),(R Z5340 u100 100),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2501 u128 128),(R Z5791 u109 109),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3735,Z7047,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4221 u109 109),Z7583,(R u1 Z37 1)⟩,⟨(R Z916 u114 114),(R Z5075 u20 20),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1893,(R Z5449 u100 100),Z1893,Z1893⟩,⟨(R Z2874 u117 117),Z6148,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z315 7),Z4746,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),(R Z5150 u20 20),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2080,(R Z5581 u117 117),Z2080,Z2080⟩,⟨Z3317,Z6584,Z3317,Z3317⟩⟩,⟨⟨Z485,(R Z4844 u100 100),Z485,Z485⟩,⟨(R u28 Z1302 28),(R Z5246 u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2275,(R Z5699 u100 100),Z2275,Z2275⟩,⟨Z3547,Z6861,Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4946 u114 114),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1584,(R Z5360 u100 100),Z1584,Z1584⟩,⟨Z2622,(R (R Z5819 u109 109) u117 117),Z2622,Z2622⟩,⟨Z3786,Z7158,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4356 u117 117),Z7654,(R u65 Z69 65)⟩,⟨(R Z967 u67 67),(R Z5092 u20 20),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1959,(R Z5469 u117 117),Z1959,Z1959⟩,⟨(R (R Z2926 u118 118) u128 128),Z6244,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4765 u20 20),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R (R (R Z5168 u20 20) u109 109) u117 117),Z1182,Z1182⟩,⟨(R (R Z2157 u46 46) u58 58),Z5614,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3357,Z6688,Z3357,Z3357⟩⟩,⟨⟨Z529,(R Z4870 u114 114),Z529,Z529⟩,⟨Z1384,(R Z5277 u109 109),Z1384,Z1384⟩,⟨Z2401,Z5735,Z2401,Z2401⟩,⟨Z3611,Z6888,Z3611,Z3611⟩⟩,⟨⟨(R u80 Z795 80),(R Z4985 u114 114),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u65 Z1695 65),Z5383,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u99 Z2659 99),Z5844,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3835,Z7232,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z4528,Z7723,(R (R Z190 u67 67) u100 100)⟩,⟨(R Z1020 u92 92),(R (R Z5111 u20 20) u117 117),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2007 71),Z5489,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),Z6384,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4792,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1219,(R (R Z5191 u20 20) u127 127),Z1219,Z1219⟩,⟨Z2196,(R Z5638 u114 114),Z2196,Z2196⟩,⟨Z3417,Z6742,Z3417,Z3417⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4890 u114 114) u117 117),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R u28 (R Z1418 u20 20) 28) u60 60),(R Z5311 u127 127),(R (R u28 (R Z1418 u20 20) 28) u60 60),(R (R u28 (R Z1418 u20 20) 28) u60 60)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5765 u109 109),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3689,Z6912,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z814 1),Z5026,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,(R Z5402 u127 127),Z1756,Z1756⟩,⟨(R u54 Z2722 54),Z5964,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3886,Z7279,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4172 u20 20),Z7495,(R u65 Z21 65)⟩,⟨(R Z888 u20 20),(R Z5062 u20 20),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1835,Z5434,Z1835,Z1835⟩,⟨Z2836,Z6080,Z2836,Z2836⟩⟩,⟨⟨Z293,(R (R Z4680 u114 114) u117 117),Z7844,Z293⟩,⟨Z1079,(R (R Z5133 u20 20) u100 100),Z1079,Z1079⟩,⟨Z2052,(R Z5545 u114 114),Z2052,Z2052⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z6488,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z465,(R Z4822 u117 117),Z465,Z465⟩,⟨(R u121 Z1265 121),Z5219,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2246,(R Z5675 u100 100),Z2246,Z2246⟩,⟨Z3500,Z6818,Z3500,Z3500⟩⟩,⟨⟨Z620,(R Z4929 u109 109),Z620,Z620⟩,⟨Z1557,Z5345,Z1557,Z1557⟩,⟨(R u57 Z2522 57),(R Z5796 u114 114),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3754,Z7089,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4236,Z7603,(R u1 Z41 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z5079 u20 20),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1898,(R Z5456 u109 109),Z1898,Z1898⟩,⟨Z2878,Z6172,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z322 71),(R Z4752 u20 20),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5154 u20 20),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),(R (R Z5592 u100 100) u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3321,Z6600,Z3321,Z3321⟩⟩,⟨⟨Z489,(R Z4853 u114 114),Z489,Z489⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5259,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u124 Z2287 124),(R (R Z5706 u100 100) u127 127),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3581,Z6871,Z3581,Z3581⟩⟩,⟨⟨Z685,(R Z4951 u127 127),Z685,Z685⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5367 u114 114),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R Z2639 u35 35),(R (R Z5825 u109 109) u114 114),(R Z2639 u35 35),(R Z2639 u35 35)⟩,⟨Z3793,Z7172,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4405 u117 117),Z7674,(R u7 (R u1 Z99 1) 7)⟩,⟨Z999,(R (R Z5096 u20 20) u114 114),Z999,Z999⟩,⟨(R Z1971 u118 118),Z5474,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2940 57),Z6264,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4776 u109 109),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1202,(R Z5173 u20 20),Z1202,Z1202⟩,⟨Z2166,Z5620,Z2166,Z2166⟩,⟨Z3375,Z6708,Z3375,Z3375⟩⟩,⟨⟨(R Z543 u67 67),(R Z4876 u109 109),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1388 u92 92),(R (R Z5288 u109 109) u117 117),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2407,(R (R Z5742 u114 114) u127 127),Z2407,Z2407⟩,⟨Z3627,Z6893,Z3627,Z3627⟩⟩,⟨⟨(R u80 Z799 80),(R Z4997 u100 100),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u65 Z1703 65),Z5387,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,(R (R Z5853 u114 114) u117 117),Z2669,Z2669⟩,⟨Z3841,Z7257,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4564,Z7772,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,(R Z5116 u20 20),Z1032,Z1032⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5495 u114 114) u117 117),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z3018,Z6408,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),Z4796,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1223,(R Z5200 u109 109),Z1223,Z1223⟩,⟨(R Z2214 u35 35),(R Z5643 u117 117),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3425,Z6751,Z3425,Z3425⟩⟩,⟨⟨Z576,(R Z4897 u127 127),Z576,Z576⟩,⟨Z1461,Z5316,Z1461,Z1461⟩,⟨Z2454,(R Z5774 u114 114),Z2454,Z2454⟩,⟨Z3707,Z6965,Z3707,Z3707⟩⟩,⟨⟨(R u1 Z827 1),Z5037,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5407 u114 114) u127 127),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z5984,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨Z4016,Z7286,Z4016,Z4016⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4096,Z7320,(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z5044 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),(R Z5416 u127 127),(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6016,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4608 u117 117),Z7786,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1048,(R (R Z5121 u20 20) u114 114),Z1048,Z1048⟩,⟨(R u71 Z2023 71),(R Z5503 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z6436,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,Z4803,Z436,Z436⟩,⟨Z1229,(R Z5207 u127 127),Z1229,Z1229⟩,⟨(R u99 Z2223 99),(R Z5651 u127 127),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3445,Z6762,Z3445,Z3445⟩⟩,⟨⟨Z587,(R Z4905 u20 20),Z587,Z587⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5321 u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z5780,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3715,Z7022,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4196,Z7540,(R u65 Z30 65)⟩,⟨Z904,(R (R Z5067 u20 20) u114 114),Z904,Z904⟩,⟨(R Z1842 u35 35),(R Z5439 u117 117),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R Z2849 u23 23),Z6104,(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨Z298,(R Z4712 u117 117),Z298,Z298⟩,⟨(R u54 Z1089 54),(R (R Z5140 u20 20) u109 109),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2058,(R (R Z5562 u109 109) u117 117),Z2058,Z2058⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6516,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨Z478,Z4833,Z478,Z478⟩,⟨(R u121 Z1276 121),(R Z5229 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2255,(R (R Z5687 u100 100) u114 114),Z2255,Z2255⟩,⟨Z3517,Z6848,Z3517,Z3517⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4939,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1569,(R Z5351 u127 127),Z1569,Z1569⟩,⟨(R u54 Z2567 54),(R Z5804 u114 114),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3759,Z7122,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4300 u117 117),Z7618,(R u65 Z62 65)⟩,⟨Z948,(R (R Z5084 u20 20) u117 117),Z948,Z948⟩,⟨Z1925,Z5461,Z1925,Z1925⟩,⟨(R u54 Z2891 54),Z6200,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z334,(R Z4758 u20 20),Z334,Z334⟩,⟨(R u71 Z1167 71),(R Z5160 u20 20),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z5605,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,Z6660,Z3326,Z3326⟩⟩,⟨⟨Z499,(R Z4860 u109 109),Z499,Z499⟩,⟨(R u28 Z1346 28),Z5268,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2386 126),Z5718,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3591,Z6877,Z3591,Z3591⟩⟩,⟨⟨(R Z703 u94 94),Z4959,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5374 u109 109),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2646,(R (R Z5832 u109 109) u117 117),Z2646,Z2646⟩,⟨Z3821,Z7209,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z163,(R Z4453 u117 117),Z7701,Z163⟩,⟨Z1008,(R Z5102 u20 20),Z1008,Z1008⟩,⟨Z1977,(R Z5481 u109 109),Z1977,Z1977⟩,⟨(R u121 Z2954 121),Z6288,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4784,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1207 u20 20) u23 23),(R (R (R Z5179 u20 20) u114 114) u117 117),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2180,(R (R Z5628 u109 109) u117 117),Z2180,Z2180⟩,⟨Z3385,Z6720,Z3385,Z3385⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4882 u109 109) u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1393,(R (R Z5299 u114 114) u117 117),Z1393,Z1393⟩,⟨Z2415,(R (R Z5749 u117 117) u127 127),Z2415,Z2415⟩,⟨Z3658,Z6899,Z3658,Z3658⟩⟩,⟨⟨(R u80 Z804 80),Z5016,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1720,(R (R Z5393 u109 109) u117 117),Z1720,Z1720⟩,⟨(R (R Z2691 u20 20) u60 60),(R (R Z5861 u114 114) u127 127),(R (R Z2691 u20 20) u60 60),(R (R Z2691 u20 20) u60 60)⟩,⟨Z3875,Z7264,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4121 u20 20),Z7337,(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z5050 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5423 u109 109),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6036,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z267,(R (R Z4633 u109 109) u117 117),Z7810,Z267⟩,⟨(R Z1071 u117 117),(R (R Z5126 u20 20) u127 127),(R Z1071 u117 117),(R Z1071 u117 117)⟩,⟨Z2035,(R Z5513 u109 109),Z2035,Z2035⟩,⟨(R u124 (R u121 Z3048 121) 124),Z6452,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z453,(R Z4807 u114 114),Z453,Z453⟩,⟨Z1233,Z5211,Z1233,Z1233⟩,⟨(R u99 Z2232 99),(R Z5660 u100 100),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3454,Z6794,Z3454,Z3454⟩⟩,⟨⟨Z602,(R Z4911 u20 20),Z602,Z602⟩,⟨(R Z1495 u94 94),(R Z5326 u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u80 Z2493 80),(R Z5787 u127 127),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3721,Z7026,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4212,Z7572,(R (R u65 Z34 65) u67 67)⟩,⟨(R Z913 u114 114),(R (R Z5072 u20 20) u127 127),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1879,(R Z5444 u100 100),Z1879,Z1879⟩,⟨Z2858,Z6124,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z306 7),(R Z4743 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,(R Z5145 u20 20),Z1105,Z1105⟩,⟨(R Z2077 u100 100),(R (R Z5573 u114 114) u117 117),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6532,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z482,(R Z4840 u100 100),Z482,Z482⟩,⟨Z1288,(R Z5241 u114 114),Z1288,Z1288⟩,⟨(R u124 Z2271 124),(R (R Z5695 u100 100) u114 114),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3524,Z6858,Z3524,Z3524⟩⟩,⟨⟨Z652,Z4943,Z652,Z652⟩,⟨(R Z1579 u23 23),(R (R Z5357 u100 100) u114 114),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R Z2584 u58 58),(R Z5815 u127 127),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3776,Z7146,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4328,Z7622,(R u65 Z66 65)⟩,⟨Z961,(R Z5089 u20 20),Z961,Z961⟩,⟨Z1937,Z5466,Z1937,Z1937⟩,⟨Z2914,Z6224,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4762 u20 20) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R (R Z5165 u20 20) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,(R Z5611 u114 114),Z2136,Z2136⟩,⟨Z3352,Z6676,Z3352,Z3352⟩⟩,⟨⟨Z517,(R Z4867 u127 127),Z517,Z517⟩,⟨Z1378,(R Z5273 u117 117),Z1378,Z1378⟩,⟨(R u126 Z2393 126),(R (R Z5726 u109 109) u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3608,Z6884,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z722 7),(R Z4965 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5379,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u99 Z2655 99),(R (R Z5839 u114 114) u117 117),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3825,Z7225,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z181,(R (R Z4491 u100 100) u114 114),Z7719,Z181⟩,⟨(R Z1017 u92 92),(R Z5108 u20 20),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1992 7),(R Z5485 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2958 121),Z6360,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4789,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1213,(R (R Z5186 u20 20) u127 127),Z1213,Z1213⟩,⟨(R Z2187 u122 122),Z5633,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3412,Z6731,Z3412,Z3412⟩⟩,⟨⟨(R u28 Z556 28),Z4886,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1406 28),Z5304,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2426,(R Z5760 u127 127),Z2426,Z2426⟩,⟨Z3666,Z6906,Z3666,Z3666⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),Z5022,(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1729,Z5398,Z1729,Z1729⟩,⟨(R u124 Z2701 124),(R (R Z5870 u117 117) u127 127),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3883,Z7270,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4136 u20 20),Z7383,(R u1 Z17 1)⟩,⟨Z884,(R Z5059 u20 20),Z884,Z884⟩,⟨Z1832,(R Z5430 u127 127),Z1832,Z1832⟩,⟨Z2828,Z6056,Z2828,Z2828⟩⟩,⟨⟨Z287,(R Z4660 u117 117),Z7833,Z287⟩,⟨(R Z1075 u117 117),(R (R (R Z5130 u20 20) u100 100) u109 109),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2044,(R Z5521 u100 100),Z2044,Z2044⟩,⟨(R u124 Z3105 124),Z6476,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z461,(R Z4812 u127 127),Z461,Z461⟩,⟨(R u57 Z1248 57),Z5215,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R (R Z5668 u100 100) u117 117),Z2242,Z2242⟩,⟨Z3491,Z6812,Z3491,Z3491⟩⟩,⟨⟨Z611,(R (R Z4915 u20 20) u114 114),Z611,Z611⟩,⟨Z1553,Z5342,Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R (R Z5792 u109 109) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3737,Z7048,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4224 u109 109),Z7599,(R u1 Z38 1)⟩,⟨Z917,(R (R Z5076 u20 20) u100 100),Z917,Z917⟩,⟨Z1894,(R (R Z5450 u100 100) u117 117),Z1894,Z1894⟩,⟨(R (R Z2875 u117 117) u127 127),Z6152,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4748,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5151 u20 20) u114 114),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2081 u100 100),(R (R Z5583 u117 117) u127 127),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3318,Z6588,Z3318,Z3318⟩⟩,⟨⟨Z486,(R (R Z4845 u100 100) u117 117),Z486,Z486⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5252 u100 100) u114 114),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u124 Z2278 124),(R (R Z5701 u100 100) u127 127),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3550,Z6862,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z679 80),Z4947,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1600 u79 79),Z5363,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R Z2634 u35 35),(R Z5820 u109 109),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3787,Z7159,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4380,Z7656,(R u65 Z70 65)⟩,⟨(R Z968 u67 67),(R Z5093 u20 20),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1963,Z5470,Z1963,Z1963⟩,⟨(R (R Z2928 u118 118) u128 128),Z6248,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4767 u20 20) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1196,(R (R Z5169 u20 20) u109 109),Z1196,Z1196⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5616 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3359,Z6692,Z3359,Z3359⟩⟩,⟨⟨Z535,Z4871,Z535,Z535⟩,⟨Z1385,(R Z5279 u114 114),Z1385,Z1385⟩,⟨Z2402,(R Z5738 u114 114),Z2402,Z2402⟩,⟨Z3612,Z6889,Z3612,Z3612⟩⟩,⟨⟨(R u80 Z796 80),(R Z4992 u100 100),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5384 u114 114),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2661,(R Z5847 u117 117),Z2661,Z2661⟩,⟨Z3837,Z7235,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R Z4532 u114 114),Z7724,(R (R Z191 u67 67) u100 100)⟩,⟨(R Z1021 u92 92),(R Z5112 u20 20),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5491,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2962 121),Z6392,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4793 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1220,Z5193,Z1220,Z1220⟩,⟨(R Z2210 u35 35),(R (R Z5639 u114 114) u117 117),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3418,Z6743,Z3418,Z3418⟩⟩,⟨⟨(R u28 Z566 28),(R Z4891 u114 114),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u60 60),Z5313,(R (R u28 (R Z1419 u20 20) 28) u60 60),(R (R u28 (R Z1419 u20 20) 28) u60 60)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R Z5767 u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3690,Z6926,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z817 1),(R Z5029 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5403 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u54 Z2729 54),Z5968,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3984,Z7281,Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4173 u20 20) u117 117),Z7506,(R u65 Z22 65)⟩,⟨Z891,(R Z5063 u20 20),Z891,Z891⟩,⟨Z1836,(R Z5435 u109 109),Z1836,Z1836⟩,⟨Z2837,Z6084,Z2837,Z2837⟩⟩,⟨⟨Z294,(R Z4684 u114 114),Z7845,Z294⟩,⟨(R u54 Z1080 54),(R (R (R Z5134 u20 20) u100 100) u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2053,(R Z5550 u127 127),Z2053,Z2053⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z6492,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z469,Z4828,Z469,Z469⟩,⟨(R u121 Z1268 121),(R Z5221 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2247,(R Z5677 u100 100),Z2247,Z2247⟩,⟨Z3501,Z6821,Z3501,Z3501⟩⟩,⟨⟨Z621,Z4930,Z621,Z621⟩,⟨Z1559,(R Z5346 u114 114),Z1559,Z1559⟩,⟨(R u121 Z2547 121),Z5797,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3755,Z7091,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4240 u117 117),Z7604,(R u1 Z42 1)⟩,⟨(R (R Z942 u20 20) u23 23),(R (R Z5080 u20 20) u109 109),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R Z1919 u109 109),Z5457,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u54 Z2882 54),Z6180,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4753 u20 20),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R (R Z5156 u20 20) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R Z5593 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,Z6608,Z3322,Z3322⟩⟩,⟨⟨Z490,Z4854,Z490,Z490⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5262 u114 114),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2290 u100 100),(R Z5711 u114 114),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3583,Z6873,Z3583,Z3583⟩⟩,⟨⟨(R u80 Z689 80),Z4953,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5368,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2640,(R (R (R Z5827 u109 109) u114 114) u127 127),Z2640,Z2640⟩,⟨Z3795,Z7182,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4407 u117 117),Z7675,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1000,(R Z5097 u20 20),Z1000,Z1000⟩,⟨(R Z1973 u118 118),(R Z5475 u114 114),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2941 57),Z6272,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4777,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1203 u20 20) u23 23),(R (R Z5174 u20 20) u117 117),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z2167,(R Z5621 u117 117),Z2167,Z2167⟩,⟨Z3376,Z6712,Z3376,Z3376⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z4877 u109 109) u114 114),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R Z1389 u92 92),(R Z5292 u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2408,(R Z5743 u117 117),Z2408,Z2408⟩,⟨Z3632,Z6895,Z3632,Z3632⟩⟩,⟨⟨(R u80 Z800 80),Z5007,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1712,(R Z5389 u127 127),Z1712,Z1712⟩,⟨Z2672,(R Z5854 u114 114),Z2672,Z2672⟩,⟨Z3854,Z7259,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4568 u114 114),Z7782,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1041,(R Z5117 u20 20),Z1041,Z1041⟩,⟨(R u71 Z2018 71),(R Z5496 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),Z6416,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4798 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1224,Z5201,Z1224,Z1224⟩,⟨(R u99 Z2217 99),Z5644,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3427,Z6755,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z577 80),(R Z4898 u117 117),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1464,Z5317,Z1464,Z1464⟩,⟨Z2459,(R (R Z5775 u114 114) u117 117),Z2459,Z2459⟩,⟨Z3708,Z6976,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z840 65),Z5039,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5408 u117 117),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z5988,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R Z4028 u114 114),Z7289,(R Z4028 u114 114),(R Z4028 u114 114)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4100 u114 114),Z7326,(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R (R Z5046 u114 114) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),Z5418,(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6020,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4620 u127 127),Z7787,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1049 u23 23),(R Z5122 u20 20),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2030,(R (R Z5505 u117 117) u127 127),Z2030,Z2030⟩,⟨(R u57 Z3034 57),Z6440,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,Z4804,Z440,Z440⟩,⟨Z1230,Z5208,Z1230,Z1230⟩,⟨(R u99 Z2224 99),(R Z5654 u100 100),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3446,Z6763,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z590 80),(R Z4906 u20 20),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1484,Z5322,Z1484,Z1484⟩,⟨Z2485,(R Z5782 u127 127),Z2485,Z2485⟩,⟨Z3716,Z7023,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4197,Z7552,(R u65 Z31 65)⟩,⟨Z907,(R Z5068 u20 20),Z907,Z907⟩,⟨(R Z1843 u35 35),Z5440,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R Z2850 u23 23),Z6108,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4720 u117 117) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u54 Z1092 54),(R Z5141 u20 20),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2059,(R Z5563 u109 109),Z2059,Z2059⟩,⟨Z3228,Z6520,Z3228,Z3228⟩⟩,⟨⟨Z479,Z4835,Z479,Z479⟩,⟨(R u121 Z1277 121),(R Z5231 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2257,(R Z5690 u100 100),Z2257,Z2257⟩,⟨Z3519,Z6850,Z3519,Z3519⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z4940 u100 100),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R Z1574 u23 23),(R Z5352 u100 100),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u54 Z2572 54),(R (R Z5806 u114 114) u127 127),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3760,Z7124,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4313,Z7619,(R u65 Z63 65)⟩,⟨Z950,(R Z5085 u20 20),Z950,Z950⟩,⟨(R u54 Z1927 54),(R Z5463 u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2897,Z6212,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z335 7),(R Z4759 u20 20),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R (R Z5161 u20 20) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z5608,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3328,Z6664,Z3328,Z3328⟩⟩,⟨⟨Z503,(R Z4862 u114 114),Z503,Z503⟩,⟨(R u28 Z1347 28),(R Z5269 u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2388 126),(R Z5719 u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3595,Z6878,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z716 7),(R Z4960 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z5375,Z1659,Z1659⟩,⟨(R u99 Z2647 99),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3822,Z7221,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4472 u100 100),Z7706,(R Z164 u20 20)⟩,⟨Z1009,(R (R Z5103 u20 20) u100 100),Z1009,Z1009⟩,⟨(R u7 Z1981 7),(R (R Z5482 u109 109) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z6292,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,Z4786,Z387,Z387⟩,⟨Z1209,(R (R Z5180 u20 20) u114 114),Z1209,Z1209⟩,⟨(R Z2183 u122 122),(R Z5629 u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3386,Z6723,Z3386,Z3386⟩⟩,⟨⟨Z550,(R Z4883 u114 114),Z550,Z550⟩,⟨(R u28 Z1395 28),(R Z5300 u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2417,(R Z5755 u114 114),Z2417,Z2417⟩,⟨Z3661,Z6900,Z3661,Z3661⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),Z5018,(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨Z1723,(R Z5394 u109 109),Z1723,Z1723⟩,⟨(R (R Z2692 u20 20) u60 60),(R Z5863 u117 117),(R (R Z2692 u20 20) u60 60),(R (R Z2692 u20 20) u60 60)⟩,⟨Z3880,Z7266,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4123 u20 20),Z7347,(R u1 Z13 1)⟩,⟨Z859,(R Z5055 u127 127),Z859,Z859⟩,⟨Z1829,(R Z5425 u114 114),Z1829,Z1829⟩,⟨Z2825,Z6040,Z2825,Z2825⟩⟩,⟨⟨Z268,(R (R Z4636 u109 109) u117 117),Z7812,Z268⟩,⟨(R Z1072 u117 117),(R (R Z5127 u20 20) u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2036,(R Z5515 u114 114),Z2036,Z2036⟩,⟨(R u121 Z3058 121),Z6460,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z456,Z4808,Z456,Z456⟩,⟨Z1234,Z5212,Z1234,Z1234⟩,⟨(R u99 Z2233 99),(R (R Z5662 u100 100) u127 127),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3458,Z6795,Z3458,Z3458⟩⟩,⟨⟨Z603,(R Z4912 u20 20),Z603,Z603⟩,⟨(R Z1496 u94 94),Z5330,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u80 Z2495 80),(R Z5789 u109 109),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3722,Z7037,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z35,Z4216,Z7580,Z35⟩,⟨(R Z914 u114 114),(R Z5073 u20 20),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1885,(R (R Z5446 u100 100) u109 109),Z1885,Z1885⟩,⟨(R (R Z2872 u117 117) u127 127),Z6128,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z308 7),Z4744,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1108,(R Z5148 u20 20),Z1108,Z1108⟩,⟨(R Z2078 u100 100),(R (R Z5576 u114 114) u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6572,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z483,(R Z4842 u100 100),Z483,Z483⟩,⟨(R u28 Z1290 28),(R Z5243 u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2272,(R (R (R Z5697 u100 100) u114 114) u127 127),Z2272,Z2272⟩,⟨Z3545,Z6859,Z3545,Z3545⟩⟩,⟨⟨Z657,(R Z4944 u109 109),Z657,Z657⟩,⟨Z1580,(R Z5358 u100 100),Z1580,Z1580⟩,⟨Z2613,(R (R Z5817 u109 109) u114 114),Z2613,Z2613⟩,⟨Z3780,Z7147,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4340 u109 109),Z7623,(R u65 Z67 65)⟩,⟨(R Z964 u67 67),(R (R Z5090 u20 20) u100 100),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1951,(R Z5467 u114 114),Z1951,Z1951⟩,⟨Z2923,Z6232,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z341 7),(R Z4763 u20 20),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5166 u20 20) u109 109) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,Z5612,Z2145,Z2145⟩,⟨Z3353,Z6680,Z3353,Z3353⟩⟩,⟨⟨Z518,(R Z4868 u109 109),Z518,Z518⟩,⟨Z1379,Z5274,Z1379,Z1379⟩,⟨(R u126 Z2394 126),(R (R Z5731 u109 109) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3609,Z6885,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z723 7),Z4972,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5381 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u99 Z2656 99),(R Z5840 u114 114),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3830,Z7227,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z4492 u100 100) u114 114),Z7720,(R Z188 u67 67)⟩,⟨(R Z1018 u92 92),(R (R Z5109 u20 20) u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1993 7),(R (R Z5487 u109 109) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2959 121),Z6368,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4790,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1215,(R (R Z5187 u20 20) u117 117),Z1215,Z1215⟩,⟨(R Z2188 u122 122),Z5635,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3413,Z6739,Z3413,Z3413⟩⟩,⟨⟨(R u28 Z560 28),(R Z4888 u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 (R Z1415 u20 20) 28),(R Z5307 u117 117),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2427,(R (R Z5762 u109 109) u114 114),Z2427,Z2427⟩,⟨Z3668,Z6909,Z3668,Z3668⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R Z5023 u114 114),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨Z1735,(R Z5399 u117 117),Z1735,Z1735⟩,⟨(R u124 Z2710 124),Z5956,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3884,Z7271,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4160 u20 20) u109 109),Z7384,(R u1 Z18 1)⟩,⟨(R Z885 u20 20),(R Z5060 u20 20),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1833,Z5432,Z1833,Z1833⟩,⟨Z2830,Z6060,Z2830,Z2830⟩⟩,⟨⟨Z289,(R Z4672 u127 127),Z7837,Z289⟩,⟨Z1076,(R (R Z5131 u20 20) u100 100),Z1076,Z1076⟩,⟨Z2047,(R (R Z5524 u100 100) u109 109),Z2047,Z2047⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),Z6480,(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩⟩,⟨⟨Z462,(R Z4818 u109 109),Z462,Z462⟩,⟨(R u57 Z1253 57),(R Z5216 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2243,(R Z5669 u100 100),Z2243,Z2243⟩,⟨Z3495,Z6813,Z3495,Z3495⟩⟩,⟨⟨Z615,(R Z4916 u20 20),Z615,Z615⟩,⟨Z1554,Z5343,Z1554,Z1554⟩,⟨(R u57 Z2518 57),(R Z5793 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3739,Z7049,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4228,Z7601,(R u1 Z39 1)⟩,⟨Z932,(R Z5077 u20 20),Z932,Z932⟩,⟨Z1895,Z5454,Z1895,Z1895⟩,⟨(R Z2876 u127 127),Z6160,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4750 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5152 u20 20),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2082 u100 100),(R Z5585 u127 127),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3319,Z6592,Z3319,Z3319⟩⟩,⟨⟨Z487,(R (R Z4848 u100 100) u127 127),Z487,Z487⟩,⟨Z1322,(R Z5253 u100 100),Z1322,Z1322⟩,⟨(R u124 Z2280 124),(R (R Z5702 u100 100) u117 117),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3564,Z6869,Z3564,Z3564⟩⟩,⟨⟨(R u80 Z680 80),(R Z4948 u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5364,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R Z2637 u35 35),(R (R Z5823 u109 109) u114 114),(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3789,Z7167,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4392 u109 109),Z7661,(R u65 Z71 65)⟩,⟨(R Z969 u67 67),(R (R Z5094 u20 20) u109 109),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1965,(R Z5472 u127 127),Z1965,Z1965⟩,⟨(R Z2929 u128 128),Z6252,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4768,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,(R (R (R Z5171 u20 20) u109 109) u127 127),Z1197,Z1197⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5617 u109 109),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3372,Z6700,Z3372,Z3372⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z4873,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1386,Z5280,Z1386,Z1386⟩,⟨Z2404,(R (R Z5739 u114 114) u117 117),Z2404,Z2404⟩,⟨Z3613,Z6890,Z3613,Z3613⟩⟩,⟨⟨(R u80 Z797 80),(R Z4995 u100 100),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5385,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2666,(R (R Z5849 u117 117) u127 127),Z2666,Z2666⟩,⟨Z3839,Z7242,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z4541,Z7770,(R (R Z192 u67 67) u100 100)⟩,⟨(R Z1022 u92 92),(R (R Z5114 u20 20) u127 127),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2012 71),(R Z5493 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),Z6400,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4794,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1221,(R Z5196 u100 100),Z1221,Z1221⟩,⟨Z2212,(R Z5640 u114 114),Z2212,Z2212⟩,⟨Z3422,Z6744,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z4893 u114 114) u127 127),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u60 60),Z5314,(R (R u28 (R Z1420 u20 20) 28) u60 60),(R (R u28 (R Z1420 u20 20) 28) u60 60)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5768 u114 114),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3691,Z6953,Z3691,Z3691⟩⟩,⟨⟨(R u1 Z823 1),(R Z5031 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1760 u100 100),(R (R Z5404 u114 114) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2735,Z5976,Z2735,Z2735⟩,⟨Z3996,Z7283,Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4175 u20 20) u117 117),Z7516,(R u65 Z23 65)⟩,⟨Z892,(R Z5064 u20 20),Z892,Z892⟩,⟨Z1837,Z5436,Z1837,Z1837⟩,⟨Z2839,Z6092,Z2839,Z2839⟩⟩,⟨⟨Z295,(R (R Z4692 u114 114) u127 127),Z7850,Z295⟩,⟨Z1082,(R (R Z5135 u20 20) u100 100),Z1082,Z1082⟩,⟨Z2054,(R Z5553 u114 114),Z2054,Z2054⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z6500,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z470,(R Z4830 u109 109),Z470,Z470⟩,⟨(R u121 Z1270 121),Z5222,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2249,(R (R Z5679 u100 100) u127 127),Z2249,Z2249⟩,⟨Z3503,Z6823,Z3503,Z3503⟩⟩,⟨⟨Z623,(R Z4931 u114 114),Z623,Z623⟩,⟨Z1560,Z5347,Z1560,Z1560⟩,⟨(R u121 Z2548 121),Z5799,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,Z7101,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4252 u127 127),Z7606,(R u1 Z43 1)⟩,⟨(R Z943 u23 23),(R Z5081 u20 20),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5458 u114 114),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2884,Z6184,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z326 71),(R Z4754 u20 20),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R (R Z5157 u20 20) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R (R Z5594 u100 100) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3323,Z6620,Z3323,Z3323⟩⟩,⟨⟨Z491,(R Z4855 u117 117),Z491,Z491⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5263,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2310,Z5712,Z2310,Z2310⟩,⟨Z3585,Z6874,Z3585,Z3585⟩⟩,⟨⟨(R u80 Z691 80),(R Z4954 u100 100),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1606,(R Z5369 u117 117),Z1606,Z1606⟩,⟨(R u99 Z2642 99),(R (R Z5828 u109 109) u117 117),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3799,Z7185,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z141,(R Z4408 u117 117),Z7676,Z141⟩,⟨Z1002,(R (R Z5098 u20 20) u117 117),Z1002,Z1002⟩,⟨(R Z1974 u118 118),Z5476,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2945 57),Z6276,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4778 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1204 u20 20) u23 23),(R Z5175 u20 20),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨Z2173,(R Z5625 u109 109),Z2173,Z2173⟩,⟨Z3378,Z6713,Z3378,Z3378⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z4878 u109 109),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1390 u92 92),(R Z5294 u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2411,Z5744,Z2411,Z2411⟩,⟨Z3635,Z6896,Z3635,Z3635⟩⟩,⟨⟨(R u80 Z801 80),(R Z5013 u109 109),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1714,(R Z5390 u109 109),Z1714,Z1714⟩,⟨(R (R Z2688 u20 20) u60 60),(R (R Z5856 u114 114) u127 127),(R (R Z2688 u20 20) u60 60),(R (R Z2688 u20 20) u60 60)⟩,⟨Z3861,Z7261,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4592 u109 109),Z7783,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1044 u23 23),(R Z5118 u20 20),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u71 Z2019 71),(R (R Z5498 u114 114) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),Z6420,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4799,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1225,(R Z5202 u114 114),Z1225,Z1225⟩,⟨Z2219,(R Z5646 u127 127),Z2219,Z2219⟩,⟨Z3428,Z6758,Z3428,Z3428⟩⟩,⟨⟨(R u80 Z579 80),(R (R Z4900 u117 117) u127 127),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5318,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5776 u114 114),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3710,Z6986,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z843 65),(R Z5041 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1803 99),Z5409,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z5996,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨(R Z4048 u127 127),Z7291,(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41278 ok41278)
