import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s41653 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539285) (lf 909801896486158344) (lf 155653)) (node (lf 6644097059) (lf 1026943867054456843) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768226848774) (lf 8855464075059188760628) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121098313) (lf 9150621011627589025888) (lf 8121098313) (lf 8121098313))) (node (node (lf 10268844169) (lf 1008889888475185176) (lf 7453367393773962166294) (lf 10268844169)) (node (lf 129204227498147) (lf 7379517368183718068248) (lf 129204227498147) (lf 129204227498147)) (node (lf 1843401) (lf 1026920779055136822) (lf 1843401) (lf 1843401)) (node (lf 974947) (lf 1130507969470382092) (lf 974947) (lf 974947))) (node (node (lf 1450129) (lf 98965375664180) (lf 8781559997477323096102) (lf 1450129)) (node (lf 16174686383) (lf 8633886968994110799916) (lf 16174686383) (lf 16174686383)) (node (lf 66526426865689) (lf 1008916274136907848) (lf 66526426865689) (lf 66526426865689)) (node (lf 1720444884563640414) (lf 1130507971080994852) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 88520954929301) (lf 1035937872303685639) (lf 1071978764487606342) (lf 88520954929301)) (node (lf 1548461) (lf 8855491092258906521644) (lf 1548461) (lf 1548461)) (node (lf 53332690018337) (lf 1080989262411497556) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277089) (lf 138004682096710) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335431) (lf 3506533) (lf 7010528436916257636364) (lf 1335431)) (node (lf 11611185315) (lf 1117018059967332359) (lf 11611185315) (lf 11611185315)) (node (lf 14564270217) (lf 8043645207327418089526) (lf 14564270217) (lf 14564270217)) (node (lf 9224444023324234498250) (lf 1080989263351119972) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 9887652990688889487364) (lf 810742494416699403) (lf 122056126218266) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 8043681219631762702360) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 8855337980866691924032) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 134700107087892) (lf 2056403) (lf 2056403))) (node (node (lf 1220629) (lf 1026920779659116598) (lf 8781505956480817807402) (lf 1220629)) (node (lf 450611) (lf 8265006130714777223212) (lf 450611) (lf 450611)) (node (lf 136904298930329) (lf 8412697192288196706376) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227907) (lf 1130500274902138922) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 119856096297044) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 7896071253637961613364) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181459523) (lf 8634058128869695373398) (lf 7181459523) (lf 7181459523)) (node (lf 3391789) (lf 5682272789415183171592) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3424627) (lf 87970862596116) (lf 4630618117)) (node (lf 56628540203047) (lf 126452897923174) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 900819989488533558) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929895) (lf 1130488177992351752) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647179) (lf 1080958476085460999) (lf 118757993938976) (lf 647179)) (node (lf 3154468903) (lf 8265105198911463276568) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 8634040102376557953088) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800631) (lf 1130514567211335702) (lf 8523800631) (lf 8523800631))) (node (node (lf 30238247673875) (lf 105562445086784) (lf 111063425695806) (lf 30238247673875)) (node (lf 1098977826827436180) (lf 981879282807242796) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232909840411) (lf 8634112164368642523208) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 1130514568956166192) (lf 3326217) (lf 3326217))) (node (node (lf 103364831690892) (lf 981902375571374166) (lf 103364831690892) (lf 103364831690892)) (node (lf 9445602264933595480224) (lf 900818889976905780) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 125909316706469) (lf 9150621006130030886998) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424567) (lf 7969714090555602108424) (lf 3424567) (lf 3424567)))) (node (node (node (lf 73735) (lf 3473791) (lf 7453205264187376533526) (lf 73735)) (node (lf 11812520100) (lf 774702704428941336) (lf 11812520100) (lf 11812520100)) (node (lf 7449731147) (lf 8412697182392592056374) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 1130514566271811592) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187857) (lf 981883680853491723) (lf 93469628776486) (lf 1187857)) (node (lf 8781505959783715651750) (lf 8486529178191163850776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777753) (lf 8486529200181396406336) (lf 1777753) (lf 1777753)) (node (lf 1153058410315284696) (lf 1130534358689366042) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 7896026202252887867526) (lf 1116998268757737479) (lf 122060286967896) (lf 7896026202252887867526)) (node (lf 1107989974220161174) (lf 981879285223211052) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 69825364451415) (lf 117656200593492) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162391) (lf 16846274670) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293657) (lf 1026940568519524359) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953868501719538221060) (lf 963869284760207412) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805726941351) (lf 8855473103149164445786) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342661) (lf 8781415865796572561416) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286731) (lf 3490135) (lf 7969903241739952013320) (lf 286731)) (node (lf 15235063971) (lf 1053965467436007520) (lf 15235063971) (lf 15235063971)) (node (lf 4899528773) (lf 8855473082258443518004) (lf 4899528773) (lf 4899528773)) (node (lf 61030076801067) (lf 1053965466563592288) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1138699) (lf 1026904287253135384) (lf 8191264178321450680342) (lf 1138699)) (node (lf 1053937981860438154) (lf 8855256894083166552088) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1843345) (lf 9150639002936354357302) (lf 1843345) (lf 1843345)) (node (lf 679987) (lf 1103500665357533196) (lf 679987) (lf 679987))) (node (node (lf 5570207763) (lf 900819990092513334) (lf 7010555475006696325162) (lf 5570207763)) (node (lf 16174686381) (lf 7379517379178834346028) (lf 16174686381) (lf 16174686381)) (node (lf 66526426767385) (lf 1080973869248577608) (lf 66526426767385) (lf 66526426767385)) (node (lf 14093884494345342271550) (lf 1130496976098770982) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 119307817394327) (lf 1080973869248479239) (lf 119307817394327) (lf 119307817394327)) (node (lf 35738356211743) (lf 1116987274044571692) (lf 35738356211743) (lf 35738356211743)) (node (lf 17248821471) (lf 1080990361923141716) (lf 17248821471) (lf 17248821471)) (node (lf 3211559) (lf 1130534361910591562) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3359083) (lf 7010555458514021908492) (lf 1597579)) (node (lf 125906229436579) (lf 125353386295396) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979607107) (lf 8633941017687197483062) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224444022773874507946) (lf 1053968765098475622) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1187981) (lf 900814488306286599) (lf 1071941381092065306) (lf 1187981)) (node (lf 130304007577765) (lf 8633977029991542095896) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 981890277923520576) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 1130534358286712852) (lf 1728691) (lf 1728691))) (node (node (lf 46732801122309) (lf 1053942377691824182) (lf 8191327239711350259754) (lf 46732801122309)) (node (lf 12148170899) (lf 864785694911365164) (lf 12148170899) (lf 12148170899)) (node (lf 1117015867454570648) (lf 981894678385999944) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3293443) (lf 1103489672254357546) (lf 3293443) (lf 3293443))) (node (node (lf 119857170497674) (lf 125351037141003) (lf 119857170497674) (lf 119857170497674)) (node (lf 1441187619047604256) (lf 8633941016587685855284) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789635) (lf 8412724221582542372950) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 7231799291609604079624) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 104463537258516) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 1117021358502264843) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1941707) (lf 1035927976699134006) (lf 1941707) (lf 1941707)) (node (lf 61030076833839) (lf 1103473177297993736) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647215) (lf 1116987273641295883) (lf 91270471270436) (lf 647215)) (node (lf 7449468967) (lf 9150548914451132366872) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 8265123235300205346880) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 1130491477735243802) (lf 16712130791) (lf 16712130791))) (node (node (lf 47832447049751) (lf 981890281211904064) (lf 13153910852) (lf 47832447049751)) (node (lf 34638307581975) (lf 1053936877918912556) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126021967331868874) (lf 8855491107652069310536) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260685) (lf 16443228222) (lf 3260685) (lf 3260685))) (node (node (lf 2214846487) (lf 1026938371845161046) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 1035926877187506228) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 1117010363788755030) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440955) (lf 7010510420318724866056) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122439) (lf 774702708119928856) (lf 91269531746326) (lf 1122439)) (node (lf 11812503688) (lf 8486276976612030644248) (lf 11812503688) (lf 11812503688)) (node (lf 1695947) (lf 9150566945342316298294) (lf 1695947) (lf 1695947)) (node (lf 1080995317913600174) (lf 1103512759717183496) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 2214731785) (lf 1026919677798285319) (lf 8781442903887011250214) (lf 2214731785)) (node (lf 62126769446959) (lf 8855473066865280729112) (lf 62126769446959) (lf 62126769446959)) (node (lf 48934106603545) (lf 8634112159970596012096) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056411) (lf 1130500274231050272) (lf 2056411) (lf 2056411))) (node (node (lf 18143619768341) (lf 105562176995392) (lf 8781532989073698357310) (lf 18143619768341)) (node (lf 4228210715) (lf 8855446056262632734764) (lf 4228210715) (lf 4228210715)) (node (lf 105784551419033653416149022) (lf 1053962166686400596) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293463) (lf 1130525565012131902) (lf 3293463) (lf 3293463))) (node (node (lf 12953329817) (lf 1035947767908483083) (lf 12953329817) (lf 12953329817)) (node (lf 125907571876035) (lf 8634058110177997701172) (lf 125907571876035) (lf 125907571876035)) (node (lf 135255434215590) (lf 9150639022727563657306) (lf 135255434215590) (lf 135255434215590)) (node (lf 3260743) (lf 107761266884616) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211615) (lf 8781343810401557757964) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 1117015862219309152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528713) (lf 9150639001836842729524) (lf 4899528713) (lf 4899528713)) (node (lf 1630363545428901930) (lf 8634112179761805312100) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 614411) (lf 1053925885017407512) (lf 7010510430214329516058) (lf 614411)) (node (lf 26941055131685) (lf 864774696976515096) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069697294480) (lf 1116992771602710582) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2007267) (lf 1130491477332590612) (lf 2007267) (lf 2007267))) (node (node (lf 12013707411) (lf 100064886947894) (lf 111062083518506) (lf 12013707411)) (node (lf 12953460881) (lf 8412535047308448284716) (lf 12953460881) (lf 12953460881)) (node (lf 123709622509769) (lf 8265105225299742343240) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248952545) (lf 1130507971215212582) (lf 17248952545) (lf 17248952545))) (node (node (lf 119307280490633) (lf 1117002667811340360) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523341855) (lf 8043600170231632674868) (lf 8523341855) (lf 8523341855)) (node (lf 17248821409) (lf 1117021358502264916) (lf 17248821409) (lf 17248821409)) (node (lf 3326247) (lf 5903588682303826657288) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 111060070252556) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 1053968765970890854) (lf 12148056197) (lf 12148056197)) (node (lf 13893198019) (lf 7896107283534492270646) (lf 13893198019) (lf 13893198019)) (node (lf 15906726061) (lf 9150666053121420951658) (lf 15906726061) (lf 15906726061))) (node (node (lf 11610988677) (lf 981879282806915079) (lf 90170691190816) (lf 11610988677)) (node (lf 8707709976289488486540) (lf 963853888913047576) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933397) (lf 1053947873035190336) (lf 5704933397) (lf 5704933397)) (node (lf 2007221) (lf 1130494776001740822) (lf 2007221) (lf 2007221))) (node (node (lf 99516071190675) (lf 1116992771199516683) (lf 122057602613296) (lf 99516071190675)) (node (lf 1482805) (lf 8265042159511796252716) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 8855446071655795523656) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 1130514568553513002) (lf 3514795) (lf 3514795))) (node (node (lf 10403094669) (lf 128649974677515) (lf 10403094669) (lf 10403094669)) (node (lf 106115691323553) (lf 7896107282434980642868) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 9150593984532266614870) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 6125012661583527231496) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 118757188632596) (lf 10000375941)) (node (lf 15503581351) (lf 1117024657037197323) (lf 15503581351) (lf 15503581351)) (node (lf 1941701) (lf 100064014532662) (lf 1941701) (lf 1941701)) (node (lf 69826438291503) (lf 1130500272620437512) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433745) (lf 864790088797028363) (lf 8781415881189735350308) (lf 1433745)) (node (lf 12819243183) (lf 8855419023669752184856) (lf 12819243183) (lf 12819243183)) (node (lf 122610110881943) (lf 9150566950839874437184) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781943) (lf 1130500273828397082) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546408279848181766) (lf 1026926277485690944) (lf 130855037943876) (lf 84023517546408279848181766)) (node (lf 11437512780695877238806) (lf 8043744281021662281772) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956382669815962) (lf 1080973870188331080) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 2056262) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 1035945568885194763) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 98964502904884) (lf 13624713411) (lf 13624713411)) (node (lf 7449927779) (lf 8855446081551400173658) (lf 7449927779) (lf 7449927779)) (node (lf 3375425) (lf 7969741112153366380552) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133852209157) (lf 864774695634010123) (lf 7010555464011580047382) (lf 40133852209157)) (node (lf 58826892337187) (lf 810731501447970840) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040714443) (lf 8634085132875273601078) (lf 16040714443) (lf 16040714443)) (node (lf 7584210993) (lf 1130488178260787212) (lf 7584210993) (lf 7584210993))) (node (node (lf 10805715085) (lf 1053941278180196404) (lf 111061815083046) (lf 10805715085)) (node (lf 62126769446929) (lf 9150666008041444212760) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526426882121) (lf 8855491103254022799424) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105589) (lf 137999447277600) (lf 2105589) (lf 2105589))) (node (node (lf 48930482233367) (lf 963880277192015879) (lf 7969903271426765963326) (lf 48930482233367)) (node (lf 172627486654490) (lf 8634103141776224976940) (lf 172627486654490) (lf 172627486654490)) (node (lf 1008928926708973774) (lf 1026943867054456916) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195163) (lf 1103500669115629636) (lf 3195163) (lf 3195163))) (node (node (lf 15101075617) (lf 1080983766396960858) (lf 15101075617) (lf 15101075617)) (node (lf 125907571875973) (lf 8412724202890844700724) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121016421) (lf 1117012562812010586) (lf 8121016421) (lf 8121016421)) (node (lf 3195211) (lf 122054918258696) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 7969732107153134878732) (lf 1335429)) (node (lf 55528894341157) (lf 1035953265466703883) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286921) (lf 1116991672091082804) (lf 5973286921) (lf 5973286921)) (node (lf 131407546245291) (lf 8855491123045232099428) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1663115) (lf 1116976279532273688) (lf 104463939911706) (lf 1663115)) (node (lf 1351106279510458404) (lf 9150449835259330035736) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5704933443) (lf 8265042170506912530496) (lf 5704933443) (lf 5704933443)) (node (lf 2023651) (lf 1130500273425743892) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 1008906381149601846) (lf 7231979454286396899370) (lf 14161207443)) (node (lf 8855301943827497320592) (lf 819749698637578284) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311441666201) (lf 8855401035659521736776) (lf 119311441666201) (lf 119311441666201)) (node (lf 3162371) (lf 1130522264866586662) (lf 3162371) (lf 3162371))) (node (node (lf 972865490711134356) (lf 117656804573268) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12886466734) (lf 8855256909476329340980) (lf 12886466734) (lf 12886466734)) (node (lf 7181475939) (lf 136347898544212) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 81372987424776) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 8191327223218675843084) (lf 2483101701)) (node (lf 125906229436549) (lf 1080990363735162982) (lf 125906229436549) (lf 125906229436549)) (node (lf 15772246211) (lf 8486403093894271664182) (lf 15772246211) (lf 15772246211)) (node (lf 1941733) (lf 1103458883646619656) (lf 1941733) (lf 1941733))) (node (node (lf 253969) (lf 1026915282369413164) (lf 104464342564896) (lf 253969)) (node (lf 3288719403) (lf 1053925882802634776) (lf 3288719403) (lf 3288719403)) (node (lf 5704818709) (lf 8043744292016778559552) (lf 5704818709) (lf 5704818709)) (node (lf 8121147479) (lf 16845553686) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516071190661) (lf 900825487650652224) (lf 8191210149419573297200) (lf 99516071190661)) (node (lf 169328347742228) (lf 8855337969871575646252) (lf 169328347742228) (lf 169328347742228)) (node (lf 6107586635) (lf 8634103157169387765832) (lf 6107586635) (lf 6107586635)) (node (lf 3211529) (lf 16443113520) (lf 3211529) (lf 3211529))) (node (node (lf 12684894349) (lf 136348502523988) (lf 12684894349) (lf 12684894349)) (node (lf 141300197630113) (lf 8486403092794760036404) (lf 141300197630113) (lf 141300197630113)) (node (lf 1876069) (lf 8855464093750886432854) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 7231817306008113594376) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 972858889278636052) (lf 13221666949)) (node (lf 11208532105) (lf 136348502573176) (lf 11208532105) (lf 11208532105)) (node (lf 129755929673868) (lf 8855401025763917086774) (lf 129755929673868) (lf 129755929673868)) (node (lf 132507192090799) (lf 1130507969201946632) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433735) (lf 98961684070411) (lf 104464611000356) (lf 1433735)) (node (lf 16040452267) (lf 8486511163792654336024) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571222) (lf 8634085138372831739968) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147481) (lf 137999044624410) (lf 8121147481) (lf 8121147481))) (node (node (lf 118209782161559) (lf 1053947874981527616) (lf 15972810822) (lf 118209782161559)) (node (lf 135802505322663) (lf 8265123224305089069100) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 1026938369496236116) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 16846094424) (lf 3178773) (lf 3178773))) (node (node (lf 6375858207) (lf 1117010364661170262) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 8486466143189543338036) (lf 15235375299) (lf 15235375299)) (node (lf 6912794663) (lf 8855464095949909688410) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 7010528434717234380808) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143286557491204) (lf 83571944095768) (lf 111060741341206) (lf 9740205143286557491204)) (node (lf 7181000739) (lf 8633886957998994522136) (lf 7181000739) (lf 7181000739)) (node (lf 1974479) (lf 8486529194683838267446) (lf 1974479) (lf 1974479)) (node (lf 16175194289) (lf 1130496974353940492) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879456905) (lf 1116991671687872523) (lf 7969849215037097885734) (lf 11879456905)) (node (lf 11879702701) (lf 810742496564248620) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769429) (lf 1080969472141819968) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007229) (lf 1130494776941264932) (lf 2007229) (lf 2007229))) (node (node (lf 48929945329673) (lf 981894678989979720) (lf 8781650082664010203198) (lf 48929945329673)) (node (lf 12953559213) (lf 8634112148975479734316) (lf 12953559213) (lf 12953559213)) (node (lf 122610177982670) (lf 1117015860944044116) (lf 122610177982670) (lf 122610177982670)) (node (lf 3326235) (lf 134704670638150) (lf 3326235) (lf 3326235))) (node (node (lf 1335331) (lf 119855828156506) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 9150593965840568942644) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121016393) (lf 9150612004428334268512) (lf 8121016393) (lf 8121016393)) (node (lf 3342667) (lf 7969849198544423469064) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 972852292208869384) (lf 286725)) (node (lf 11208532131) (lf 1026943869671735392) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 9150611980239078457396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621357445350457416) (lf 1035951068054077536) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 13490069641) (lf 1026904284635267079) (lf 909809593067552790) (lf 13490069641)) (node (lf 129204361715875) (lf 8043600154838469885976) (lf 129204361715875) (lf 129204361715875)) (node (lf 1974473) (lf 8855473083357955145782) (lf 1974473) (lf 1974473)) (node (lf 974899) (lf 134699570216972) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 864791193073483830) (lf 8191327237512327004198) (lf 1204243)) (node (lf 132504104607919) (lf 9150395803058917769260) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769417) (lf 1026930672914825288) (lf 66526963769417) (lf 66526963769417)) (node (lf 1720444884563640382) (lf 1103489671851704356) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84122774184073) (lf 1035937874518523976) (lf 8191327257303536304202) (lf 84122774184073)) (node (lf 1564735) (lf 9150638997438796218412) (lf 1564735) (lf 1564735)) (node (lf 6510288929) (lf 1117018059967332436) (lf 6510288929) (lf 6510288929)) (node (lf 3178789) (lf 1130522267282505802) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597575) (lf 3539301) (lf 7969759128750899150860) (lf 1597575)) (node (lf 12148056227) (lf 1117018060974129252) (lf 12148056227) (lf 12148056227)) (node (lf 118760746287240) (lf 8265006136212335362102) (lf 118760746287240) (lf 118760746287240)) (node (lf 9224444023324234498218) (lf 1117018060370149476) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1206988890464952330) (lf 810742500255236140) (lf 855768596293861402) (lf 1206988890464952330)) (node (lf 97318390292621) (lf 8265042148516679974936) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 9150485886046581620800) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 137998641971220) (lf 2056371) (lf 2056371))) (node (node (lf 29138736029715) (lf 1026920777309929483) (lf 8781532978078582079530) (lf 29138736029715)) (node (lf 417811) (lf 8633941012189639344172) (lf 417811) (lf 417811)) (node (lf 136903761928345) (lf 8486484168583169130568) (lf 136903761928345) (lf 136903761928345)) (node (lf 3252619) (lf 16443064362) (lf 3252619) (lf 3252619))) (node (node (lf 6107160603) (lf 123154362794068) (lf 6107160603) (lf 6107160603)) (node (lf 175926223028272) (lf 8265006135112823734324) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181459491) (lf 8855419057754612645974) (lf 7181459491) (lf 7181459491)) (node (lf 3440941) (lf 6272568599774962565128) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483200005) (lf 3539315) (lf 7969714097152671875092) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 126452293746699) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314768067) (lf 981884780365381686) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574827) (lf 1130491476527284232) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 385031) (lf 1080958476085461003) (lf 122056528871456) (lf 385031)) (node (lf 4228243499) (lf 8412679151501408124952) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 8855401031261475225664) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 1130522263792844822) (lf 7986798679) (lf 7986798679))) (node (node (lf 30238650343447) (lf 963875882433953856) (lf 118760007204926) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 1008900880974118956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245066907) (lf 8855473093253559795784) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 1130522265537675312) (lf 3178765) (lf 3178765))) (node (node (lf 103364428988556) (lf 1008923973335646294) (lf 103364428988556) (lf 103364428988556)) (node (lf 1153027620231053472) (lf 981883680853753908) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 130307497435301) (lf 1035945570495938646) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522871) (lf 90169080578056) (lf 3522871) (lf 3522871)))) (node (node (node (lf 188423) (lf 3506559) (lf 7969714098252183502870) (lf 188423)) (node (lf 96768164659336) (lf 7895981166252251250712) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989319) (lf 8486484158687564480566) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317913796814) (lf 1103500665089097736) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1140957193) (lf 981883684142137396) (lf 765703200816054310) (lf 1140957193)) (node (lf 1450033) (lf 8855464059666025971736) (lf 1450033) (lf 1450033)) (node (lf 53332287348821) (lf 8855464081656258527296) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905708437720) (lf 1130493677161185312) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 963870386017198214) (lf 1116998269764829248) (lf 130856380121176) (lf 963870386017198214)) (node (lf 1107986125593821334) (lf 8412724198492798189612) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825364451407) (lf 1008926169741606996) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211543) (lf 138001460543550) (lf 3211543) (lf 3211543))) (node (node (lf 10625612834976808763408) (lf 1026940568519524363) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 11953940559313576148996) (lf 8265123228703135580212) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135255904018658) (lf 9150621008329054142554) (lf 135255904018658) (lf 135255904018658)) (node (lf 3162439) (lf 96766150443016) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3178841) (lf 8191264170624869285896) (lf 286739)) (node (lf 11476983971) (lf 1080987064931844192) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 9150620987438333214772) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 9150666047623862812768) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 106507) (lf 1035911486239457304) (lf 8781650060673777647638) (lf 106507)) (node (lf 1053936882281627786) (lf 9150404799263056248856) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1974417) (lf 1053942376819408950) (lf 1974417) (lf 1974417)) (node (lf 1666396739890462770) (lf 1130525561656688652) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1812127763) (lf 900819990360948790) (lf 7969786166841337839658) (lf 1812127763)) (node (lf 106114751766673) (lf 819749695819005996) (lf 106114751766673) (lf 106114751766673)) (node (lf 103972048137830297584173128) (lf 1117002666804412488) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 17249018097) (lf 1130500274633703462) (lf 17249018097) (lf 17249018097))) (node (node (lf 119307280507017) (lf 1080973870792310856) (lf 119307280507017) (lf 119307280507017)) (node (lf 69823350956087) (lf 7084369478396991160372) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321377) (lf 1117019159478976596) (lf 15101321377) (lf 15101321377)) (node (lf 3227943) (lf 1130525566756962392) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3391851) (lf 7969786150348663422988) (lf 1335443)) (node (lf 12148121765) (lf 125352782102539) (lf 12148121765) (lf 12148121765)) (node (lf 12175256455500754599946) (lf 8855301946572114755638) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177963) (lf 9150666050922397696102) (lf 16175177963) (lf 16175177963))) (node (node (lf 11611021453) (lf 900814492534374444) (lf 8781559990880253329434) (lf 11611021453)) (node (lf 6936768500368374268044) (lf 8855337958876459368472) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 981902380672499858) (lf 1008911876090396736) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056518695862450) (lf 1130488178931875862) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182836929063844724740) (lf 1080963975187660854) (lf 104465416306736) (lf 10182836929063844724740)) (node (lf 12282388643) (lf 900814489111822380) (lf 12282388643) (lf 12282388643)) (node (lf 1117012018962432152) (lf 8412724213885960978504) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3318163) (lf 1130511270018580522) (lf 3318163) (lf 3318163))) (node (node (lf 10805797013) (lf 125353654517844) (lf 10805797013) (lf 10805797013)) (node (lf 175926222913568) (lf 8855301945472603127860) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789603) (lf 8486511197877514797142) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 7453160220494521352200) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 107762072190996) (lf 10000343173)) (node (lf 12282290339) (lf 1117021359777448042) (lf 12282290339) (lf 12282290339)) (node (lf 1663117) (lf 1053942375477051446) (lf 1663117) (lf 1663117)) (node (lf 69826438324303) (lf 1130494775062216712) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81605370723245044590002182) (lf 1116987274916986924) (lf 93469494558756) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 8265123213309972791320) (lf 7449600047) (lf 7449600047)) (node (lf 103367511405016791359471638) (lf 8412697187890150195264) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130775) (lf 1130493676758532122) (lf 16712130775) (lf 16712130775))) (node (node (lf 84022336846697872777953286) (lf 1008911878707740736) (lf 111063828348996) (lf 84022336846697872777953286)) (node (lf 11437260579116744491030) (lf 1080958476085788716) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1126021967331868826) (lf 9150639012831959007304) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293453) (lf 16845881406) (lf 3293453) (lf 3293453))) (node (node (lf 4228128799) (lf 1026938369496236043) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 1053941275965423668) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 8412724223781565628506) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473723) (lf 7231871349203642138632) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1237127) (lf 810731504870522904) (lf 93468555034646) (lf 1237127)) (node (lf 1400875) (lf 8855211858086892765208) (lf 1400875) (lf 1400875)) (node (lf 1827023) (lf 981884782781349942) (lf 1827023) (lf 1827023)) (node (lf 1080995317645164718) (lf 1130534357481406472) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288473609) (lf 1026919677798285323) (lf 104464745218086) (lf 3288473609)) (node (lf 35737416605713) (lf 9150620972045170425880) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287348809) (lf 8855473088855513284672) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105595) (lf 16442982432) (lf 2105595) (lf 2105595))) (node (node (lf 13745439023113) (lf 105562445430848) (lf 972881979022819390) (lf 13745439023113)) (node (lf 3422904347) (lf 9150593961442522431532) (lf 3422904347) (lf 3422904347)) (node (lf 123710025195735) (lf 1080983764853276756) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326231) (lf 1103512763341062206) (lf 3326231) (lf 3326231))) (node (node (lf 15100813465) (lf 1035947770391609434) (lf 15100813465) (lf 15100813465)) (node (lf 15369543875) (lf 8855419039062914973748) (lf 15369543875) (lf 15369543875)) (node (lf 135255904018598) (lf 1053962168028708954) (lf 135255904018598) (lf 135255904018598)) (node (lf 3293511) (lf 9127378952) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3244383) (lf 7453205258689818394636) (lf 1106053)) (node (lf 1351717) (lf 123154363039840) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 1053941277307781172) (lf 5973286981) (lf 5973286981)) (node (lf 1630361895557480490) (lf 8855473108646722584676) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1155211) (lf 1080947482513244184) (lf 7010528444612839030810) (lf 1155211)) (node (lf 26941055131661) (lf 7896071238244798824472) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 900825484228100160) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 1130493676355878932) (lf 2007251) (lf 2007251))) (node (node (lf 14161191059) (lf 963870384875814966) (lf 118758665027626) (lf 14161191059)) (node (lf 16174817457) (lf 8633895976193365557292) (lf 16174817457) (lf 16174817457)) (node (lf 136904298930391) (lf 8412679177889687191624) (lf 136904298930391) (lf 136904298930391)) (node (lf 17248952513) (lf 134701315047462) (lf 17248952513) (lf 17248952513))) (node (node (lf 119307817394313) (lf 1117002668079775816) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115691372719) (lf 8264961099116549947444) (lf 106115691372719) (lf 106115691372719)) (node (lf 1153045214564909216) (lf 128651317035092) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162411) (lf 76974940848136) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3285391) (lf 118756651761676) (lf 1089541)) (node (lf 15369412773) (lf 1080990361923141639) (lf 15369412773) (lf 15369412773)) (node (lf 14698537163) (lf 8043681236124437119030) (lf 14698537163) (lf 14698537163)) (node (lf 16175177957) (lf 1080992561886003306) (lf 16175177957) (lf 16175177957))) (node (node (lf 1417357) (lf 981879286095626284) (lf 7453223284083444187168) (lf 1417357)) (node (lf 8707709974640019669132) (lf 1008889885857841176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973385285) (lf 1080969471202066496) (lf 5973385285) (lf 5973385285)) (node (lf 2023543) (lf 1130496975025029142) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 1116992772475125814) (lf 130853695766576) (lf 12147925139)) (node (lf 169328347856932) (lf 8412616112101741101100) (lf 169328347856932) (lf 169328347856932)) (node (lf 6376087635) (lf 9150593976835685220424) (lf 6376087635) (lf 6376087635)) (node (lf 3547567) (lf 1130522265135022122) (lf 3547567) (lf 3547567))) (node (node (lf 12684845205) (lf 131948912214023) (lf 12684845205) (lf 12684845205)) (node (lf 141300197744817) (lf 8043681235024925491252) (lf 141300197744817) (lf 141300197744817)) (node (lf 15772442819) (lf 1008923972731666518) (lf 15772442819) (lf 15772442819)) (node (lf 3391797) (lf 6272586614173472079880) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 122055723565076) (lf 11074117765)) (node (lf 15503646887) (lf 1117024658312331376) (lf 15503646887) (lf 15503646887)) (node (lf 1613965) (lf 8043744286519220420662) (lf 1613965) (lf 1613965)) (node (lf 110620845065368920025317422) (lf 16442785800) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695889) (lf 900818890580885556) (lf 96768029491236) (lf 1695889)) (node (lf 16040468655) (lf 9150566928849641881624) (lf 16040468655) (lf 16040468655)) (node (lf 135804250415255) (lf 981890280339488832) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577650871) (lf 16845586458) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279781031942) (lf 1035933476472012864) (lf 13556596806) (lf 84023517546408279781031942)) (node (lf 11437512784544503480342) (lf 8265105209906579554348) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 794715) (lf 1117002667207360584) (lf 794715) (lf 794715)) (node (lf 3260687) (lf 16443326538) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 1035945571368353878) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 8043744285419708792884) (lf 14161584323) (lf 14161584323)) (node (lf 6913024039) (lf 9150593986731289870426) (lf 6913024039) (lf 6913024039)) (node (lf 3408193) (lf 8191102041038283653128) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9739988966106397196292) (lf 900803493189844999) (lf 104463671476246) (lf 9739988966106397196292)) (node (lf 7181017131) (lf 8264952076524132401176) (lf 7181017131) (lf 7181017131)) (node (lf 16040845519) (lf 8855446061760190873654) (lf 16040845519) (lf 16040845519)) (node (lf 202317723713584) (lf 1130491476795719692) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 11879456909) (lf 1080962874132037643) (lf 118758396592166) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 1080947481909264408) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106505241) (lf 9150639008433912496192) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105581) (lf 1130514567882424352) (lf 2105581) (lf 2105581))) (node (node (lf 48929945346057) (lf 963880280480464968) (lf 8781560010671462629438) (lf 48929945346057)) (node (lf 172626681348122) (lf 8855464070661142249516) (lf 172626681348122) (lf 172626681348122)) (node (lf 123160269373654) (lf 1035951066443415636) (lf 123160269373654) (lf 123160269373654)) (node (lf 3244315) (lf 1130522266879852612) (lf 3244315) (lf 3244315))) (node (node (lf 123708011454617) (lf 1080983766665396314) (lf 123708011454617) (lf 123708011454617)) (node (lf 15369543813) (lf 8486511179185817124916) (lf 15369543813) (lf 15369543813)) (node (lf 6913040457) (lf 8486529217773582450784) (lf 6913040457) (lf 6913040457)) (node (lf 3244363) (lf 130851011411976) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 91268860657676) (lf 1597573)) (node (lf 55528894275589) (lf 1080989262411497479) (lf 55528894275589) (lf 55528894275589)) (node (lf 14564270277) (lf 7379562420672666271798) (lf 14564270277) (lf 14564270277)) (node (lf 131407411962027) (lf 9150639028225121796196) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1155085) (lf 1116976279800709144) (lf 10335338522) (lf 1155085)) (node (lf 1351106279510458380) (lf 864774699795087384) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6107619411) (lf 8412616123096857378880) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 16442884116) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 1008906378532012043) (lf 855777392386883626) (lf 12013756563)) (node (lf 1466419) (lf 7379562415175108132908) (lf 1466419) (lf 1466419)) (node (lf 136903762043033) (lf 9150548940839411433544) (lf 136903762043033) (lf 136903762043033)) (node (lf 3187075) (lf 1130525563401519142) (lf 3187075) (lf 3187075))) (node (node (lf 972861642219094152) (lf 117653516222475) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105565935550638) (lf 9150404814656219037748) (lf 105565935550638) (lf 105565935550638)) (node (lf 6778806307) (lf 8265123247394833252438) (lf 6778806307) (lf 6778806307)) (node (lf 3309867) (lf 666607516339306504) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 82473304375316) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 1117019160485757030) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772377291) (lf 8633977046484216512566) (lf 15772377291) (lf 15772377291)) (node (lf 15906676909) (lf 1130480481410842632) (lf 15906676909) (lf 15906676909))) (node (node (lf 385041) (lf 1035922479140667403) (lf 107762877497376) (lf 385041)) (node (lf 3288719399) (lf 1080947480969510936) (lf 3288719399) (lf 3288719399)) (node (lf 12544182333624451366932) (lf 8265105220901695832128) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121147447) (lf 1130507970141470742) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147925125) (lf 900825487919087680) (lf 8191327243009885143088) (lf 12147925125)) (node (lf 99517816152213) (lf 9150485875051465343020) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107586587) (lf 8855464086054305038408) (lf 6107586587) (lf 6107586587)) (node (lf 3227913) (lf 16845766704) (lf 3227913) (lf 3227913))) (node (node (lf 12684796045) (lf 136347495596043) (lf 12684796045) (lf 12684796045)) (node (lf 869299194305052832) (lf 8633977045384704884788) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 6778806309) (lf 9150611998930776129622) (lf 6778806309) (lf 6778806309)) (node (lf 3522869) (lf 693629114103578632) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 999880487445512212) (lf 13221798021)) (node (lf 11879637129) (lf 136347898544139) (lf 11879637129) (lf 11879637129)) (node (lf 1695823) (lf 9150548930943806783542) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 1103489669972656136) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695879) (lf 98965375320116) (lf 111061680865316) (lf 1695879)) (node (lf 12819226791) (lf 8855446045267516456984) (lf 12819226791) (lf 12819226791)) (node (lf 1108004270019068054) (lf 8855446067257749012544) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 206716307161176) (lf 1130514567479771162) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 118209782145171) (lf 1053947875249963072) (lf 118760812511306) (lf 118209782145171)) (node (lf 135802505322647) (lf 8412697176895033917484) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034775) (lf 1035945568885194836) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 16443490398) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 117656804900950) (lf 1318945) (lf 1318945)) (node (lf 1017928978064244931) (lf 8634040095779488186420) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 56631493189671) (lf 9150612001129799385178) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178821) (lf 765686708141637640) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205143287027277830) (lf 83568521052171) (lf 118757322850326) (lf 9740205143287027277830)) (node (lf 90068884478223274941366282) (lf 8855247886883911794712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101190345) (lf 8634103147273783115830) (lf 15101190345) (lf 15101190345)) (node (lf 16175177905) (lf 1130500272888872972) (lf 16175177905) (lf 16175177905))) (node (node (lf 1187977) (lf 1116991672963498036) (lf 8191210143922015158310) (lf 1187977)) (node (lf 106114751783085) (lf 8043591158634331406380) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287332377) (lf 1116998269160849472) (lf 53332287332377) (lf 53332287332377)) (node (lf 1941693) (lf 1130496975964553252) (lf 1941693) (lf 1941693))) (node (node (lf 48930482233353) (lf 981894679258415176) (lf 972885277557702724) (lf 48930482233353)) (node (lf 1581245) (lf 8855473077860397006892) (lf 1581245) (lf 1581245)) (node (lf 1843297) (lf 123153758814292) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 138003205521478) (lf 3178785) (lf 3178785))) (node (node (lf 2617548835) (lf 119856096591962) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 1008905281033994292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121098341) (lf 1026943868799320160) (lf 8121098341) (lf 8121098341)) (node (lf 3391829) (lf 8781505937789120135176) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3408215) (lf 999873890375745544) (lf 548869)) (node (lf 11476967587) (lf 1035951068658057312) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 1026919679543509044) (lf 1646665) (lf 1646665)) (node (lf 1621361843396968520) (lf 8855491120846208843872) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 13490135177) (lf 1026904286984699928) (lf 999881586957139990) (lf 13490135177)) (node (lf 783720904639398026) (lf 8412535036313332006936) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1646737) (lf 9150620988537844842550) (lf 1646737) (lf 1646737)) (node (lf 811091) (lf 137998105100300) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 864791188308672523) (lf 8781650069469870669862) (lf 1543675923)) (node (lf 12953460909) (lf 810742499382820908) (lf 12953460909) (lf 12953460909)) (node (lf 53332287234073) (lf 1035937872303784008) (lf 53332287234073) (lf 53332287234073)) (node (lf 1720444884563509310) (lf 134701180829732) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 119307280507029) (lf 1035937872303685643) (lf 8781650096957661364312) (lf 119307280507029)) (node (lf 4362592311) (lf 1053936879261270060) (lf 4362592311) (lf 4362592311)) (node (lf 15101321433) (lf 125352782102612) (lf 15101321433) (lf 15101321433)) (node (lf 3227941) (lf 1130525565817438282) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204363) (lf 3309929) (lf 8781415867995595816972) (lf 1204363)) (node (lf 15369281699) (lf 1117018059967332363) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 8412580088802280210486) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 8855491124144743727206) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1206988890263601156) (lf 819749693805658123) (lf 8191210137324945391642) (lf 1206988890263601156)) (node (lf 103915460059301) (lf 8412616101106624823320) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430134419) (lf 900825487046672448) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 1130514567077117972) (lf 1859795) (lf 1859795))) (node (node (lf 46732801122323) (lf 1035927978913873974) (lf 1071950177185087530) (lf 46732801122323)) (node (lf 12282405043) (lf 8855301941074556616748) (lf 12282405043) (lf 12282405043)) (node (lf 1117015867454570696) (lf 8855419050058031251528) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3260675) (lf 16845717546) (lf 3260675) (lf 3260675))) (node (node (lf 10404368998033136959498) (lf 123154631229524) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 175926223028256) (lf 8412580087702768582708) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504023779) (lf 9150566962934502342742) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 82472499068936) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 91269397528596) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 126453166358630) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058124478159274122) (lf 1008906378532257846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574823) (lf 1103472077786349576) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385055) (lf 1080958477897957420) (lf 909815090625691680) (lf 385055)) (node (lf 7449468971) (lf 8486466127796380549144) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 9150548936441364922432) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 1130525562327777302) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447000599) (lf 963875882702389312) (lf 122058542137406) (lf 47832447000599)) (node (lf 1098981675319459988) (lf 1026915279752036396) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 122610245001371) (lf 9150620998433449492552) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 1130525564072607792) (lf 3195149) (lf 3195149))) (node (node (lf 103364831641740) (lf 1008923970718318603) (lf 103364831641740) (lf 103364831641740)) (node (lf 1153027620096835744) (lf 1008905279020630068) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1099008066820260036) (lf 9150666042126304673878) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359035) (lf 6272640657369000624136) (lf 3359035) (lf 3359035)))) (node (node (node (lf 319495) (lf 3539327) (lf 8191075027137100775446) (lf 319495)) (node (lf 11141415048) (lf 8043555118842196099096) (lf 11141415048) (lf 11141415048)) (node (lf 7449731143) (lf 8634058111277509328950) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317913796782) (lf 1130522262853320712) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 2214731789) (lf 1008905281637974068) (lf 8781415882289246978086) (lf 2214731789)) (node (lf 35737416622125) (lf 9150611964845915668504) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106603593) (lf 9150611986836148224064) (lf 48934106603593) (lf 48934106603593)) (node (lf 140754200461528) (lf 1130494776672829472) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 963870385950048390) (lf 1116998268757737483) (lf 130856782774366) (lf 963870385950048390)) (node (lf 1107989974220062870) (lf 8486511174787770613804) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825364418639) (lf 1026940568519524436) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227927) (lf 1130514569895690302) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164884619280) (lf 1026940571136852058) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 97926681115941660810297348) (lf 8412697181293080428596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720846502) (lf 1035947769519194202) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211591) (lf 7010555456314998652936) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548883) (lf 3277145) (lf 8191327221019652587528) (lf 548883)) (node (lf 12013887651) (lf 1080987065200279648) (lf 12013887651) (lf 12013887651)) (node (lf 5973286983) (lf 1035926878798266420) (lf 5973286983) (lf 5973286983)) (node (lf 1630363545429098570) (lf 1080987064327864416) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 221195) (lf 1035911486507892760) (lf 90170288537626) (lf 221195)) (node (lf 1053937981793255562) (lf 819738703521300504) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16175079625) (lf 9150666024534118629430) (lf 16175079625) (lf 16175079625)) (node (lf 2023669) (lf 1130534357749841932) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 100064618512438) (lf 8781442906086034505770) (lf 10134659219)) (node (lf 132504104607917) (lf 8043600165833586163756) (lf 132504104607917) (lf 132504104607917)) (node (lf 103971162662587912732344344) (lf 109959619182664) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249018081) (lf 16443031590) (lf 17249018081) (lf 17249018081))) (node (node (lf 88520954912905) (lf 1080973869248479243) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956063) (lf 7379517383576880857140) (lf 69823350956063) (lf 69823350956063)) (node (lf 17248821465) (lf 126452293746772) (lf 17248821465) (lf 17248821465)) (node (lf 3260711) (lf 1130534362850115672) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3441003) (lf 104463000387596) (lf 1597587)) (node (lf 11611185285) (lf 125353654730852) (lf 11611185285) (lf 11611185285)) (node (lf 12175328513094792527882) (lf 9150449851752004452406) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726117) (lf 1080990362862747750) (lf 15906726117) (lf 15906726117))) (node (node (lf 11610988677) (lf 900814488306286603) (lf 8191327230915257237530) (lf 11610988677)) (node (lf 8707709976289488486564) (lf 9150485864056349065240) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5973385299) (lf 1026926274868314176) (lf 5973385299) (lf 5973385299)) (node (lf 2040053) (lf 1130491477466808342) (lf 2040053) (lf 2040053))) (node (node (lf 10182981044251920580612) (lf 1080963973643681803) (lf 111062486171696) (lf 10182981044251920580612)) (node (lf 12282388627) (lf 7896107278036934131756) (lf 12282388627) (lf 12282388627)) (node (lf 9150593986187843141784) (lf 8486511190180933402696) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3350935) (lf 134701583482922) (lf 3350935) (lf 3350935))) (node (node (lf 10805797005) (lf 126452897726548) (lf 10805797005) (lf 10805797005)) (node (lf 106115691421873) (lf 9150449850652492824628) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772475619) (lf 8634085150467459645526) (lf 15772475619) (lf 15772475619)) (node (lf 3244337) (lf 7969669054559328321544) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 9932685332) (lf 11074084997)) (node (lf 15503515811) (lf 128652189614186) (lf 15503515811) (lf 15503515811)) (node (lf 13624713357) (lf 1080963973643927606) (lf 13624713357) (lf 13624713357)) (node (lf 69826438324271) (lf 1103475376321282056) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1187979) (lf 94567329153068) (lf 7010528450110397169700) (lf 1187979)) (node (lf 11879702699) (lf 8412697165899917639704) (lf 11879702699) (lf 11879702699)) (node (lf 119311441748119) (lf 8486484164185122619456) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130743) (lf 1130494776270176282) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517438318590189256710) (lf 1008911878976176192) (lf 118760409858116) (lf 84023517438318590189256710)) (node (lf 11437512784544503578662) (lf 1116987273641623596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1126021967331803290) (lf 1053952272424058952) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162383) (lf 16443277380) (lf 3162383) (lf 3162383))) (node (node (lf 6375612447) (lf 1035945568885194759) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 1080962874132299828) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820014244) (lf 8486511200076538052698) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3522875) (lf 747672309632122888) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1368199) (lf 819738704125280280) (lf 7010528442413815775254) (lf 1368199)) (node (lf 3154485291) (lf 9150359763266782461976) (lf 3154485291) (lf 3154485291)) (node (lf 1958095) (lf 8412724203990356328502) (lf 1958095) (lf 1958095)) (node (lf 1076488969238724782) (lf 1130484879725854732) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3288604689) (lf 1035926877187244043) (lf 107763280150566) (lf 3288604689)) (node (lf 62126769446957) (lf 8855491081263790243864) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769431) (lf 9150620994035402981440) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056429) (lf 16845635616) (lf 2056429) (lf 2056429))) (node (node (lf 48929945346069) (lf 109960223162440) (lf 999903577189695550) (lf 48929945346069)) (node (lf 172627486720042) (lf 1008900882987483180) (lf 172627486720042) (lf 172627486720042)) (node (lf 123710025195727) (lf 1117012562409111636) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408153) (lf 1130534361105285182) (lf 3408153) (lf 3408153))) (node (node (lf 12953329809) (lf 1053962168632688730) (lf 12953329809) (lf 12953329809)) (node (lf 15369576645) (lf 9150566944242804670516) (lf 15369576645) (lf 15369576645)) (node (lf 1108016365720846502) (lf 9150666044325327929434) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342663) (lf 111059801817096) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 90169349013516) (lf 1138821)) (node (lf 55528894275619) (lf 123154631475296) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166948361) (lf 9150666023434607001652) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407546245347) (lf 9150621013826612281444) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1269899) (lf 1080947480969019403) (lf 8781415875692177211418) (lf 1269899)) (node (lf 24741897609229) (lf 8412580072309605793816) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 7896107289032050409536) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 1130494775867523092) (lf 2007219) (lf 2007219))) (node (node (lf 10403111059) (lf 963870385144250422) (lf 122057199960106) (lf 10403111059)) (node (lf 16174686353) (lf 8855256905078282829868) (lf 16174686353) (lf 16174686353)) (node (lf 123709622509721) (lf 8486466154184659615816) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248821441) (lf 137999849930790) (lf 17248821441) (lf 17248821441))) (node (node (lf 720660063086346376) (lf 109960223506504) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105565935550638) (lf 8412535051706494795828) (lf 105565935550638) (lf 105565935550638)) (node (lf 1859683) (lf 1117024657037197396) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 7010393326728413020168) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3309935) (lf 7453340366678639755276) (lf 872488965)) (node (lf 15369281669) (lf 1080990363466727526) (lf 15369281669) (lf 15369281669)) (node (lf 15772278987) (lf 8265042165009354391606) (lf 15772278987) (lf 15772278987)) (node (lf 1974509) (lf 1117021358905032810) (lf 1974509) (lf 1974509))) (node (node (lf 139275) (lf 1008900883859898412) (lf 91270202834976) (lf 139275)) (node (lf 8707709976289488437388) (lf 1026904284635758616) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973385237) (lf 1116998268757901376) (lf 5973385237) (lf 5973385237)) (node (lf 8523817079) (lf 1130500273559961622) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268876933) (lf 100064618856502) (lf 855780690921766960) (lf 10268876933)) (node (lf 169328347856916) (lf 8486403088396713525292) (lf 169328347856916) (lf 169328347856916)) (node (lf 6376087627) (lf 1008916276150272072) (lf 6376087627) (lf 6376087627)) (node (lf 3383707) (lf 1130525563669954602) (lf 3383707) (lf 3383707))) (node (node (lf 10805747853) (lf 131948912214027) (lf 10805747853) (lf 10805747853)) (node (lf 141300197744801) (lf 8265042163909842763828) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772442787) (lf 8486529212276024311894) (lf 15772442787) (lf 15772442787)) (node (lf 3424565) (lf 84671522357256) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 130851816718356) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 131950456062064) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1941645) (lf 8265105215404137693238) (lf 1941645) (lf 1941645)) (node (lf 132507192090855) (lf 16845438984) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433739) (lf 900818886352863243) (lf 7010555471708161441828) (lf 1433739)) (node (lf 11745452199) (lf 981868290106933272) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568621101266) (lf 8412724209487914467392) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1117028512710705334) (lf 1130507970409906202) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 100615582834835) (lf 1035933474257109003) (lf 14496235590) (lf 100615582834835)) (node (lf 105015642841239) (lf 8486466138791496826924) (lf 105015642841239) (lf 105015642841239)) (node (lf 745557) (lf 981902372551442516) (lf 745557) (lf 745557)) (node (lf 3293455) (lf 16845979722) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 1080981567373705302) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 8265105214304626065460) (lf 15235326147) (lf 15235326147)) (node (lf 7449927751) (lf 1008926171754922074) (lf 7449927751) (lf 7449927751)) (node (lf 3440961) (lf 8781397851398063046664) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760533807327459983364) (lf 900803497418096664) (lf 107762206408726) (lf 79791760533807327459983364)) (node (lf 3154468899) (lf 8412526029114077249560) (lf 3154468899) (lf 3154468899)) (node (lf 1695945) (lf 9150593966940080570422) (lf 1695945) (lf 1695945)) (node (lf 17248952559) (lf 1130493675819008012) (lf 17248952559) (lf 17248952559))) (node (node (lf 1187981) (lf 1080962875944468532) (lf 122056931524646) (lf 1187981)) (node (lf 11216124826914795126800) (lf 1116976278928293912) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882073) (lf 1053947874377547840) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105533) (lf 1130525562998865952) (lf 2105533) (lf 2105533))) (node (node (lf 18143619751945) (lf 963880277192015883) (lf 8191327250706466537534) (lf 18143619751945)) (node (lf 1414164371210584090) (lf 9150611975841031946284) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 123160269373646) (lf 1053965465221333076) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277083) (lf 1130534361507938372) (lf 3277083) (lf 3277083))) (node (node (lf 123708011454609) (lf 1117012562409111563) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026930679425286276) (lf 8634085131775761973300) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121098343) (lf 8634103170363527299168) (lf 8121098343) (lf 8121098343)) (node (lf 3260747) (lf 855758700689211400) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138823) (lf 3424613) (lf 7453232280287582666764) (lf 1138823)) (node (lf 10773132750418740527108) (lf 1080989263955099748) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490495625) (lf 864791189650931766) (lf 13490495625) (lf 13490495625)) (node (lf 131407411765419) (lf 1053967665586847844) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9887652990688889487364) (lf 83571944439832) (lf 111061009776666) (lf 9887652990688889487364)) (node (lf 1351104630041640972) (lf 900803493995544600) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5839151171) (lf 8486403099391829803072) (lf 5839151171) (lf 5839151171)) (node (lf 2023603) (lf 16845537300) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 1008906381418037302) (lf 7453340383171314171946) (lf 14161240211)) (node (lf 3691421747) (lf 864785692092792876) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930377) (lf 963880279876485192) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195139) (lf 1103512761730449446) (lf 3195139) (lf 3195139))) (node (node (lf 972865490711134344) (lf 117657073008724) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819284142) (lf 7379562419573154644020) (lf 12819284142) (lf 12819284142)) (node (lf 7181492323) (lf 8412697199984778100822) (lf 7181492323) (lf 7181492323)) (node (lf 3326251) (lf 7453151213295266594824) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409392645) (lf 3359091) (lf 675621312663830548) (lf 1409392645)) (node (lf 1368103) (lf 1117019159478976523) (lf 1368103) (lf 1368103)) (node (lf 120410416439491) (lf 8855337975369133785142) (lf 120410416439491) (lf 120410416439491)) (node (lf 1941677) (lf 1130484879457419272) (lf 1941677) (lf 1941677))) (node (node (lf 647185) (lf 1035922481624170540) (lf 10737991712) (lf 647185)) (node (lf 4228259887) (lf 1116976278525345816) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 8412679173491640680512) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 1130511268676403222) (lf 8523800679) (lf 8523800679))) (node (node (lf 810731505810817156) (lf 105562176651328) (lf 107764890763326) (lf 810731505810817156)) (node (lf 1098981675319574692) (lf 900814491930394668) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6107521051) (lf 9150611991234194735176) (lf 6107521051) (lf 6107521051)) (node (lf 3260681) (lf 1130507971886301232) (lf 3260681) (lf 3260681))) (node (node (lf 87971266199692) (lf 136348770959444) (lf 87971266199692) (lf 87971266199692)) (node (lf 1153027620231151792) (lf 8855337974269622157364) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6778560549) (lf 1026938371241181270) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 8191047997842755108872) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 8191327227616722354196) (lf 7231862348606289805445)) (node (lf 11879620745) (lf 136348771008632) (lf 11879620745) (lf 11879620745)) (node (lf 5302214727) (lf 963870384271835190) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058031) (lf 134699301781512) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695919) (lf 963869285364187188) (lf 118758262374436) (lf 1695919)) (node (lf 16040452263) (lf 9150593950447406153752) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568621101206) (lf 9150593972437638709312) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1153058410315284696) (lf 1130522264061280282) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 819738705199775878) (lf 1080969472745799744) (lf 122059347443786) (lf 819738705199775878)) (node (lf 855784546461073558) (lf 8486484153190006341676) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825498701915) (lf 1080981565829988436) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227925) (lf 16846143582) (lf 3227925) (lf 3227925))) (node (node (lf 35736342749209) (lf 1008926172358901850) (lf 35736342749209) (lf 35736342749209)) (node (lf 1613893) (lf 8855401024664405458996) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 1026940570264436826) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195205) (lf 7453250292487068925960) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10268778629) (lf 83572212531224) (lf 122055857782806) (lf 10268778629)) (node (lf 96218878664867) (lf 9150395792063801491480) (lf 96218878664867) (lf 96218878664867)) (node (lf 16174932169) (lf 8855464076158700388406) (lf 16174932169) (lf 16174932169)) (node (lf 17248952497) (lf 16442818572) (lf 17248952497) (lf 17248952497))) (node (node (lf 11879587985) (lf 98965107228724) (lf 909818389160575014) (lf 11879587985)) (node (lf 132503030849709) (lf 8264952087519248678956) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426865737) (lf 963880277192114248) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058959936815292) (lf 1130500274499485732) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10330573015638421454868) (lf 1008916276754251848) (lf 1071967769371164742) (lf 10330573015638421454868)) (node (lf 12685058221) (lf 9150620983040286703660) (lf 12685058221) (lf 12685058221)) (node (lf 6510338137) (lf 1035953265466703956) (lf 6510338137) (lf 6510338137)) (node (lf 3211553) (lf 138003608223814) (lf 3211553) (lf 3211553))) (node (node (lf 2885984291) (lf 1026943867054456839) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 8486529193584326639668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584129097) (lf 8634112177562782056544) (lf 7584129097) (lf 7584129097)) (node (lf 3473749) (lf 7969876220142187741192) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 548871) (lf 3424599) (lf 1071931485487415304) (lf 548871)) (node (lf 12013838499) (lf 1035951066443415563) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 8634112153373526245428) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 9150639026026098540640) (lf 1925227) (lf 1925227))) (node (node (lf 7379382255801213173892) (lf 1026904284635267083) (lf 7969903249436533407766) (lf 7379382255801213173892)) (node (lf 8633859947400709554314) (lf 8486322012608304431128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1974497) (lf 1035927978309894198) (lf 1974497) (lf 1974497)) (node (lf 811059) (lf 1130514566540247052) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 864791193341919286) (lf 96768432144426) (lf 1812111379)) (node (lf 11879686289) (lf 7084369473998944649260) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769369) (lf 1053952271081701448) (lf 66526963769369) (lf 66526963769369)) (node (lf 1720444884026638398) (lf 1130534359360454692) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 88520954929289) (lf 1035937874786959432) (lf 88520954929289) (lf 88520954929289)) (node (lf 8523358271) (lf 9150666019036560490540) (lf 8523358271) (lf 8523358271)) (node (lf 123710025179297) (lf 1053968763756265556) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162407) (lf 1103512764146368586) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3342697) (lf 96766418878476) (lf 1335435)) (node (lf 125905692565667) (lf 1117018061242564708) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 8486367065097252634678) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224435015574619766954) (lf 9150639029324633423974) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 11611021453) (lf 864785695783780396) (lf 8781505947684724785178) (lf 11611021453)) (node (lf 95119232770189) (lf 8486403077401597247512) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 963875879145603136) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 1103512760522489876) (lf 1859763) (lf 1859763))) (node (node (lf 46732801155093) (lf 1035927979182309430) (lf 8781559999676346351658) (lf 46732801155093)) (node (lf 12148170915) (lf 9150449846254446313516) (lf 12148170915) (lf 12148170915)) (node (lf 1008925627905540248) (lf 9150566955237920948296) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3285391) (lf 1130507971483648042) (lf 3285391) (lf 3285391))) (node (node (lf 14698111123) (lf 125351037140999) (lf 14698111123) (lf 14698111123)) (node (lf 1441187619047604256) (lf 8486367063997741006900) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772459235) (lf 981902374967394390) (lf 15772459235) (lf 15772459235)) (node (lf 3522861) (lf 7010438362724686807048) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 7010510426915794632724) (lf 4630814725)) (node (lf 10847144912193109417990) (lf 1080992562758418538) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1663173) (lf 1026920777310175286) (lf 1663173) (lf 1663173)) (node (lf 69826438324327) (lf 1130493675550572552) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647199) (lf 1116987273641295879) (lf 8191264183819008819232) (lf 647199)) (node (lf 4228243495) (lf 8855401009271242670104) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 963875881829974080) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 1130534358420930582) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832446984211) (lf 981890280943468608) (lf 130854635290686) (lf 47832446984211)) (node (lf 1499191) (lf 1035922479140995116) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1035937873914544200) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 1130534360165761072) (lf 3244301) (lf 3244301))) (node (node (lf 2214846491) (lf 1008923973604081750) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 1026919677798547508) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260004) (lf 1080981566769725526) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391803) (lf 91268592222216) (lf 3391803) (lf 3391803)))) (node (node (node (lf 581639) (lf 774702701744422923) (lf 90170020102166) (lf 581639)) (node (lf 11812520072) (lf 8412490000317058220056) (lf 11812520072) (lf 11812520072)) (node (lf 7449862223) (lf 8855419040162426601526) (lf 7449862223) (lf 7449862223)) (node (lf 8855513644349823500462) (lf 1130525561388253192) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3288473613) (lf 1008905279020367883) (lf 96768163708966) (lf 3288473613)) (node (lf 62125695688749) (lf 1026904286380720152) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526426882133) (lf 1026926276613275712) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056427) (lf 1130496975696117792) (lf 2056427) (lf 2056427))) (node (node (lf 1253401) (lf 1116998270033264704) (lf 7969876249829001691198) (lf 1253401)) (node (lf 9076653868811560468630) (lf 8634085127377715462188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364418591) (lf 1035947767908483156) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277079) (lf 1130522266477199422) (lf 3277079) (lf 3277079))) (node (node (lf 10805780625) (lf 1035947770123173978) (lf 10805780625) (lf 10805780625)) (node (lf 13490495683) (lf 8486484157588052852788) (lf 13490495683) (lf 13490495683)) (node (lf 130857387704486) (lf 8855491117547673960538) (lf 130857387704486) (lf 130857387704486)) (node (lf 3227975) (lf 104462731952136) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548899) (lf 3342681) (lf 81373255860236) (lf 548899)) (node (lf 15235113123) (lf 1117015861950873696) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 8855491096656953032756) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545429098538) (lf 1117015861346893920) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 352267) (lf 1053925882802143243) (lf 91269800181786) (lf 352267)) (node (lf 1417261) (lf 7379562404179991855128) (lf 1417261) (lf 1417261)) (node (lf 15101141137) (lf 1080963974583681078) (lf 15101141137) (lf 15101141137)) (node (lf 2056437) (lf 1130485979774369812) (lf 2056437) (lf 2056437))) (node (node (lf 10403094675) (lf 100061195714571) (lf 104465013653546) (lf 10403094675)) (node (lf 132503030833297) (lf 8264961094718503436332) (lf 132503030833297) (lf 132503030833297)) (node (lf 103972048106303450790821912) (lf 8043744296414825070664) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17249018049) (lf 16845684774) (lf 17249018049) (lf 17249018049))) (node (node (lf 119307817394325) (lf 1080973871060746312) (lf 119307817394325) (lf 119307817394325)) (node (lf 8523341879) (lf 819754093865517108) (lf 8523341879) (lf 8523341879)) (node (lf 15101272225) (lf 1080992560946430036) (lf 15101272225) (lf 15101272225)) (node (lf 3309863) (lf 1130534363252768862) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3457387) (lf 9395814412) (lf 1597603)) (node (lf 15369347237) (lf 1053968763756265483) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385788735498) (lf 900819986669961270) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941739) (lf 1117019159881777254) (lf 1941739) (lf 1941739))) (node (node (lf 1155205) (lf 94563637493771) (lf 8781650062872800903194) (lf 1155205)) (node (lf 8707655931444491223180) (lf 900803496814116888) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972369429) (lf 1035933474257272896) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007269) (lf 1130493676490096662) (lf 2007269) (lf 2007269))) (node (node (lf 10268876947) (lf 1116992772206690358) (lf 118759067680816) (lf 10268876947)) (node (lf 819754100241744018) (lf 8043681230626878980140) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1117015867454455960) (lf 8634085142770878251080) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3449251) (lf 138000118366250) (lf 3449251) (lf 3449251))) (node (node (lf 12684894363) (lf 126450682986507) (lf 12684894363) (lf 12684894363)) (node (lf 106115691421857) (lf 900818887158333492) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504007363) (lf 8855446079352376918102) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 8191029983444245594120) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 111060607123476) (lf 13221568645)) (node (lf 12282355879) (lf 1117024658043895920) (lf 12282355879) (lf 12282355879)) (node (lf 15906463885) (lf 1116992771199762486) (lf 15906463885) (lf 15906463885)) (node (lf 69826438291535) (lf 1130496974085505032) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187975) (lf 819754091852234763) (lf 7969759141945038684196) (lf 1187975)) (node (lf 11879702695) (lf 8634058094784834912280) (lf 11879702695) (lf 11879702695)) (node (lf 135804653084887) (lf 8855419045659984740416) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781975) (lf 1130496975293464602) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546404981246148614) (lf 1026926274868150283) (lf 122058944790596) (lf 84023517546404981246148614)) (node (lf 11437512784544503578646) (lf 94566456393772) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1126020317460381850) (lf 9150666034429723279432) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211535) (lf 2007110) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 1035945571099918422) (lf 2080595991) (lf 2080595991)) (node (lf 5570650179) (lf 1116991671688134708) (lf 5570650179) (lf 5570650179)) (node (lf 1892455) (lf 8634085152666482901082) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 7453232278088559411208) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 864774700399067160) (lf 8191120063133374562326) (lf 1122313)) (node (lf 3020251171) (lf 7379508360984463310872) (lf 3020251171) (lf 3020251171)) (node (lf 14966972619) (lf 8486511180285328752694) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 1130485979237498892) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 1035926879670681652) (lf 11140644902) (lf 9731940489)) (node (lf 62125695672337) (lf 9150638986443679940632) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287348761) (lf 1035933475868033088) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056381) (lf 1130507970812559392) (lf 2056381) (lf 2056381))) (node (node (lf 18143619768329) (lf 109960491597896) (lf 1071961172301365310) (lf 18143619768329)) (node (lf 172627486720026) (lf 8486529189186280128556) (lf 172627486720026) (lf 172627486720026)) (node (lf 122610245099727) (lf 119855223881812) (lf 122610245099727) (lf 122610245099727)) (node (lf 3490073) (lf 134703328313412) (lf 3490073) (lf 3490073))) (node (node (lf 15100813457) (lf 1053962168901124186) (lf 15100813457) (lf 15100813457)) (node (lf 13490495621) (lf 981883683269722164) (lf 13490495621) (lf 13490495621)) (node (lf 7584145509) (lf 1080983765792981082) (lf 7584145509) (lf 7584145509)) (node (lf 3162443) (lf 118756383326216) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 7010501415318493364236) (lf 1204357)) (node (lf 29140078338053) (lf 1035953267681312868) (lf 29140078338053) (lf 29140078338053)) (node (lf 4899512329) (lf 1080962875072053300) (lf 4899512329) (lf 4899512329)) (node (lf 131407546245323) (lf 1035953267077333092) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1400971) (lf 1080947482781679640) (lf 7010555466210603302938) (lf 1400971)) (node (lf 26941055082509) (lf 8633941001194523066392) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 8043681241621995257920) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 1130496974890811412) (lf 2056439) (lf 2056439))) (node (node (lf 12013723795) (lf 981884783653765174) (lf 130853293113386) (lf 12013723795)) (node (lf 132504104607889) (lf 9150404810258172526636) (lf 132504104607889) (lf 132504104607889)) (node (lf 136903762043081) (lf 8634040106774604464200) (lf 136903762043081) (lf 136903762043081)) (node (lf 1157561459784024256) (lf 1130514568285077542) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 7969714099905612644488) (lf 109960491941960) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12886466742) (lf 8633895980591412068404) (lf 12886466742) (lf 12886466742)) (node (lf 6913040483) (lf 131949851967572) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 7453115184498247565320) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 909804095509413900) (lf 1409359877)) (node (lf 125905692565637) (lf 1080990361923141643) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698504387) (lf 8412616117599299239990) (lf 14698504387) (lf 14698504387)) (node (lf 16175177901) (lf 1117024657439916144) (lf 16175177901) (lf 16175177901))) (node (node (lf 139271) (lf 1026915279751708683) (lf 93469226123296) (lf 139271)) (node (lf 1433647) (lf 1035911484024717336) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 105561572671552) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 16442900502) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147957909) (lf 100064887291958) (lf 7453340386469849055280) (lf 12147957909)) (node (lf 1387137825643986964) (lf 8633977040986658373676) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376087579) (lf 8486529204579442917448) (lf 6376087579) (lf 6376087579)) (node (lf 3178761) (lf 1130534359763107882) (lf 3178761) (lf 3178761))) (node (node (lf 12684894357) (lf 131950724382804) (lf 12684894357) (lf 12684894357)) (node (lf 106115557105825) (lf 8412616116499787612212) (lf 106115557105825) (lf 106115557105825)) (node (lf 8634112179769926238370) (lf 8634103164865969160278) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473717) (lf 7010456377123196321800) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 855765297758978068) (lf 11074183301)) (node (lf 11879637157) (lf 131950724497520) (lf 11879637157) (lf 11879637157)) (node (lf 15906414733) (lf 8486466144289054965814) (lf 15906414733) (lf 15906414733)) (node (lf 132507192090831) (lf 1103486371437723656) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695883) (lf 98965106884660) (lf 7969786163542802956324) (lf 1695883)) (node (lf 12819226795) (lf 8412724187497681911832) (lf 12819226795) (lf 12819226795)) (node (lf 999917878962176150) (lf 8486511185782886891584) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2039929) (lf 1130511268944838682) (lf 2039929) (lf 2039929))) (node (node (lf 118207768879251) (lf 1035933476740448320) (lf 14898937926) (lf 118207768879251)) (node (lf 105015642742935) (lf 9150548925446248644652) (lf 105015642742935) (lf 105015642742935)) (node (lf 794709) (lf 1008923970718318676) (lf 794709) (lf 794709)) (node (lf 3326223) (lf 16443441240) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 1117010364392734806) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 8412679166894570913844) (lf 14161633475) (lf 14161633475)) (node (lf 7449927719) (lf 8486529214475047567450) (lf 7449927719) (lf 7449927719)) (node (lf 3522881) (lf 93467615510536) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205138888510980100) (lf 900803493189845003) (lf 10066903062) (lf 9740205138888510980100)) (node (lf 7181033515) (lf 8486313005409049673752) (lf 7181033515) (lf 7181033515)) (node (lf 1843407) (lf 1008906380545622070) (lf 1843407) (lf 1843407)) (node (lf 141303419363505) (lf 1130494775330652172) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805715081) (lf 1116991672695062580) (lf 130853024677926) (lf 10805715081)) (node (lf 11216124835161333678096) (lf 7379508371979579588652) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332287332425) (lf 9150666030031676768320) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007277) (lf 1130534359092019232) (lf 2007277) (lf 2007277))) (node (node (lf 48930482233365) (lf 963880280748900424) (lf 8781623061066245931070) (lf 48930482233365)) (node (lf 12953559221) (lf 1026915281496997932) (lf 12953559221) (lf 12953559221)) (node (lf 123160269340878) (lf 1080987063388209236) (lf 123160269340878) (lf 123160269340878)) (node (lf 3293467) (lf 138002265882694) (lf 3293467) (lf 3293467))) (node (node (lf 1008911880453030032) (lf 1117012563684425818) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 56630687899719) (lf 8855446060660679245876) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584145481) (lf 8855464099248444571744) (lf 7584145481) (lf 7584145481)) (node (lf 3293515) (lf 7453340364479616499720) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 93467883945996) (lf 1204359)) (node (lf 10773348923200854310916) (lf 1080989262411497483) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119310502109321) (lf 7896071254737473241142) (lf 119310502109321) (lf 119310502109321)) (node (lf 129207851638955) (lf 9150666049822886068324) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1206973497100812292) (lf 83572212875288) (lf 118757591285786) (lf 1206973497100812292)) (node (lf 1351106279510409228) (lf 7896107267041817853976) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5839151123) (lf 8633977051981774651456) (lf 5839151123) (lf 5839151123)) (node (lf 2056419) (lf 1130507970007253012) (lf 2056419) (lf 2056419))) (node (node (lf 7748434236364146507923) (lf 1026920777309929479) (lf 7969849217236121141290) (lf 7748434236364146507923)) (node (lf 434227) (lf 7896071249239915102252) (lf 434227) (lf 434227)) (node (lf 123709622395033) (lf 8265123239698251857992) (lf 123709622395033) (lf 123709622395033)) (node (lf 3219847) (lf 1130534359494672422) (lf 3219847) (lf 3219847))) (node (node (lf 972865490711117960) (lf 119855827861588) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1581121) (lf 864790090139303988) (lf 1581121) (lf 1581121)) (node (lf 6913024067) (lf 8486484176279750525014) (lf 6913024067) (lf 6913024067)) (node (lf 3375405) (lf 7969660047360073564168) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483134469) (lf 3391859) (lf 7969669061156398088212) (lf 2483134469)) (node (lf 30239724199971) (lf 1117019160754192486) (lf 30239724199971) (lf 30239724199971)) (node (lf 129206509461699) (lf 9150485880549023481910) (lf 129206509461699) (lf 129206509461699)) (node (lf 1957999) (lf 1130485978969063432) (lf 1957999) (lf 1957999))) (node (node (lf 385035) (lf 1053936880133685292) (lf 111061412429856) (lf 385035)) (node (lf 7449485359) (lf 8043744270026546003992) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 8486466149786613104704) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 137998776188950) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 105558753935371) (lf 12751257662) (lf 1237015)) (node (lf 1098981675319574676) (lf 963864884029325356) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 52232909905947) (lf 1026930674659786824) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293449) (lf 138000521019440) (lf 3293449) (lf 3293449))) (node (node (lf 103364831690900) (lf 9060728916) (lf 103364831690900) (lf 103364831690900)) (node (lf 1153027620231151776) (lf 9150485879449511854132) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1603336999258325028) (lf 8855473100950141190230) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408183) (lf 87970057289736) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3441023) (lf 87970996813846) (lf 1105927)) (node (lf 96768164659336) (lf 7379472332187444281368) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989323) (lf 8265123229802647207990) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 137997836664840) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 927837190414745734) (lf 963869285632622644) (lf 130852890460196) (lf 927837190414745734)) (node (lf 16040583343) (lf 1008889887871205400) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553951382) (lf 1008911878103760960) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754200477940) (lf 1130525562596212762) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 963853893275631750) (lf 1080969473014235200) (lf 130855440597066) (lf 963853893275631750)) (node (lf 1107989974220161190) (lf 9150566939844758159404) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825498701911) (lf 1117010363385823316) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277077) (lf 16443621486) (lf 3277077) (lf 3277077))) (node (node (lf 35736342700049) (lf 1008926172627337306) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042054213) (lf 9150548929844295155764) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 8634112174264247173210) (lf 131407143526567) (lf 131407143526567)) (node (lf 3227973) (lf 8191120055436793167880) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13490004101) (lf 963853892201398296) (lf 7969849206241004863510) (lf 13490004101)) (node (lf 129204361732267) (lf 7084369463003828371480) (lf 129204361732267) (lf 129204361732267)) (node (lf 16175079631) (lf 9150611981338590085174) (lf 16175079631) (lf 16175079631)) (node (lf 1153054011731837104) (lf 16845471756) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1319057) (lf 98964502642699) (lf 999890383050162214) (lf 1319057)) (node (lf 12953460911) (lf 8412526040109193527340) (lf 12953460911) (lf 12953460911)) (node (lf 48933972287513) (lf 981894675970031688) (lf 48933972287513) (lf 48933972287513)) (node (lf 69826438225983) (lf 16845668388) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10330573011789929414664) (lf 1026930675263766600) (lf 999917870841004102) (lf 10330573011789929414664)) (node (lf 1548469) (lf 1035922480751755308) (lf 1548469) (lf 1548469)) (node (lf 6510338081) (lf 1053967664244621396) (lf 6510338081) (lf 6510338081)) (node (lf 3244321) (lf 134706147213382) (lf 3244321) (lf 3244321))) (node (node (lf 2886000675) (lf 1026943869403299936) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821732469624815622) (lf 8634103146174271488052) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121000009) (lf 8855473106447699329120) (lf 8121000009) (lf 8121000009)) (node (lf 3490133) (lf 8191237149027105013768) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p41653 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19fc36e867115d24ac46c48e2b0f52140438d8f190f0e4a9a959c78f102e1faa958c6e71c4a09cc17a52ab8f5e0bd294fc06500ce3c5205ec1a31d9902de07780930e3e1a5c34f85ed1ec23cec07680b7017a1bb437586e90dce46b433f844b1de619c43058e24817b01ac374846b235a037c16b8ee6816f02dc15f92a9253e02f495552af848a4ab60fc828ca5570214024806b0dde1bb435186a10d3e1a5c347841d0842171426a816302be0d1c015810d048e098419f8f09054e08ea94fc0930dce4a7c79a52a99eba02dc15f80bd1e1e4a9e0ff8244817b02f405b878f0e561fac7a8840507fa10041e484bf083a10847b952a5879a0ff2951c6ef0dd61a8c34b8363078a0e5a950c3cd098a100a94fc2d705120a9c130529980560a32939c1ad1dd148ee0f88574a45b025491d471f9ec20b6c9169271253e49cc1cc839d06ae094c79d86eb0dde0f141cf80b9058a023c03686e91cfe0a4c95082f30f521eac38d871f0f261d148d680ff2532037c0d58469013a000c01e827b0c163a92939cf61253e48b493882db00da49cc1cc839d06ae094c79d8e7f073e0a4c949845b254203fc06f52a18dce233445f8647117949ce16d9272a527023c14980e725254a7e916927124963c9294ec0730002052a94dc09d05e61d1494ac8550f554a3604c846901bd33e6422876499e31b9c67c8cf10c8e33aa941c765250321143a8522d85b648b49418093250201b47b086ef0dd60e641ce80df073e0f141ab81ad251a0a3c94a47af8e561eba94ac6e9252a46b494cd2991dbe075c7555299839e074c7625295a52a3cea94bc00507f94a56947845b252603ac37686eb0dd209641298e411cbe19fc23491c30ce217546f05293857e48e4031929180ce3afa947c08d011e3b3a946c20300a61bbc37686a30d421a7c34781b5067e047c11d820907d61712941c2db01264a040368f610dde1bac35186a125060e641ce839f06ae48b41e280df035a06d408f928d1e4a3ae479d8ed3058a073c046845b0d421a7c031923901d6395402484690412114c1ed528d9e764a2e77f82911e494a264298760a4b7018c92d528780e648d606592350e6d4a164198774a5070b6c125839ca45b1bbc37580f124594a06373820b051949de1a3839f24ed49fe1828398a4fb0aec03280cb24721d441cf8723072e1e2c1a38242a4f70d1c1cb5279839e052a93bc2f323ba090a93ac8530f0d49ce37786eb24591dc642a8770a4e31bbc37686e724db0ac415a809705ae49b2937c2b524db0814146526b90a61f8a3fac1a501961dc4393c8550e9d001e0d287710eea1c7c393874f0fea032c003842aa4d30b441d88398a4cf1dec0f252658f0e214c3bd52638732037c1cf845b24c3078c06592350ef5497e1ce82d1078948c6351869700d601b41b19230a4bb1c6c39b8072a4b7042c065874d0e9e1d4438d871f0e461dec3b8876503ca06942ad814ca4b304340ae5257848649563b388330f19494e0a5807324a31d844298736a49f1df4926c8550eb5492e3739241812e4902924c76903fe090c923c72b0f1d491642e882b90ae20aa921c78f01961cac3aa523b8dd248ea920c2d7051148fe04a923aa47b07fc121523b822a06a291cc2f3246f032c3d4923590a61d32919c4631f0148c606c839ca45f03441ce522d878a0e62597cb2f0aaa2caa915c69f0d2e094c2f2522984664782913c6e9244b02540d4522385be0e623e1c6ed0dd61b9c1c983130cfe11b433647338e661f0a8fcd1f90f8921064208b62a44308f41a6521fa4061cd639a8858a43b05641b1521b8d6a1c128f9d1f30f89486618f92178db60cd490ac8490f67215c3d9520f8d62483a909c7d507451cd639a88470db548461bf86fca41f0c9419f520d8d9a482e356870f0dc14826356870b0dbd481e35a86daa40b1cd43e852038d821c12900c1e1074947fe39a87d1074947f61d2834f0f7b1f443dac85b0f791cbe3da83a50e5e1f528fdc85923f3216c3d851f7863a0cd28fac145069d21062ab8b448edf210434547318e621dba8f9c85b108d47c635686dca3df1cbc3e0834e9007216c4014317909a1ed2181c3170606037a8f6c6c709de47ae0a284c8a3d31a7c34891a0a3cf0b5c14251e585aa0a1a41cc85910b620e28f1c6c107160d32152c205054a0a128f0c6b106ee0cf2372c70d0dc9477e17a91dd8f0e476e42987a8a3b30de437e51d780d203dc0c68086a3ab1fa48e9c8330ecd082606b80db0061081e10382090d55474603480ff0326108404351cf88e6037a255c1130955473634c86a509b1472e2358570a3931c3c37251c78d921b8a8e2c0f700d2064c20f8086a38714c48d691b0a383063c29751bf8a3a1b928dec6ad0dc946ee2c591b988d612428dbc2d30cd5137626e869b09ad46d62c886fca367162437e51b19cc2150473351af8d6208cc2e651ad8b1646ae2358574a35301a407d841d010d08a611c82290061469e35d85070db546961c086fca3471a8434991a186f61bf28cfc20b0509206e42b881aa33b11ec24780dea3371c0c8ccc847232f216c42c51958d7213d436d5193a32635dc2738daea32713b427c8d5ca3231aec36d518f8db646363418332a3170c841c2836ca1f745e48b685dd21f5462610582d504a931568c48c310a0631528c4c4ed09e230d28c3c2ed0531) (q (ReplayFast.packedGroup 6 0x3c0412e8f3c8eb71ba49788ed5012a48b475d92f71dde06a40d6810f1d023a7c071816b0eb54bde9168ebb01d205bc3add2f300c201cc39b873910a621543c3875b247a3c4497a8e81052a0a4c78082571e794bd60d8812b1d3d4bce01a80371d0206c474f52f19da64bb697792d925da0e62977c2df05a202da976d22d25aa1bbc34786a30d2e1b9c79d831305fe0e7419f836304a6303c3328c0725d719147b052d9a45a1a8c34b86e705c602dc16f839d07324b641b152e986420e3c1b74e6d82de05ac74881ad1cd9216642d8859243546c6767860b1db539068d88e40a5cf1ba48d652dba5b60b8c05b92e585be11b4971c69f0d2e1b9c970c5e90cd94b7e23680dea5bb11cc2ba52db85c602dc16f86e724460e7496cc2530f871f0c33252d788c63c5296ac10f244d3a4e74981691d5d4b4e77981c91d814b3e18f92cea58f4b1c75581c71d594b4677381c703923b3c9168eb28f2b09ec06587270f293b0e42987929ceb3b0c73a8e78a4fb025c16b86e705120a3414781f924f93a2e032923d1d16091a962c8450f154b0e7598e971c9e4a7e0b5814aa52703ac0738e3a9d870a5c1498efa9d7b1dfc39dc8450e751fd603292c482a7018c065928302a51cae3748ec2816f1c7c7b08f3b016e1fd43958ebd1e2d3b0e25e84c50af23c6a75ecf1508ca3ac4351869706c64a8c1cb92b1073e037416b92c31e124a4c94f472b816e3d8479d82bf0e3e1ba437386a30d2e0194918836325460e5c91792b101aa037416b92d1088a006c01683c707a2489c9698ebf1d7a3acc23285dd254e1e3c39587eb07fa101420584071c7e3b0c0c98086a5a70e7c7928f511da611940e79293089639fa968c7f51ea94b3e19991f906dd4b3642d87c499e303fc2c781f699d31b9c6748cf10c8a33d2963c1c9039e3b2294ac795252a0bd291dc6710bae38923fac0b71d721c7c05b92a32562037434b86a306c60e5c3fa81d70dd248ec7ae47f58e3e02dc95192b105ae1a5c3518363072e0e7c9638f6108c2024479d82bf0dd21b9c3508f250c164a4c73f81ad1da6042c8d68f5d0a821fd40758e55009247447ac84d9098236823fac0650fe939d61488e74a3af012c8eb52c78e3e3c3a962c03700e54b0e37481d724763c6a958c6a30d2e0d8c1ce52819e2e17747bb40b7816e4a0495852bf90aa1d1291bd23705e94ac638f8f610baa3c5294fc44b1ced4a067b085d7016d3a162258e84a4e30d1c91e51c38bae3b32745c5dd1e5d2d56047806503fe4a9c13d878910aa1e5238dd2810f1509e60f883c4817b019495340b79ec23cec38f86ed0dd61a7c34b85ed0e3602dc338867f0dce09cc71240b7816e02cc05e41a38c86379205bc0bd0e36023c05b871f0d2e1a7c2f6922d1e763d8437486e716ba2de45bf82790c16192c07a844b1e2e3b6c0d1927d01da03ac95491c31de502f691686ef038202dc79d8f610dd22d5405e846708ca46b47be4b55a45a038407580e7256102f6938871b011e1c7c94f86970d3e17b49168f611e760afc3748b5501a2034c1cc80bd03ea0a4c2ba8e8a96ab49c438d80b70e3e1a5c34f85ed1e762d547b052b1a55238ea5aac08f253e48b415f86eb0dd21a8434b868f235a3a2c1498b5d16fe2cd405e92cf0dc213545be8b550ac213c47c54e8b811e39dc7388e8b25864a9a05ec2bf0dd21b9c5ae8b7916fe190c05e471b8e3e4a7c34b869f0bda48b47b08f3b057e1ba495892bf1e123b3c7978e4f08ca03ac9638e79006a1c6c207840b1e663cac2238f31259a03fc8d692cf258a3cd42a089eaa59b39e4767928f259a3b9a967d22d00d61bbc0c4858f03ee0e4c92c81c2a59b071c965c0cb013e4b263a688530e854b1e958871f257e393c79792c70816114c79552bf8dce025c16b8289257e49c2958c0b7245a03ec954c06b0dde4aa40438187030606fa954c6ef0e47012402581c2816f1c7c94f86970d3e17b47b08f3b057e101405b927124961c8c73c8f091e5e039c232871b1c9e021437686eb0d2e1a3c210867f0dba3ccc3388d8915d21404715471b806a4a5c03b82450e6e003c38d87e307f91c8e05b9271080a1c7c34b869f0bda3d8479d82bf0dce1c8c954848325620a4c5bc8b7f0c862dea958d29f1cee3a1471d92a708ca4a5a954c08525611c8e37480ed01d6039c7398e3b235a4aa205bc4050e3e1a5c34f85ed245a3cec7b080b7257e4a3c963844b057e1ba437392a50e4603b40758e431c8239848e1860b1bbd4a9623084651eed1c8e94f86e90dce4a9478a8ed91eee4a9c305878b1bbe1c8c0d192c0a54b4b24953878f252e1cac73087eb25494b2637486e71d9a3c5c30583cd1bbe0ff4396c1a30fda032c3968756a52f1e1c3c7871b0e561cdc3f59296a58f1c7c95f929f1ec23cec15f8f091e5e393c23280eb08963cc41e683fd0fc61fac38d872b0e6e1e3c03b800304894b169168ecf251e01ac1ce80df068e11ac1238f3525871e2c0e9872325831d4406552bf81261b9c16b8289054e097a95cc0cb0e9a1d4438d87230e6e1f9c94bd29700ed02de38f8f611e76021405b92b125714af606583fd0ea24aee42287e6817b48b41cc839d073e0d1c17b87a90e361d343c380cb048e02f295cc0930dce098479282d7256f0a9c14452b581ba15d426a52b1a53e1a5c34f85ed057e1bb4375868f0842) (ReplayFast.packedGroup 6 0x12f423585789e0f4dec9578f89254a3cdc04b8cf507064cf40e8808d00c2032c3a6875110a6211439b87e71f021ba41e68f07081e3e3423585850ae93c1e04b80610dd21b9c1fd8077097a00d401c85791d1a3c1c06e92b6a65b1d44422878b0e9a214c39b8f37012e33d478f8383267a0184373932d059a07ec999828d0486059c010802b068e0d240ae8ec6a55f074404680610dce11cc957930f05ba19a4797938727061f9c422875101960af49ab52afa6fe4cbc9579387a70a4d6c797538588ba4e02997c2bd058e3c2a957c47303a2023403086e701961d4442287e70f164e0c79792af05b24cba9afc2d926bd4abe03086e71e2a3cbc04b82d9255d4e0e37484730af212f42ba80610dce4e041e6840307f6173c207866d05b23cce2c28f32a7034d6c798537f88e64df634f86970dce0b4c970537b8a6e3d729bcc5dd24854dde1679346a6eb059c0b15313859a4c4a9b9c29326e14d961a3839ca68f026437486e708d204049b284449eeb01847c093471ee94dc601a80a0a6d303a407593691de54dbe04c84710dd21b9c222802326c34d84334536d81d6117495c51dd85ee477491e4e7b81d6038c73d536b81d6118c2ec92b8a6d349a47a0535f8dce025c146802126bd4d8604c9360a6bf1bbc37686e7012e0a2414680df040a4d7a9b3c3fb00ea12f40b3815ea6cb008c06f536388da1a7c34b86e705be0e7433683570bd14d8624580dea6bf03d415a535d812e1b9c16c828d005e1ba42388444a6b711b434f86970dce025c67a82d925c14d667c784c51d8d4d5e33c8f20a6ab4c3c79247578eae032a9a9cec50a823b027b6d3231e4e0b147b6535181961d34429873700ed4d3e0b5814ca69b01840b7814ca6970c8c8d88ee0a693182c217532385864c8a9a3c03b081601da95cc41100c24ae2975c16f25d54c060b79300a54b4a947c0845d1f114d163a680caa6874ca415e8f26a68307fc921533f86120a2299ed33d05920b2c788533d9e3e0b1c7b6533b8dd23c9c79886ff0a82379299cc5dd254d490e9218244907f215c41f868aa6430e149904cd38dd230841c78cd2a667018499953378e761eb299ac06100f54cce01c8072a66305bc07482bb0e7d4cbe2e7866ca65b3cdc9858f06a6570184943532985860ae479e525d80c24972993c035006e39dc0d88e94a64b018401d841700e94c8e1658f36a53b10441fe525388220fea39fc0610e7e205c3c782430016000c929473f80c21cfc3b4929ca467119c919471b8e36091a990c6e9070e31aa92ed25d0e994c7e79e83491d694c76168839ca63733e43b947278022032c393871c8f37205c3cd5317a62e3b82985c20526154c6603584d102bd4c5e1b48f368fbf21143ef5315859a3c223f6c7cf0fd94c4e04986e705460a22964d2c901954c463a780caa61f025c67a530d9c520eaa985c6e7012e0a8414553099d7a078a982c06101c64c12983c16b1d394c1604e807526071cec3a353018216052a97fc2d107314bf61c383a2a5f70b341464cf58dce33d2978c1d703aa486c1b792ed90ba1f1e42b87c6a5d7018407481c903c6052c93fccf90efd47fe41987989cdb1bbc913810f038a026c9168e6d1d1e05d475651db8f36205c3a54e33a4d23b42714c84b0fa933d610582d505191ca640b8728985301240e24b818cf219a23e2d1ff0f89212e426884a8eab1d540654b799daa48b475d4b239d72218e9168ed29013202440c88628ff7215c3fd4b1382d20cd23acc31f06690c8e19187591da63d2c91686ef0dd62c4c351869706c12c4e1de8c288f271e4c8ed82f28eb31d64191c3230d461a5c3738b1325de2c8c769922d25e20e641b183050626094c5c0866525d62de2674d2ef07312c8e58992ef0dce49fc5c24b138d1e1a8c34f86970dda1b9c9768ed516260c241828c2916460e1c719835f04ae094c2e38e290bde3872591d2ed1daa2c4c1828c2905f20c24351869716462dc6129835e96471b9c3328ce91dc12c4e9768ed50d1e1a8c34f86970dda1b9c5c28387071e2c8c589831317020d7c12b82530b8e2de42f78b7098531b9c6148385071e33d2614c6e719160e1c6145205874648143e252eda45a1a8c34b86e706c24bb41828b8525f62c4a976c6a30d2e0d8437392ed185233d497dc38f1e954bb6351869706c21b9c7a58387070a322a90ac46b1eb91f0e90a83328eb33b4c96c8f3a86471bbc34786a30d2e1b9c19187c510b61e7c3d8875925de3b4c91692f125aa0d8c19f839904a64bb43e180b6a5db4bc412992ef07324b6496a86ef0d1e1a7c37686e724d2095c18981c50b8e199404d8f6125f64bb497b82191c22191470c52fb8dce304c70e8219053d4be635f855f0e091d663ac8f4aa5ef0c7c19952f59eca11847b64c65812a1b9c63252f1a5de0e72632c28b0eb700ac913432386461d6676983830dce1d641c7838519ea1ba43738deb0dde1bac1df81f10aa638223acd22d07061d641c3922d0dde1ba435186970dd61b9c1b08c6518520efc0f8855318e11d6635186970dce0d8464543238dde1a3c35186e706de0dc41918321063e09b43ac8c13067e4b5476947598eb64bc476a8e59245a3aec97b8e81036206b474f8eef02d248b475d81ad1dde07240d88e9f00c6052c3b0876710a620cc3ac878d25ea48f40218f1104b23c0297bc2950526))) (q (ReplayFast.packedGroup 6 0x36847ae8579272612f41628152a42b3db418782cf073a0d5c1a3800508da3d8498092151b431a5c350855909be3682980cf6d061e0b3c1ce8357261e001404680611d664d1c1628ec101964c549bf874e9b43023437486e7021613146d08da70c9a054a7b6c30f059e4c3c002808d00c24c045c08f6ca6030c3c167930f000a0234030846d1edb3db4065874f10aa1fc49808f271ec24d1c98a8f64a603023403080cb06d21d3c42a87f1061e0b3c9878005011a4d1c94e8f309de33afc9808ef0a62b0f349a4529d879a10aa7a8c1d103a63da2187c30f1ea2116c9be82d1268e4a927a8c30f05a248c400286e90dce4a747a88101268e2e0406f8f171ec2025c4f7860b1e113d467a8929d061e0b4491880050dd21a7c34b937d1ec217b42ee89eb0202037a94ed29d1ea14ab69348eeca53b0c3c934929d038e3bb294ec46d1ec23c3c18782d1073a0d1c04680610592177438dc71b01951006160923c861f001418781010802116c94e4401861e040400284011ed211ac94e4401861e040400281d308024a765c08f631ef73d8478886e90d3e1a5c37385dd0bda279c4f58ddf1bca037c32182cd1bc23c9c17e827316b92e0637382d3170110061878f11011a0184234846d1eca3d8c99e8f61079a17740658751108a1f9c94e430f800a0c3c22d840126fa3dec742c6e903421bbc74292a49ef7068423292a5268e0b3498b440188b610049198f8f08ca4d5a200c45b26f90c3e187846b03a20234030937d267a032c3a888450fce100410e874d10a61dec37485750af646b42c28ef11ef63e360bd81e488031ba42bc84bd0aea01847c085851f1a1002187c0050dd24ab49be830f1e363c7c37f810113f227ec06f836926290c3e0e8808d00c24ab49be933d061e032a996cf3502024dea187c0050dd21a7c34b86e70bda4d5c99685dd13ce377c6f283690dfe190c79a830f1bc14ab6236933d267e0014374869f0d2e17b49568f1b1e3e4e4637f85d51bc94ab60e8808d00c2032c3a888450f16037406b80050dd21b9c9c885dd1bca0da41c786ff1e6a4ab4124539183a2023403080cb265b0da4996538f8fca4dfe42a87f0a6f7025c16680dea6c703f406f53578dd21a7c34b86e71efa3e042f686ff1bca37ac4fc864106d237bc797830f859a0c3a9a0c06101961d34429873700ee000c921430f8dce025c144830f01bd4cfe06e80d7000a1ba434f86970dce3df47c085ed0dfe37ac6f283690c823cbc99f8dee9cef3c249898e7688030fec20083c7079a4e349408f889df33a049898f269ce70f341b49380800b4dec77c800501c203a407580e326ee3ba473982d1012611ac9c34f679ec20b7c1cc86e90dde1bac8d683c4800b00147a8472d81964a0c0a64005a6f61ba49ab8579097a15d477c808d00c21cb49a093631ec21c7c2328f3d1ece4ddc15f840f038e05ec065874d0ea2214c42287370fce01d400283faa6c71ba49bd85750af23be404686970dce1a8416e866d2726173c973936f0b0a4e5c26d93631e7a4ca49b68f64a6831cb49ab8ef926f6023403093411ec2119410e937f0fce21143a880cb038e02dc9bbc6e924a54d069ab92e1268211749bd86e91df2068437792e305be3c6678c8f64a5c31a7c34b86e7056e4b829a0d37b0dd24d5c2ba8ef90d3e1a5c3739341081e3d9c16f92e09ecf16147b35341a6f61ba49ab8579097a0234030937701961d343a88853108a1cdc3f3934107f54dde77c937b0dd2071c97182df24a746b4777472d8dd24dec9ab85750af23be404680610d2e1a843969377059e4b9c9c78f61254a4e4c16293970196494c9c88f64a72f06840e392c71dde4e561ab839ca4a70f3425e80610ea221143f39252a7274c3c37485750af21a5c3508f27272316141ce835709b54e3e16786e717014e2616893468e5b4d5c9be8f6108ca02349c4806126f61cb410ec4650dd215e425e857500c208741e383cd271a4a047c18400a71b1ba4373938b813211129c4c2b7058a0b2499e8f09012e04049c3d23101bd087623286e90af212f42ba806107f6100c20785dd04394e0e34f86970bc54dfe15f82c91e153be69bd8ef901d2038c0758ee906d24dd29bcc06d059e037a739c6e9235a39ca774c6e9235a3ba29bac6e9235a3b9c9898e729e0f3cdc9898e8c9d0b3a1404d8f069ee7103c2058f729df30da477c4f83881e16147c1535788d64dea9a0c00500ed4ade9409340a55f17649534f8d881e3e3277cd37b1df23cce37481a10dde3c662258f07a35a070277cd37b255e4a9478382cb03a24dec046806101961d4442287e71df24c3c7988f2f261e0f3423580610dd215e42ba84bd07f6103c7994ef99e0e4dec95b8ef90a7a3dda77cc097059602340e8806101961d44422878b0fce1d3442987370dce3be478b9281048a091c0fc800f00060d1c1a4828d080601cc76080d9097a4dd277cc08d00c2032c3a888450fce1ba41e69357007203742bc8575097a0fec207821d8b0a3c6201cc0970e9e215438e874d10a61e0c39b808d00c21b9c144828d051e006401581f9040a3be401c801100e608740838167066204f474a5357879a025c03080cb0ea221143f386e90dce177420184bd0af2037414681f924854cce0309378a56f0b2c04681d100c2032c3a888450fce3cc47848f2f00c21ba41e685dd0806) (q (ReplayFast.packedGroup 6 0x7ec40b878f048939c634b847d0d3e17b499e8deb000a018437486e700723d4404c8445005a0f1c1e892271dae3b8476f91c30816119437f83fd14861f9c42287510196038c2258e709ea31a5c23e869f0bda4cf46f5800506461a8c35092a51eea48b4079836709be0b34742808f2362182c9408f851d821bfc7a851b18dd202540d48103245a001401c8ec726b23c7c1a481531d1b03a40718e8c9eeb1a5c34f85ed000a3b847668edf1de6040437f85dd012e0b3452080de81e71bbc37480f29de700149a54deb9de6037406d847d261e3d7491686e901ae06a401593831bd53db675992eb1dcd3d7600283231dc24d1c8d84ef3800a11ac06e80d706461ba43738ef31eba3b640d4802b051a3cbc30593471eed3bce06e93471de53d462628dc29de7001401c847d267a037406b83230dd21a8c34b86e71ea248b40d483670056040c087828d1e6603a40718e851d1a182c77981ad1d0d3a1634b869f0bda3cd47748e849ea3116c06e80d7000a0c8c3738ee11d9a3b6c8d8809126260a3473881f901c64cca799c45b000a0c8c0308f33011e032c3a888450eca3d1c3058f171d823bdc7524f4780c23b1c7548ef71e3d3cce22d80dd01ae018403781d91e123acc048834901964a0c9614f2b800a3b6278cc1d51d8e3b04783c60b1d653bde1a4929e9d1b3bdc0d68e8c9dd33cdc2ee8f089d0b3cdc7848eb31cef1bfc1a48c869ce713149a74deb8d461a5c1b0825481e702540d4801f021e03cc06f4de7806e377e0b5807281e703cc07e81c49b430fec5c0d26b0e6d11f62368b808193001437486e71daa3c9c04a80c883b3001437486e71db63cc4064d299035100e60ea81d91d8a48b476f40058072038400280c91cf6024c05b830f85be11b49c340c9800a00e407492ac800b00e4075830f1b420c3c00280c90dd21a7c34b86e71bce0b3c9a3847d1ec23d947b1860b0bc617546ef4de7861e001401c80e3019211f47408f6108963d943058cf59e223d84374869f0d2e1b9c2f68f630bba377a23ec369061f001401c80eb019203a4374830f1cf63ba479e8f471e42024c7a28cf50dfe3c2c23e85d71bc911f601c80eb061e032473d80931e4233d434f86970bc90c3e01c80e3019203a434f86971e0e4dd477c830f261e0b3c79a9347242a178c2ea933a861f00e40718e7701d24dd40648f07000a0c3c9ab86e90d3e1a5c2ee85ed13ce379437f932c861f0014064869f0d2e17b499f85dd08221ba43738ddf1bca348c321847d1bcd068e1de8cd2819311b45c0803901d636840d14039861e39cc05b8e730072116c18786e70c7e0b7c1cc839d0cda19a41cf83470cde37ac9b7825301923d9c7428e8b25ae3c6a745c06123b93a167a0845f1e8937ae16f863f1bd64dbc798845f1ece3cd2739ce851ec60da47394e859ce600e40d086ef0dd2117423183691e323da2669d32119a539ce01c8e7324663d842328e849ce700e41878deb1e5e118c9c28f331e6937ae22d935e83474d7c7904039861e00e405b80390dce0b7c1ce846d0cda094c0d147f18cde0876236866883474b9401cc21d1eda08740d18f2b011a01849a4830f00724c3c9a180cb0e9e21543f8874d10a61d0c0028deb1ec24c547b2844b26e63a026f5c369043b4d5401c41a39e5602349a4830f00724c3c9a186e705ba068c1b4846d0cda173c95c8f6283470b7498786e708da19b42e792b91e5d00e601c8f6d00723d8c01c8f1500723cac04680611ce64cf4065874d10a61ea49a4830f000a1ba437586ed0dce08740d18f811d1637ac320867f1bdd3a2e3229316843b00e479741a3812e032c3a688530f521b9c38d9243068e07e4990828b051e0bca01ccf2b011a0184739933d01961d44422878b00720da478893391ec100e634b8e730d3e17b499e8f2b2692001404680610dd21b9c01c8f111e4e3d8404b85dd1bbe490c6f281f90c860a2c14792368073001473986970d3e17b4795808d00c24cf40658751108a1f9c37481a31e3e3c2401c821d27223c6a01cc0dd08d200e41e68f168347001473986970d3e17b4795808d00c24cf40658751108a1e2c3a688530f524d243738e8b012e068c337923705ee0a3c990828b068e07e412141a38d2e1a7c2f680050dd21b9c7a885dd0346379a7a8c005011a0184065874f10aa1fc43a688530e6e3dd4223929d1f113a2e3748f371d1617741c78de49ce73cac7398f6d1e5639cc236830f26be3cba795c1d1038e4ddc7a84e739ce60c3c994808d00c2032c79583691e213cae3a888450f1601849574e73a6920014046806108da4d6c9708f2703a2032c973874f0816215479587f1088e39cc2159380a6930c3c79d5317870e0bda0d1c1a31bbd4c0637f85dd1bc94b9e046806101961d44422878b0e9a214c3d487370dce3c24793934100ee173c0018663048619bc1c282f69de33d142628eb49bcf1ba43738def1bce191c6f04da186d23cf2187c30f1de23682742ce851ef93bc622d82cf268e2e049524da1861e0b3c6d081d1272e49a49738f509b430c3c167930f00da06843778da1260249a41ce834706ae3bc408080df01260702778c08d00c23cbc7ae82c501961d4442287651de14c066d0830f261e48567978f6d86d23d8a7aec46d1f01368618782cf000a02343748f6d07060e741a38357242a2e047b093010216) (ReplayFast.packedGroup 6 0x11a49c6802d078e0f4476b803b08164d9a395c06d0dce11c416e936082a71ba403d800500c2054c05c80c7007211bc2bc938d1dba12f41e383d1245a134476b8ed91ee600ec6d0807682a7032499786e900f6026400281531e7e3b6478a80eb245a06a4087873e82a7032403d86e70dd202640a98587835200b46f54153a65e03d400280611dc23b4476691c308ca03ac234938d07a23b5c2059341252e002412240f5800a0184238935d271a00b41e892271dae3b4476c8ecd1d9e00ec20580eb00ee1cdc4298787255d01ee002832300f6054c9878ef3245a3c6407a8f7700f6054c9878ef30dd202540d4810f019239ec916932300c202442c392a50195161e0028323261e0bf4030874d10a61cdc2c3860b1bce3a5a2c3c74d10a61cdc0308de71d51054e07a80050dd23cac916815303aa072c01c91ad1d59054e064807b01ea4cf479586e9012a06a40878e7b245a3cdc03d933d019203d479581530b0e11847b0458798ca024437480950352043c0818e7b245a0184065874d0ea2214c42287370eca3d1c2c3872b264e3ac46ef8e948e57024403080cb0ea221143c5874d10a61ea43a1828f000a0c8c17a86412486091c00181fb0692028475782a71cdd161e0308eb51d323bdc78541538dd202540d4810f020648b47658ee681eb01ec0648005064603d49878ef3245a39ec78c8ef30dd202540d4810f245a4c8c952806102a6161c7988ec11d4a023c01b816b01961d34429873700ea3e0c8d545878dd202540d48103245a4c8c002832300c21a5c350809105fa032c3a888450eca11ac2bc8575097a136c2c38e6d02991c6e1d081e282a73bcc37480950352043c081922d254a0014191806102a602440658751108a1d9417e871b0c164d649a78ea88e37018474b8e731e690bf67838ec682a701847988ec11d4a3e14047816b098a1cb207ac07b0192001499e80f5245a054c01c846b1db9054e064807b267a03d437480950352043c081802b0d2e48b473d86a10fc6054c2bc8f510ae9054e03d933d019203d404a922d1cf61ba40d4802b0206043c3f192a500c227440658751108a1d94395807b01924cf407a922d13a21ba404a81a902061a8c34b83671cf64a9417e815318ca0a3c38d49d18d421a5c26f869f0bda02447c48ec11f0a4a0426289d08e3701848d892390bba0e1438d41539e824c7c75a8ef10122054a17ec0f5012a48b473d86e9035200ac081810f0fc64a9403082fd1d0a3a3404792b68fc71b9c06e828d1e6503d695280050dd23b8476d8ecd0fc6177404880051da203ac95c407b800a1ba4236807b1d4601b416e8ed9012a06a406f810f01e93a8e03d846d1e5648b476e80c908da01ec7958095245a39ec37481a9003e043c75182d902064cbc0308f5d0af212f475f8f091d623a5478b808f02d605343b388330ea6032c351869706ce032400283230dde1ba4375842719a646b41e04f5d819211b403d8f2b012a48b473d86e90352007c0878ea305b24cbc0308ebf1e124c9c7588e951e36023c0b592d7250d3afe064807b1e5602549168e7b0dd206a4087932f0e7d3a8e07a80de8e7f3afc39f8ea281eb1bbc07a407b88da1bbc374807b012a06a400f810f1eba0b7406f80f581fe03d40e24f5d88da01ec9168edd019239ec37480950352043c99792e305b20bf479bcf171d823a9439fc34902d61cfa76ec0050dd21a5c35081d5039600e475685790aea3a3e2c384da9cf703a407592731cf50bf61e6845d01224cbc37480950352043c081922d00c2032c3a6874f0ea2214c42a88450e6e1c743b2878b05fa3a3c395ceb11d2a1cac9a74e8f8dd202540d4810f020648b403081ff002200dc747834924790bf637480950352043c9168e971d660bf4784407b88da032400286e90dce3b4476d82bd012201ec16e866d0b9e4db43f1c1cb007246b4764407b879a117406480051da203ac3748f370aea01ec2c28edc80f71ba42bc84bd000a018420783fb0fc6214c39b91ad00f605ec7644f37800a3b3404882bd00724dac76f4f21a6524d0c79042fd82d61fd2064c00506461ba4373847d05fa3b547b08095035200b4064860b1ce33d946f5c4690889032617e80c9059a3c9a17ec47d1bd60bf498782cf01e63d7217ecdeb000a1ba43738e7105fa02642228ed9005a06a217ece7108fa4cf46f580050646018437486a30d2e3cac04a922d035203cc1b38103021e0b3417e8579097a3b9c79b860b1e2e3b0475281ff069205ac0a7876710661e342eb82489e6f48b47988eb303aa3b2a773c0611d8e3cdc78f81d5069249247a342fd859a1ba404a81a9021e040c91680050646018401c8e8d1d963cbc7be8f171d823a940ff86ff069205ac0a582730ece2c6441982fd0f1a323c32082489d971ba404a81a9021e040c91680050646018404884610c163c2474b8eb302d60d240a5876710661d4c06580e901c63b9c0d68e789d1b001401c86e9012a06a40878103245a018479b8f8f1e8e023c919876710661d4c74680ca9ce311f499e8deb000a018437486e71ce215e425e8ecb01321114017802d078e489c7708ecd2386119420187eb102e1e3c97d800500c24a9c7674ecb9bd61ba47388579097a15d423e933d0d2e1a84765922d1ea3161426d4ecba54a00140308ee11d9a3b6c77985dd079a4c2c2018ecb0fd6)))) (q (q (ReplayFast.packedGroup 6 0x9742e38459005a005c20e83f485fb1d7c75c40f59e9601ec04a86e701ea0b343ad828c81eb1a3c375807b245a1a8c34b83670e3e1b7c23e86ef04ba0efc99e80f90eca4b543a88167010a06647aa922d0e56068419182fd03aa1d7c78784870a4a12f40a8876710661e3491e80f48ecb1c7c07c922d25aa1d440b3808503323d5407c92d5245a1cac0d08323012a1bbc37482fd03aa1d7c78781c501660c6406e81a90922040c2c2814b24921d923a8c78700d20684191922d0d2e1a84043842109b63d5437484810ae61d443b2478780961bbc61447659d0a3cba3afc3491e1d1cae03180651d611c7e0d08323000a392c7308e4300ca0b1c04881cb08fa39ac230860b1c9e31949859313051e391c71d80e5007e028203dc07b1da50f1e0028e5480f73d2c03d930f06d23c9203dc07b1da5031602791a880f73d2c7aa807b0a7a0312122ce210be238b20ecc0650489068e04b86ef0dda1b9c937828882a71d4c06540c58dde1a8c34b86eb06be068a03dced300f609ac0628ef926163c0401f8f1100ca11f497a8f611eca023499e86e7012e0b3414681f91ec60f342ee81531d76042c0e780110e3a21543a787e501964a8407293771ed1054e0028e5900f61b9c04b82cd051a00842c38152818b01ec3738097059a0a3401085870d461a5c1e3836708fa1a7c2f680c51e2e3b047c492811cee3e12062c07b0dce025c166828908fa1a5c1e386a306ce1c7c06281d88e3f1a5c34f85ed0dd21c7c78f8f151e3615042ea8c628e3f1a8434b84df0dd214f46318c530bae4d647c043c780f61b9c04b82cd051a00841e385878202111623580de878f11f403d86e7012e0b3414681530d2e1a7c2f680050dd2392c7358e5f1c824c0473341d9860a334a0a9c02b00421a8c34b86a106be05740b2818b09a9028696480a0818b15049a983491e3501ee7a5847d00f60da49a5407b88fa4d2c351869700f60d9c7938f311e123acc1a480c481eb3bec0fd8242818b1ba434f86971e5e17b4774853d18c501ee792847d2696031403d40f385fe037a03dc07b01f21ba41b48f651ec63dec2a08f690aea120495440c98602037a062cf2508fa11ac06283691ec9031606283691ed103162a083690ea233d203dc00506d23962002c07b02a6031416d8399073a0e7c1a38357000a032493492c703b211bc07940c9800a0314395807a800b01ec2c392d9018a01ec002871f0b0e025416d806d07321bac377839d078a07b406f847306ae054c75a81d71e8900162c3807b018a0b6c1ce8357068e0e641cf930f24d203cc00281d908e63d82062c07b0dd21b9c0628099019248b40d4802d088a037495840c981ea031606280c900f60f1c05b473f90661d7a002c153000a0c8c968860b25a50f1e03d922d05be4ac20ecc6e9012a06a4081922d02a6076497581d71de9076675681cd1d89031606481530172031403d800500c21b9c7668ed103b2025c92582d7051a0a3c1cc839d03f249da0ecc00502a602e4062807b0dce3bcc76782df07320e741cf83470fe23a2a0a9c07b02a607641e3872b8e561c7a1e3c07b02a60f1c0ec82db073a0d5c1a38399073e4c3c04c86e924d2161c0d4878701e6040c2388f6d058a3d821e3c07b0e7e4e2473d41d982a6026437486e703b206a4016844501ba0f1a0ecc15301eb032403d80051d9a3b4415d80f5016d054e03d800506461ba40a9930f05b60e641ce839f068e0d5c0ec93690e7e02540d48e7b020649a423e8f6d0ea3182c7b041d980f6054c16d839d06ae0e6498786ef0dd607643a880950eca1c7c1e281ed061d1d963748751012a06a4081807b073a0d1c1cc839f000a0c8c93482771ed91d460028ef31d9e0ae423e8ed083b301ec0a982db073201b403086ef0dd21bac2c3809503524b540818787078a07b406f845b0ea2032c047809103b11d4603d82db073a0d1c0308751108a1d943c5930702951e2e0028b228f0f1ba404a81a9020601ec96a82db073a0d5c1a38399073e4c3c036806124d203cc7368f6d01a6116c047926301963a4401b925c82a701ec351869702a61cfc9168e7b0ec30d8c98e473f81d603a403d80051c663b220a9c07b0d461a5c0a982b7073a161c91683628b0f0014769415380f6054c97783c7a45a4ac403d4153819201ec0028ed11db63b340a9845f08c23d9c76f4153800a3b6c048807b00c2032c93e87511de63b3c42282df0f1649c41ce40c980f60014351869705a20e74431836280f7001437486e700f63b5404a81a9005a39c4002807b16f23b5437480950352043c74f816b019239ec979809102a63c449878f21078e4cac0eb81c924a63da21e3c45d1ec5054e048800500f62de476a86e9012a06a40878e9f02d6032473d92f30fea1ce442a874502a6072477781ad013e3a020a9c0c900f63cf40028b791daa1ba404a81a9021e3a7c0b58e7b0fea1cdc42987610e9a0aec048810300c2032c0a6845b08be12f42bc8f6880f7032400286e900f6054c036930f1e421cac1e381cb007211bc2ba8edd245a162c76443c78dce1ba404c8005078e161c76c43c78dce1ba404c873f0b0e001403086e91da23aac9478ee101d611940658751108a1f9c234938d078e0f4476b840b07f612f426285791dbd1cfe0028061245a3b449478ee101d61194065874d0ea2214c42287370fce) (q (ReplayFast.packedGroup 6 0x39c81848698bae377c8af475b8c620ab2157d0f1084e37ac85f81ff00ca0ae4047875b1f2e0a4c419827b0f2e1e6c67c92c50e96090c1a382af0e9e3eac0e7810b029a1d541fc9000855f3e5c1578f9c8eb701a407b8e67031a06dc21481ff1cc21d6c4348e3f1121399e818829303fe0ae413d879b0e96413c81882af807a0272155c2af0df60aaa6f5cdeb1ccb06d485f4e519ca21e5a6f5cdeb217d398615c929504f5397e1bd81be9bd737ac7f64e59896e363a72ac62f0df93946962927b048537ae21390f11bd607a40c98187209e41e4591834722b6021422a84532296377c20984b70c4a341a727c0690eb537ae21381b91bd5392e23187549c8f00ac08b833f0475390e1f6863923d217126f5c0f100d2024c7aa8f530eb637ac37e83b50dc207da591c40124aa2c8a720c2df01bd1d6e338875f22bd000e14982b9011e2154001875a9c7f18c41584e3d807e07f404e91db04f538ee3eb83a49c670f541e986aa9bd718d43178aec9bcf01cc9288b229bbf0b7c1cd4da18f6a1ec267ac70b23791e163c2879698ab0aec629c0e7007e0a5c42a4c2980ae04f25bcc739257e027a5aac15f06cb1b4c1af435d86ba1a741b2485b848e4acc1fe43c38786450242bc1d324b5001e04880068eb70ae43ad485581164a6a429c0652485213615d8e8a908b073c978484388be4a8241ec08b260920ee0e4934c906f0724998483581164dc2419c2c116a9207635691be80ef018403b407380c201ca03cc06100f101d603080748487019412140a58116029213dc08f04f5069604681a487ff019c1ff43fd80ce0ff204ec08b013910b6048842c87f7019c1fd440380ce100a124c0650491091e0328246829b018c0a6414f80c6053a0a8c06302a1052e031814a88570244215409f8116027a051c08b014510be048842e8d1f1ab4347476f909a1dba403c84d100d1f0642687c09033213440e47a190ae1e82390c8450e411e1642287848ebb21143ae47ef90a64d1238cc8530e311f6642987ee8faf1f643eb47cd8fb21f323ddc7d90f751e9e3ec87a68fff20643ff482f907620ba40fc83b103d1c9642d87249053216c41447cf8f9e20da413c7cf104d203e3e7880e8fc31f3c3f04817902e20d2412c817104920564198814901b20cc406478190661e0238ec8550e391f7642a87dc8d17210c3454725907a1a2a008c72500211c8639080108e3b1c7400847198e3200423a8c0e900c21d42200c06508012c8e085806324f1274604b91e490c7025c8f346e58d5a1b923fcc6ad238d0a9604b82a48feb1ab48e447f181fe46ea2e3c6af0b8d0d06358834086871ac41a146238dce188a12ac06d04a90a3604b828c850b025c1424287812e0a1a144c09705111f9e04b919e8517025c145454b8dd2152a313c6e70c4d1536374854c8a9f1ba42a745498dd215220b1c06b02c505960358164810f01a4043416180d605820afc06b02bd171635785c48b9b1abc2e645c98d5e17222e5c6af0b95189637386248c531b9c31446218dce188219fc6b1067d0d163588344867b1ac419e46df8d5a1b7a371c6ad0dc5154637485508143109405047e3809e47123d2c06d23111e4e0028e668f1f0014732478b800a39823c3c0051cbd1dd60028e508ecf00147274765800a39623b0c4550df91d7e16f92de8eb71e4c13d47538c721bf23a8d30900e51d3e035818124b11d362d980308e8b04340aec06b02b91cae14e87298f6e1c7e41d87a48dc311548da46dd80d6061c0ae468f8a2e1b2c36e4429852640c2213d14122220f0e1b4909c87771dfc0f143238b16472a17ec5750aee12842a741a9a3fe1dd207ac3c30dea0eea065d0f1069241e2050c0390d461a5c050922d0ec1028601c82d1073a0f1c01c92690dde070407c80390d2e1a8c1b1923105a2024c06f8475255101ee3e787f880733d547a5842900f606ac0d6809103421a8c34b922d06c20c8c37580f50dde0ef43a28cd3084e00e49878f211d72018c0ea80cb04b239d477f8e9d1cfe010c07380a0819703d479d403980f606843518697245a0d8419186eb01ea1bbc1de8cd3084e10a43a286e9012a06a40818017035a024434786ed0d421cac17e932f08b246b48e880c5083a00e437084d902ce07ac75c814b0ece20cc3a980cb0e3e039c73f471f9e8a3d0c2608c5518b510a67a5807b01ea0f1c04881a10d461a5c916836106461bac37783bd19a6109c214930f04b23c8438f8f211e763bb40ea806301da0e8494592388e3f024491692910e9d10a603d80f5078e10a43c380950dde1a3c37486a30d3e1bb40d4802b021e071419f80b30476114c2e244298dd61bbc1e0922d0d461a5c1b3809103420c8c6698427085248b4395932f0e9e025437481a90206043c38f8ee51dc63a441a481fb0086090c00887290f1d1c7e37480950352043c0ea932f245a1cac38f80ed0742032c91c874d051e214c632877b03c605a474982911d2d1c7e3958f0b1d323bf498f81fb24ae1c7a3a7d22d1d5a3ad475781cb01da0e8491c828f052231947594745812206ac0d6922d000a1ba47288e3f252638ec71e82bd00c6075401e8751013a1d1442a874f0196117c8d68e668ea30014147829318ca393a38fc10502d2052a07ac00501ea096c72a447d812a161a07ac07b01ea025437481a9035a1a3c34f86ed078e) (ReplayFast.packedGroup 6 0xff472ccb8100ed111607f84449ca300ec075841700ed392e2d686209bbf00ec20583fd170201d22b7c56f164712842a44aed8c7a11623cbc5ad0cd11d2e250856b0a91167e316874a855f0a440fe8e6084874444157859f048603a485f8aed2139090e84e8e590b3e090c3cb8fed0b3e43c4157825d1d6a377c5918e509bbf090c0b3859f01c2012c04382af21e206ec22a82d11bbe20cc14784831cde0c623cbcfed0f2e1084735479781c2059c04380490f2d37ae1d881f68b3f427472c859f21e20b04032808f0486059c6f58eb31cbe04340ae915d217e0d1c0e68e4a9cbf3a9416081ff011e397a759c1671d66001475d90be9d8f11ac2bb4ec1816607021ddc66b077619a23a6c5b50e993aee0bd816f210e161423582fc9d67043498c90bf02f6456a752c16f20f138f63178eac9bd7413c0ba90be8b3f39647f690f104860abc84e825d058237ac75a8e3d0126167a728d0132166431414a8e509c7b03e471e4e5fa18a431c2ec81d31d4937ae12e82c11d6a0b442cf816701f201240438deb051e397c24183189cd7413c85f817722b538f60b3804b010e0b0485f81c71c79399616883188b3f40c42cf90da9cb342741578aeda4d23ad2200c37f0679090e888909d04861004071903115da090c20080e91cc9032e065914095db090c20090f1055e3ad407490bf209e0b4405d83b11cd61cdc01b807922a6102c57643b787720edc37e4401a13a090c87882af1d6a100472c8fed0f2e012c16883b1031a09740db8ebb1d82043475983949d8302ec81890db007e0a543c280c50b7a420272cc4011fda01440dd8e59021a060c12e815d1d670d5419e813c9cb3115472c83ad1cdf0ecc7aa8f530df9100620092690f2d2c8e07290308f2f40c407290be8803038405d926901260b440ff8b231d6639bc147827b0f2e4b142008347060a0e52737c2d108f206fc1d68318964741e45918347037e0eb41cb4e6d8d321b7a1e1c3250679090e88890f1055e090c1e1909d1cda071c1688e6f1d82404c01a80730e6e49d49b284009d833b1c737ce6d24d2024c0e981c71d82431c0358eb09cdb39bc7368739257e40c401a809e9d8f0b4416083b11cd61cdc7364e6fa4d23b1c39b873d0f0249d420083471cde42fa763c07300762bb2762c58b03ed3b0e31786269d731ef41d14243a1e20abc1e1909d048603e47f642439fda3ae41214ebf8b4e171275cc2c11d71090e75f903100d2024c12181c703a63ac4863424380d20b4404990bf0582023c03280df08b6090c1cf92609d83071c0e790609d7f3afc81883b1030e07dc03482d10126012406f847b010d090e16081ff011e019496092c504853afe83c8ebb87620b441ca834716453ae62cf825d21b53ad61b491409d6701ac06f467d806a3a4a33dc67d0cf61bf2758c2d10b0d3abe31a86fc8f0b07f413d8785043d3ab633586691d5716b43134ea987920fea32bc65701bd0abe157912c9d4b118c4294ea38f9e1e4274fc06b0ebd3a660f28e97813e4afc3be42af855e444274ace3307e921a615d85d70ce2194a3cdc2df239d1d2e2d38626884f1d743a343bb8b5a17a2157d0f103fe0aec157829304f61e6c3a580e701450abe84e9031055e071c076808f21e20aec032842707763fb4434816702ea05ec0b7915b209e41e4086815d26320d1c8ae8e4b8802392c8a94869838e03b415d8453229600ec3a88073073e1cdc93a8401017a0d1c4344e759d7a0792576c45322950eee04982af038e03b487882bb084e03bc02483bb02ce021c5768e3d9c7a01a4047806520f204340ae83470802491c3aa845b01be0b7c8af846522a538f60b8842122b50eee15790f11d2a38f474a90f1055e06ec07782bb038e042c0ed8427027e4a8c076808f00ca0eec0c8915b1cee457473a87ef0ef6160c0f24e759ea6116c22a8e749d2b03bc5764e3d81de0eec0c190788b3f0a5471e412b820e00d407181ff011a0b0403280730e6e1ce493a8ec30e32493420080bd04f61b142cf829506d604aa749cb7900e53a4618f836c9d1b4bdc8fc836c9d17176481b4e8586661ecc3e983a29d0305348e980109cf703441cc4e778b0213040f2927f0299399e8ef81d89ca317644194a978fde499a1ddc049010e01a404980ed057209846f5828f08aa120c1dd8a971ce2189c2d98e4e8777071c1cf8e7b0775393e099822300612bb602482af01da071c0ed90f103fe0ae404784271cbe39dc728828f052211540df86f506fe436c7388aed02ce114c22a809308b6393c8ad818b1cb3399c83c4e4f80d2037c16f867f209e452c7278e589cff12dc0964e5183fe0ae4728827a9cf74b146ef80bc9cef43c415781db1cbe0124043842104c237ac1478455090606fc1bf8e71152e456c0bb904e95db377c4294a97952e0bb45764e75a3660bf2739c14d2636069239fc12d0e7e0042738c6270b4e16d411d4e6f83c60e7c1cb4e6d80e600d48184e6b83fe49d4121c243068e0e52733d27b1645392e9238e4a855f0abc03782668853081c11d412b825604b497b84990e4a1ec2157d0f1055e10a271fc2df0cd510a62148dea855f0abc85f4deb9066377e2ec9152855f0abc7f680f1084e024c0b390f100d2012404381b909021154241847503ee037c1da91e905be4bbc31385e70dfa48ec7c348918056057a157c2af1bd6))) (q (ReplayFast.packedGroup 6 0x49ee1c0863d01660ac21f8c3e907e200c293cc38b074949de04c80971d5549d68a88ff308164562939cfc721da102c8775271a1c243c430590f69e831b248d448239e82208a80fc22b068921f6916887c913f035c06a8099012e1a64364926290fb21f444f89a19422155c4de4911852e407a44fc89f237e268448889a49343227c8df85570aa6268244fc89f138e155c4ce49df93be155c4d0489f913e156450a891d813202542a6489f923a0dec25e870f1146035c06a839d0aee0efc0f4889ea0df1b2436f489f812e02548509145071e0da444f814520dd285650a89df0abe27ea50ac55b0ac22852937c14520f946a638786de923b48b448e51a78a2646a243ec87d234d49a60f983c4a4cf02140ce52578132025c2cf8093005200543179256a3db0e3c77251a7a45a269491e89118aaa277a43ec911013202548ed85570aa621f44d091a7237e15342a78847133a1564249880323d9476e049809523b5498e31386290c5619aa930c63f0e05497611985c6a4b7140492cc127242d495e22c848107e9494e40f87b6a49708bc155524986f2024c04b830d2429490e0498095038548b61bd8093012a48b291ec0d7013202548df85770a99247648e89118aae244291dc31725ed48e614a8291205148ce42490d58f664bda80bd01705264352918c0d501320e7401c522d83e2070290fc6c723e9485631b82b0a42309cc1b9860f241720bc3e551ff871e25aa8f7c0351cbf117472f51e58d7647928f3d1ef10bd477e8ef834ea3cb0d3c36d91df8e6621428eec25d07893c7e3588f1ea393190c85351bf813202548ddc4a10a9d228e012815d027e024c04a919f237e47248ee88a30dea46ea8eec02502ba03540498095072a476e1bd81e90381473e35d8321066a36841a751cb934213e44ef48a391460dec0f483bea393024c04a86fb237746ec0e048a3813200e445191c58d624842451c0990072472445183811282472c7a486fc9283024c04a81eb0381228e8e491cf1146250427c84fd129a120449d48a38d760c840498097012a0e148e2910f205a0d3c0ed87bf0f8206f43d987d502420e8c19a82931145473e48884f909fa2474240890aa397472c27c8941070a24428e5c94d070a24728e4c097012a471e84f911306d2450a8e2c6bb0642470e1c291fca37f00940ae919f02ca03548df86fb0dea0e041bd837f072a02640498015012e46a4499896711960e14887902d04e60a545258e7121b146fe0498095236246ee3a781c2a363024c04a81c0a3531b2c8f8519f812602540c281890379463e3b7885e945f0de451751898d96146c905514ba4a2052a896c20d041e1aaa888c09108be1fba7c8c0e701da3e4286dc1390689431e35e8702a18b0b3415090bf840a0a12859c7d30faa1ecc425918ea13b013404350878bfe17ec6a150818bea17e42f88d3aa0f3378c2aa8d8aa0c315546f6485990b2211a827c5551a4d40de2aa8d20a06301ac26e50138b3216fa7b6c05b1d293b8e771919086a71b2c7b6434b86961a0c1a94f9d8a8210aa3cec7cf0f393e5e5bc80769f1f4a147c4c749013d3db62898f6c9f0f4c0c04e4f858c72171273fc0451cfd3e0e04b82d701bd3e0631786229efb03ac0394f7b85a20e527bbc11b24493dd638e87388e5b018c3964f7380b600c27b6c70d23e13da607b8193010d3d9e2d786d10d553d9606980d10cd13d8e23285d507f93d7608a81649eab0c941bf833e9e6f0c5c3ea4ee584e6190c8904ed7871e487a768c0b303893b2e75883c4947b14843724a378a42164a517c3050789281e09b833e93d308ac19e49858e1e1bf24aac4a10a9523b63218702917727a44c28a3d0d5a1ba447688bb1dca1bf245dc63d11763b443798a2f146e23b4045808f10621e9c14d8f371d960b8c4aa8279140d28be47686e9130a28f450cc6ad0e163aba476c08d0122022c04786fb07020dfc45d88ed063e0dcc3e5871f105e0a74109821914323b5c2e38a2f0b2a184a152c2d905493d4631586fc9dcb1c347724f4781660ad27a2c70b0df93d0e19b86870b7d3d063dd83329e7f1a9c2e54f3d83b6164a780c43b0e9526164c288490f8e3b2c7808a069e770e1c1b84f378116023c76f4f218d6a169c21d85491e42188279ac5030db53cce0ac8f318da6137a521c6d306c126be38983130cfd26164c28a0714861ad436d84f9135d3cbe1bb823306893cae38886fc9e4f02140cf4f218c7e15643804ef7863a0e2c1a749859dee12044c284fd135d3c7e1bb86fc9e370c941a04f1986ee0cfa78bc8290f3d3c5621d854e9e23156490d4f0b8f920c5c3ac4f098ab2152a783c5a70c413c06521808d011e0dcc1b8831f07060e1c476895506fe1c5477fc1f1077d3bf621d85489df710dc2a44ef98b5600c277bd20714853bd6389831307893bce16b83989de3212436d4eef8d5e1d4a776c7130df93b9e77383349dd316ac2d480309dcf1a0c36d4ee59d96281a771ce29074907be0f780de9dbf0bb414d49e993d215544d74edd8f4e0a7276bc5a70b8d3b5618f83729da708141434ed18c5e18e45178a191d6b02440478eb49d97155c4d74ec9860a0ef275dc84b0db53ad62cc861286eb0c841c783749d670b5c1ce4ea580ca1fac95d9247258200240ec4e6f812211843f74e6b812603c406f4e61a57e1f9272fc3cd0822) (q (ReplayFast.packedGroup 6 0x40142c4806913fe3faa3b0c58d0ec1469e03691538d9e17a2802c417200939d60b78e7500e5426e2c79104a00b162499f4ffd8c664a027c8c7fb09753a96139918a93bb01ac352869909bd19f6322838b218d16262029301200a162406d80cf00da01a41e3844708a63a94826902f0cfa12444ee81b3267527768a98559213615342a0899f0aae2772400c8010f760ce233ec0691fd6038c2c792d30cf93a96202844708a201a41e39301200a16242ac806b08223e647d28fed098a3a942c686fd1ffa06cc28a8fb50a9a15044e04ea580d2111c7f684532602036c0678491079a01a40358fa503ae01b47e38463078e017c2ec88430fca4dfc21585411f6a06cc33d81ab1fc63e44752517b8d721b6a802d34500d23fac2068fee8bd7105c20c917a8b13162420885ea8f2707fc42945eb8f2617ac8aa40bd858202f22f5c4190b1317ac3c9900500d601a42c4858b1fd63e947f78fbf033a4b1c99e91a7113213f443c50038c6e1bf27e8cfd120054cb61bc82b4a603008c00986af07e94016034900d081a40123c9c5eb00d21e4c928c5851fe13ff67fe934ca0b7007c00986b10279416600f801302790286050878aa01301a47f547938bd616143c94ffd8046004c31c83f48f2710448ab45eb8bd64c0487f879293ff10247f44793941e10144ff85248bd71e4c98090ff141e01a44d184fd20b217ac7e8c4091ff917ae98090ff141e268c27e806920b240343c98069088e402403680691fa217ac2ec8a04a0b310443c949ff8bf24d6a3c9d30121fe283c4ff840500d2268c27e90590a4a47047f592d30f25416687f8a0f269617e45024f9b90921ecc8fb49ffa60249440348f9b20b6036c20c90590b0a43fc50785f90bfe28144ff93330aed4946208932c9077494441d535b8bfe281499989fea67b05c4261887ea65b01a47cc53018af64cf40348feb21fe4cb42028069267a3fbc0368fc721fe008c00984090bb23fa429283f526664c029acc21304c94d5e2d285c6a6ab084c9a9c06d00d209929a7c6a50d32136a9a6c01f0026471409e534b81b645fc2bb86cf260d4d269378eed03ed4d1e3d983388bd70f3422e80db0b9e15dc2ba84bd0a624cac20145e78bd61a642f3533da67a1044826533da67a4d140c79346a68b10649a25347880a43fc297533d880a43fc035933d02ce14142979346a17741d40b790baa68f41ec0b790c0a67b43fc0358069267a067444c8503268b10448aa533da67a10149a1d0ff0a494d0620b933f8822452299ec40508221e4e25e879300d641dc85e80e9267a426c085883b23a61cf40398035007640bc2299148a67b06cc06d80cf092201b47a78069267719ec13353398a8a11340de53338d9e4aca998c6b50e014cbe21d8620a65b140c27b89b8a55b07ec956532ba71e10aa994c38724354c9e1e6842a8f27036c03486e90aea1e4a991c0cf02ce07dc9644427813e109c0965321827a4b2298fc6330b894c6e1f187dd0e714c5e1bc830d07894b26035806925914c5636691a8a62718ec37e4e85863a3a126efc3c91bbd4c1e06d806b0aee4c1c2ba530b81b61b2c2bb53098fba0f823cbc5e90f2e17aa87fd0ff261201ac26e806d22c2455c83e90f509861b8c36485d9139d4c2606d806b0aee15d436593078942136a963d2c700d601a4982cfef02e23e92964d04125923e640358069260705a47d252c980d64104963c0691f7d4106820816f02ea40ea820d04102d6417a7c7cf8f03494ae60b790c2a4df033c8c0c37b03ed441606d80cf0c6a124287fd0ff2572059c29386cb01b6033c36f870b092143fe87f92b901b6145c2bb910500da01a4979930324de460433c8266a4df036c2bb806b24dd43fe95c80db0a2e15dc03590ff25e64c0c937c92524de273a882c06d21e943fe06d80d900da173c335918121fe175488251818bb2175c8c052b9a58e4bcc95c930325e6036c28d85770a4603648ab92c907364514982930707ee4bea983c995071624e2982c95307162902981c0db01b201b436486df0bd217ac3858796a593036c28d857722ae46a436492fb25920fdc50293018aae26b2964c52325914bee4e192f58aae2662979c0d900da01ac1ae86cd23520e62978c38b24064bbe1d192e78fae2192972c013004218e431e823a9da30e0476852e18f660cd296cc21325af0b8c13152d380d601a483b8feb02de42f279fcf3f06794b46036806b064a0d8a964c96d0aae25f2963c8812587155c43c52b992324ade2ab890ca56701b4957c5a50bd1187e30e861f0bc53a9615d8ea4a55b0aec42951fd839e07448fe52a9823604440df52a78792101c1fd52a583f60b240ec40ef809203bc04352a38b5a18a2950c65f0b5a178a94fc2db27294a7606980d10cd9150e2a192248fef10b432988170fed4a6e03181d70ea94a66251929787b21aaa0c0c18102bd09261608248a52b10cc2b75293839e042c0b48e7285df1774048860b03fe214c0ec88330f220bbc3e78652a523128434186810a9615240d0842506de482c306528f834210942a6528b90521ec2943c1a106dd4766035815f004a037a543ca870be22a127a1c6d30d551ff638a91d88d0b0f7c3fe84bb0d0a1a242df925306691ff63fe8801103e1eec7a142a58b4e167c1528620a50710ec22c52818b4a171293fc6d309a949f6320859d0c19) (ReplayFast.packedGroup 6 0x1b44a1154458aae3372a21c5571c0d510610c87c38f864642a1fc55719a950f636d884910361ecc80984b9067150ee3859434a873076c1d5543789fa4642064c315019150d636686dea867086494bc31d06650f5e1eb9296a863084c9ab542f89ce13e46d4542d8b3a191c306542b8c7e26baa14c69b0a95507e18e941ea84f0c24156542585c60ab2a11c2530bd150861ec85b6a83f084c199541d83422552a0dc6cf0bc54f5e9eb8c129c7738ec4325419845e0ab2a0bc05f12f91f0e18e87c2a82b11a424853a586f24e929a3d3470db5504e2fd85ff177950460a291e4a81f11a49c5540d8abe3672a05c5fb0bfa352aa04c7c91d771ad475d540786f22612a02c3851dc5264602f89909273017c49c540387163b8a52aca551416157c4ea5401805600b414680dd27154ffe0d08ed4a7fb00b400d813ca7f7154c65553f9890a037a9fbc6ad0e1a1bf29fac4a300614c3698686daa7e705649bb53f186120ad29f7c6c107161c0a9f6c1210342070a9f5c6cf09a94fa68fc8e9090431ffc41053e787b20f442e253e5841e08142e353e3894a00c29f0c51509a934be27c84fd1a5d4f7e27c84fd1a614f76352869909a94f6e8fd8702a7b30fb494053d787162e5a9eac0ff09214f4e2388668a7a316949e65397860a4e5a9e7c6bd0c8a1c029e5d3cb1b1d4f3636485e2a79719146c353c9973a0e2c5c653c78c86191c6a153c58c86191c6ff53c38c86191c6c44d558aba157c6aa535d89f64d729e0c4ed0a0633f29a3d34710914efe25286aaa77b137c26a81570a5d4eee2b08daaa77337c47178d531b920fdc2ad917ea76f157487d53b58ac245129d9c5551b953d163568f44a7631a3437e53af86160ad24c2c6ad13094eb62ab88e4a7573b548fc92f6a75319046c6485990b21b6a9d3c807098d4e9618282b4a6874d0c6a44f9b9f36464282ac82f10c21c0a11bc3f3046e172a829d04920aa1bfc82953a38c8a431a9d0c5f91be54e7e1c392ce91a7017c469539d845e17329cdc4f709f234f29ccc22f0b8d4e5e11782b4a72b066420f819492db017c4b65393810a065a9c8c20b05aa0a329b3c4f709f2138c68d535d89ee138c54f534589da2ac299fc30705694c5e1c792e9261f4bb438152c789ee13e45df47f788c21fda177c2b905dd3b5e3608ed69e4318bc7904e4f8462393a73bc1cd1ced391e0868e4690ab039c42a458981ca162280bd239202d3e360748f8c8007039c001484d81d62132958c6b926cd37ae07e8deaa10f041c9634ee180ca4d122f5c4110bd50a9637d82a4946f07ac51b4edb8be2421a187c0ff061d210e0338842907b00d441e4a0786fe281a76cc03d267d3b3e38993169d9b0e2c901481d8e1a20722f6c08d01223b6c76c808f1d9e4c3c766935d1dc21a7c34b85ec80471b9c06c806b00461ba406d938b00da4ac401c4f078c5a3c1a9c4c1371ea91f9e16a87e6a70f014c11d5385811a023c76a538388e60b6406f45ed8bba17b445d538184320a7276eceb504323b7441848e791ce235431a88f30c7217f447548e78de618d447988e711f218e42fd88ea91cf2074473855711b14df6470855511b14dde28c84dca6eb005c01683f4a6e71b441b193718d4e17a29b7c5a70c5a171a9b6c3c907fd4dae23882d90c3a199a124c1ff04914da62fd85f51c214d9e273849509954d9636186b90d7e38ba9b0c5fd0bee180470a5349a686351c3208d4ca68719143218d40a6832ab42fa8aa6a67b17bc2fe85fb1a89494669e90811a6d400e01a90028a8704742a14151a4aa05428aec18b084203ba84dc5b10061274610589d0a007038c7c380729fc711bc2a285749f2718bc2d984390c413df61c0871120053a4e01b8f7c9ceb006c94c83250279199610182548cc7198c06e86648e4f023408581cf0e4d27fe27484ef09ea35e239ac735134613b44cc473589f2139c4e1472d8d261a3426f458d8e6a1c022c4c03d1d310a863c481d8847f0724076872c8297163437e409d839203a401b8e7480bf1624034805f013a052c0b5816d1fdd052e04e8e9300d601a47d2840f20f502762c4812100be4b240b38069078e1014035814b1d6e02720a5c06900be16240b58405078e059c09092c91ca6027606d80cf2136163c9a4849080bf01a48ae8e9313fe1624034806b22ba3e94082806d1f8e394c1e38e93080a036c067805f08a63e4c01e84471fda11741e692510922052c7df809d0ec608fc0e78fb5035e4cea04ec08b00da01a47e380d900be00849bf92bf0e3a4d1421681fb1fae181c7e18287051e0a8404e80e71fc508fe8ae80690b1201ac7d284051d264944082814d097a130c26293431fdd052e01e808b020a072499f80e50e8e1d0c67c87210fde08fc0a552518b1201a48ae84531f2600f40358fa5020a4cf47df925103924cfc25e874719f2053299ed15d1d261624090806b00d2163c2c58fef033640c47f884bf10fd4946034806b22ba3e947498589024206547df933d10fe3fbc2629250a2bb1044749502fa2ca45743059114a013075c262814c9d2740249a090090b1201ac83b816b006e114c81780e31d254d7e29b81a4a6b70bb41d5475183921d429a6c1c901d239d29a5c4171edd4d1604781ff0e394cfe072809ea66718d42e353018da60d9a963c03d025940163ae8772884f00f407284268b13))))) (q (q (q (ReplayFast.packedGroup 6 0x297a530cb2b0a12298255ccab909fa14045544ab99a0e142455c55a789fa1424558557b804a55ea59fcb3f09ce14045314b3f967e13d453055a5992613c465355a388921bf2ad0c6cf0bc9567e6af8abd09e6342aacecaad09ca2b22acdcb4d16ae13a4536559982ba136aacbc40b02fd565635a86b91b8d564e7ae81beab2317c42fd8c089157017c4554dc18d7a3702ac7cb7d0432302aac6c21304bd562e60a85fd177d56262cc860cab0f099c84e8260ab0b17cc71551eb8ac247aaac1c14520f556062aa8bea89671ae4259557faaae0cf2abec38b074547ae24d91eaaaf7005409e924297d315545f45579970e086460a468b8d820e2cabc453384321b04a19952b063a1eec299868aaaf3190c17692eeaaef1afc3608c5aaaeb4b9c3815573871638ec9f755718d9255be386851d23e11226386852123e111de244847701bd55b62838ab4aad713b46ac55698aba2162ab3c5ff1739125e24b8b4eaacb11340e155638d9e1aac84dc5af213555860f49266a9f716c4a7d555f843212caaaec08504c9556ea46803089931afc0a28ecd1012132242cc6b510b155662ab8d66a89f1c4ca274ebba5f23aec42f48239046404aa2ec31d28b9555e111823100612d863688253160b16bc2f4449796c2125c58292531631555618e86c10edd554e369921caaa3128c7b3554f9bf2155c6c1554d810a108aa2fc7d90e8550f631a8458a4a71aeca2f44b3a87a12cc25a9252aa9714042738ac0aa93528c06f55479b9615546b8544d8716190ca2655459e8237f240ac153102a15a2aa1d5431ba11a160938684aa8715546bb5459a8b235ea5a1cb590aaa2d0aa7fc0af03894f169e294ff1c1955062ab8d7eaa7f50cc5a5553d863a049c19a553b8aae3612a9cc5571b2554de0d081beaa6b155c5e855338242084c1a155318a2e1b8aa97c55d0abe368aa96c5530aae2d02a95cecd23f64a5aa2ec21928b92afe2ae855f157d32e62ae8cb8a0ab4154a94c5990c1d549e69085551a0553762ab94dc9acb155c6b254738aae51caa66c5572999480690095259e6e0cd2a91c5571795548600c802b027935962a98d64a7f311d49fc5513837e0704028813c89df544c67e84ef15395456a8a8d1109d22a8aa8fc0d30aed466e8cd86da9ad335a46ba551d8a0a342aa8dc2330b91546625186aaaa2f49343f2551589ca13fc560551389d614145585511827608e41a1550f8dbe46f43658526aa1b148c3fa405580aa070aa85c3f10b89542632193eeaa0f154ca82c5571add540e35e8d14aa031a6c2a754ff8c82380aa7ec6430d821c02a7dc24d0bd153e62f494f784b2108aa7ac31d069d53ce36885e8a9e318cc9ab54ef8c661732a76c12715594c060ac9300a9d7013c13154e98ab25182a73c2350b9953168ad916308c25312a6dd4db299d539627c84fd0a022a8aa2ec72b0665317e2aa855718bd35b6a2e8d6ca9c70fb42e254e18d821c0aa6fc59d0c8e183aa6ec55319fd536e27d84ff1a6553666bd85031a19535e63a84f7187d535611e94d3863a1aec1a64caba9a632aa963d2c7177e2fe427b8bcea58f53549638503175d53565da84fd1789534e2818c92988b311427e8c34a9a3155c2aa8cc8a99f2b7455684f7157953262378576a98f033406b8490a9875324a2d855317854f0602f8874a75b4eb446b5367a98e4d9c9e094c2a99b154c6b554ada98e4d9ca568abd13fe357aa63d4cf299a531aa67cd571af213c468054cd89ce13f468854cb9a02155468f54c9a8b62f124cfc5570aa6267aa63cd3309ca36c2a62d16122c641ec8aa90f3225e444c8ad81d705dd530e6af84eb1a15530635a86bb0d6e321a569cad30aaa2af2a5fc15f06b952f6a0b855712d952ee1198342a9731674320860ea96f17a42f182510cd12f86a5b8bef0ab62f82a5bc55f0aba2f4aa5ac57513b952ce3008bb8a963303c3008bbaa95f2ed43008bf6a95b141c2768503153d46c606681f7236103c60df81c301e207daa07d40f08b152ae17683a2a9530b34143524f846a1722096c12d249e0792a53c6b5242d52963219330a94707b41e054a18da2094c2d285e49973157c65c4b718da22dc2a4fc38325df4bbc38153d98c724f62a4ed3ef07164bba1d3c1db074d526e28d87f8a9331a942f25497a92e35a62ab85531ad1525ea328d749a73525c2fd86011a71525e70c85ff1a91525617682191d09524e0ae84dea92318fc33f540d8aba5032a47c38b25f1523636885b10d55522e2b0855d1b6152260438268a90f0c7490b54858ac236a2a41c5ab044a171aa40c6cf0d55494e9299012a8ff09342d88210a8fb03b4956547b871651e42c1857d074a4b9c9015479871651de8c89403108e15fc8cb9202a7cf18cc9f352458c8e50b492290c6a8eb310c2a98c44a8e72d042a98b42a8df51bc6b75471843250e61c58e84a7f70b8ca1c4ca9a7f632a26b6cd6d0aa635e2a37c5531af551b66b285531ae151aea16924528c151a62aa8cd0a8cf205c3f554658aaa155c6e7546380b60fd2a30c6470d7a1c02a2fc31d107e3bc28c6c317231951762ab85551ba5516e2aa855717c551662aa85571ba9515e2aa8beea8ab1a3434885e28d0b13fc3425453892a1c92a28c55f0e013be62e685c707e63be2a27c3130779494e9298338a89b4bbc9f7544b8da20d8aa24c5a5288f) (q (ReplayFast.packedGroup 6 0x442ab3ac1c508f219d417081e6ace759bc81155dd97a25772b38c63307e6539ab37c6330b4e1714b08c5c7088e5842187c6330d5e0dec38989af23d21bf42e28453088e410c01c81e92af60c3ab36c37b03e23bd2272c4e5196959ae1398e908143097412b80a0acd344a4856836922e958a629796290a49599e52e88fb1196259caff8a4aa05f4e7c81756658b1a466cafe838f1841598e353869906c108461258210acc3021c132565f8ee21ce26e0c6b51b815776af995dcacbb1784355565b8ab2164ab14c1590732290aa5ad2c709ee5364622952b2c16156409f94b48adf15bc06f4cab9a1a15546944bd197a21f0cb144c45988a32aa2d5c5ab044e171ab2cc1c50382043c614548b80b204f26aad48b1aaa374ab0cd61919f5595e25183daab5b40b48018fe6aa331b4ca8c5365a6ca56b211cce29075108a611c8228acab3f8c26e44e59946139466255b986fe07140e081332b71594e1928f66a7b70e1c9ed92f6aca31964311564f84e60a62b26c56b260606bc2c955a5ab4a139c27e8c94a60715ac4aa52db8ab21c12820d0411f7e4c0c7cc528ba516183a3bad2db0ee9592e14883a2ac9314542b58592ac27195431155c985223a429dfc6cf277d56e604a8030a7cf1f9c2f34e079cf607da5b5c55716d52fe65fc95ff1c0d4ef637a81c4a71704d402e5131975a5724b099130a2175724adc8c2c9223441c48890caa1af444c89782932065433e90388510fae585458e5017a02e44248108297219940fe04c903e9e671a9434c85ab1e66137c45193bca0571bd433f5023a7ce11e49c54b218dd22c8280cd019221640ac14a90d6a033406414882972045406680c8293219d591e1c3836e964342847a14b1d963a155c5905645a3763b1c2a64b8b8f8e1ecc97492f71715590e09b81f6ac831a6c2f455af834e56bab1fc2cd05113d0e2508f42ac7b4f9c9c54f339e6649fab1dc2cd05a6188ab1cc2cd050958de139836cac6b43748198297225d58ce895902d052e4362b18c05b0b8958be102828aac5b04540ae562b95de29f4536827327554b567cf8874a087070496a81c4a07f0f440184fad85be0e727cfcfad20863e7c0b7903ea0c704140a64fc1861a0ad27d6cfc11f5a05d48314fc182d205ac7e0562998d61554628562785ae0a329c6d38d007140be5f68bf9205e3042b12c15f06c5588e5f68b5f2bfe37a2622cc450a065822397c72f066537069b28dc0ac4304dc0cd422986fe08a2b0fc37f0d4e4d3c503833f02660572a64d4c90a9d587616f866cabe757cc5c45607ac0e2d32b0dc6c11ded58661c28c90a96b138426e9366a77b1a6435293bd2969585e91281beac2b0e1c1d25613a3f64bdab08c5a70c663c1c31382052bd9583e9c4832516ab2d541ae4c219842157461154b5841252d4018560da286458437f9162ac174a5c6d08ef6a77315cc9dc4837a0f63fbc89790f3106e4302b04cc2f186a13e461f51df8d6a477c9035607996a36445e795ff84e656ea114c229222a57fab02c6d121421aaaa6dc38729b5580e5e087c31881580616785e4abff04cc19f5445a88a32d2afec6b50db6211c8cb95d0abf7458c889915522b60f342ea87f78c161fda65cc3871971541e68694578aae34d2414c8290c1d322e1c2827319152f46a2b8bd0a8b3541ca2c55f986c657de08c86aaabeb44bc86e8291222557ce1398e34abe31b4c9df502f8aba40baaf7c5c70d4e0cf2af6c6270cb20a121a1c5c70d4e16a42d583432bcb04cc018551d966213e45955473aa3a11cc0d38574a22b0c9c1948030a1430cacaf644d3abca4892266c4d3099a1aaa5c2d0a1222a0da48a24b7fa8e62daa24bcb89170a2dfc2ce8496abcb055c0ca4a6194c2533aad8d5e50cda08240aa95b0abcb036416f95e5006157b61968030abd706c417e55e9abd22a742838d00abd3140427c8aa2a3371ad48cd4cb999723262a8ec47305f944c638087070d7a0e1c676458d8d6a1632861d0f51fe244c483e88372185536e1c78c2c9aab157c6d24acb9aaa2b2aa67d4db299e54746bc55e7834e153a1b8c3870e0a4bb41b855e582aa0d72af1ca1313f2156c4ed4a99937e138c4ed4a9195222a62af0c9bf14b213e450955df8da6129419686aaabab0e3c38155d3a44a070aa6cd5d52ba653629dcd3b91c1d57769d58c18abb705641ae55d99fde400c81955d7826e0d12a6bc6a906bd3cce2978f330a4933761c3930f06e132aea6b8c4e89ef32ac6518cb509ee3372655ccab09fa13e464c55d59aa6366427b8e0eaba713f427c8d34aba30e1c38143a1a28644bc1d090c0a6bb0e1c1b64acb9aae15846b14abf957e2b2c2b08ac089df4d7427755cfa282150484c55cd871e3072ae5c38706da4bb438355c999a2157466e55c78f82217aae2c6cd2b7d044608881130d5555de35a9576ab87034c0fb55c18d9217a2adfc32d06bd079e0f380deab7b070c614818f8382063c0e155bba5ee0e1c9f455b9871e4512adbc1f703794e662d38631273156d608781c0ab670e1c9d155b187320d72ad7c4a90a9556b635b8dc2ab3f2f3c2ab8bf8ab3b08bc1594a99953232d2548ca9109ce2a442808a92a4cf07ac0ac9266994f13d455d4a91994e13d454844ffab3e567427f84e91a3556ae6ca8af109d2371254cccc509d22a62ad4c5551a49298653084fd0a02) (ReplayFast.packedGroup 6 0x169c14581af06720d640188ec72b5d0d6604a80990a9d0ce634c86a50a5e46fc26a934f006215640ad8115072e0d648e341af8c6603847fe85c50b52520c2d3812b2ce216e4a078093015200c40d78339095614bc077936709ae15cc081914d1fde45548b0915b213e00ec1e4854103a606941f187e10ef1135e2f58fd0895718cc2e285a720450ce6187812b0a5e3ff431985cd042617142d485a7281e03bc9b383390ae6520c14586990d4e19bc08a810f035a0d847cf839924460374127963d09560dae55f9458867315cc1cb914d22863fbc8b08417197240ba0d7d4830b8a16a42d3940f012600c434c86a50b9a14bc95a8f33094a19942c3958681c304ac297830f2ce218cca4183eb035e038435285a50b820dac19c95af034e153c2198577094b056c9a7433986d61a6435281af0a5e129419c84470ae64d9c081852f171512ae89491030582135a1b3d4dd29950ce634c86a7022a0ce41b38e7b0732021c180826286d70dac06883012911129695a836b02b6136a1b5c2552cc20c5413040e18256038431994832ce20c3c1f58a43035d0d6696384f729b254ac622411da2fe104480640e18c66171c109812b061e0dac08e863329060dac14580e1061e04ac2978359288e19ea1acc63329060dac14580e12ce20c3c09583eb035e14bc35784a506b2046408681170fc603c437786ab06b6471a1acc3eb094a18cca41836b01c2171cb38830f025606bc012852f0d5e214c85083590d361a84255836111b6095cafc48db87320b7c81580f086b315cc31985c70a5e1abc46d8e7b213a1e3c355835921e641ec8b091551fde176426284111a29236e297863329060a2c8e344a58c66520c1b5828b01c259c4187812b07d606bc29784a502b619ea252c4a510a61b4c26d48538c66520c145867b872e471a2f0d0a12be1038631985c7042604ac187836b01c2047696384f729b2533c53095ff15710386319948306d60a2cb38830f02560fac0d7810f023a046c08a80250cde19ec29794590ae618cca41828b0d5e236c2e79447072e444c8a1907b22c23d64b06808f05860754355865d0bc2196c8aa90f301be118c0ff80e110a5236e2b986330342171c46d960d1cf60e6416d83012b0d236e109863f253a42740fb8f9f157e1634b1547e38daa3d64355467b823a045429784db0d2e1b4c1cb96552226450c16184dd28e657ea1b5c6332c2106be018948b012a024c06695b6825752f4b388633290604ac2e286a50d3e1a9c2d481af0fc600c4104809501320bf448e41af8c6604ac2e285a90d4e1a94a41966f061e59c4a078093006204bc33d81af023e05540ab852528b215cc1cb8ffd17f253049038847232e583431f858d2ba2575461041af825e18cc2e285a9281e59c408a81ad035e16a423c85751e6504aeb38863329060fac09586a50d4e0dac3f1903f006202542a747e3825e56bc0d3811f0a9e055c219857686d704ac2d283eb2cde0c3cb38836b01aa035c1cc866d0aea3ccc292936701320254b06915b213e45842a089fa86d704ac2e083eb0c663be41b5867b8d321a94270936702ae136a1b5c633025617041f58ef9025e169434c86a7290659bc145830f2ce2114c23c848b01be15d41808f330a4a40641b5824f092f05541b1436b892e0dac5bf90cf0c7e076c9de867e86d715cc292839717f25304903858d2336211c5658cb90bf2465c2aa95d119990ce61b0824f073106be2928198825718cca41966f05160c3c35785c7035e025404c96450cf61bd41099667025604841b592c709ee53648e58339070e4e7c3d891970dff14dc90d436b86d64d1c35a945886d7516c46d412b8126025410981bd03b644c406b857501aa0e6404a812b238e0354292919f2c521b4c35484de8257035c2ba80d50732024c04a821311462f4435a9207108e465c09584dd06d609740cd436b81aa0e6404a80d70aea19fcb34863f142a575448a412b837a1f8c0b38b852cca1ad4903863f0dfe211c829909920e63f9c887902d0f6a56b41b580e3006a379c139812b069919ee04a80992c8a03541cc80390126009410981672b7a574c0e0867b23ae076c049910b22634b1c27b94d9063e0e1c397510ba1ae57625fccd55288a0e1c8ba47f78cb6506a26bd12922fe461488191830bb20f343fb41aface218cca4183eb0062171cb37830f0d5e135c0d78a438952069c223854e835f040c2238a430a4a4d9c2b981af171745848ad909f08be074c2a081a50ef201ec21583cd22a906be0978115035e0662521c6f50426290c229812f02ae2e2c25281bd08f2122c26d80df0fc60c0413382dd0cfd290e25286ef0dea068408d95f10d5611e424586b30d9e037c18094b50cfe577431f96652c0e2dac8988bf90aa6588a26bd6710c66520c1f58031025e135c25481a72aca153a26bd6710c66520c1f58031025e171cb37828b061e1abc26b852526ce15cc8118a4302aa511c0cd825904ba56c4a624a43825e0e5c01c86fd1486114c0e1502fac064ee25c5c69b0d3a047a521c12f022a066c0cc825904ba06b4b3a44d7ace218cca4183eb0062171cb37830f0d5e055cb3984d72142290c67495f089af00c40ab84a5025e084c145839700721bf422984790cea070c0e285750342046c0ed84d70d56138435995dd205e1b6c42488510fae58545c5502fa05e))) (q (ReplayFast.packedGroup 6 0x3b348fd875892a7252c4a383a914b230844a989d70ab21b4c49789359d9a4b9cb0a43a9875224d487f8a0e926b252c1d489470cee03640368559126a254c36686c90d960e6c62a89cf13b60e2c02f8fd112b245ac2ec90f892b31b2c4a58677019e007c0098523027a07dc964900c92a7275c36986cf13ba40c249ac9350752283a49ac6770abe12f44a583a9128e01b43648a4100be3f4449a852313f2455249ac6cd0cee157c49a84bd019e01ac0fb900d03c2051482f49478cee258c87f86cb12d2157c4a143a992960ea441dc83b0ced0ea633b83a90afe19dc35986db10a21f5c1d28557128e254c486838713cd254e1d486770abe26fa4a3c6b30db621443eb8903870a0e92437c321250d0ea633b894b0d661a6406d86db108e465c1d484bd10de1b442bb890312a625a4a3093cf0b1a25644ae863f0c5618842a9843b128d240e1a386b30db621443eb806d00d601a448183a50746076c17190c2920701b4035838306b921be33b899f0cee4adc359886f0db621243d99297042621443eb806d00d20e1496b83a290df19dc4a5883b8aae24f21d4c94b1d5e0ea44818ed712d10ea675780d9129619dc43792f507361acc1d48385070e24d21d4c6db10a21f5c42387b500be059c0348859132a24d447e8519063a0d3c7fc9217020a0e941d4883b26693abe4a586d313ce27b44a1486f929621bc06781f7003e004c99049f98bb243ca4f8c9430716244a44ed07d25723fc2437c89d129621bc4f6c38710b122764a59059264622724f3c6d313b5252e33b90571296154c4fc494b9296415c86786771d5e01b42c6863f0bce163434680230aa6279c322864706f627c44f687131ea1270602f89729297252c757867709da270482bceaf12961cd48cf81a1219e4eb433b8eaf0d66415c8d3913107061c1442e91c78f8e442a8d3c5571dae24328cfc0db129615dca14513180da01ac1ae49c18aa62702885c31f06dd433e9d686771d5e252c35990cf063e442c806850720a6485a885c31f0d6601ac0348735242e04840f48194a20b157c82b50cf8cee157c82ec67720af155c4df5053824e2662823c495098d3af6035834920f9078e07481e31d7a01d2757ceaf141d3dd633b8f7501b615dc4eb8c211372007c0098899027a14a4093905ca07b06849744eaf92961a6c33b8023003e004c87f930b0e1e1fd48178eaf0a4604f480692c924de152422489849d5f1a348828eaea05f19dcaf1855f0aba2702811c05f1fa1403644e855f10fd3f464b9855f13292466036806912313dd652c855f13ad3abe01191a098ab244c2af893494271f1c1b6494b929619dc509806b00d231540ce92c298ab07a49614a138cee284c4a5806b00d2007c00981670a0e04f419c4a138d96283e33b8a0b8aae26e24a5c6cf0da61b2c4a589dd947623dc4dc801f0026264428c8899027a049c4978a5901b201b41ce8759071e1ec48239057232e1774863494b92964eb24cfc55711ad252e33b86d3256e1acc27086770db621243e387b3133e017c26789550342252c28c89dc940b1c4c75749dd8eb24ba44df81271139252e974899491cb155c33bc677141e23944a58a0493871b4c96849198626099a472c8e5138619dc507806b234e27749a7855909c23152472ca0b140a23947ba891891cb239425e80db0aee284c1a48fd0942701b45058a050bce18fc47284bd0cee283c06d8a130aee466c26084c322ad3f46472806d21de131487a4f9f8b4e18b4a714a0b8cee252c50749a380da01ac4bec6a70d320d8a4a5c05f12fa17d42418a0a91cb23944a584e10cee283c35c86db108e200c4d192b10bb228147ba891900da179c31f8a13071e466a7bac06d00d64dca1d4c0eb01d20ea24a5c677141e12f4035873520f52396036806b20d122067ba80768cef2204036806b0cee41a2440d41725e6246487f8559110119de33b92f3123119de33b90ff0ab2017c4be888191ca270c26284c1028a2204291915491cb145c8184677a1fe156406c806b0cee2204979891914262394a0b852326ee54344e1894b073612fc1c5907e91cb01ac83b467780da01a47cf88e504ca08ac036806904ce0364067806b20ee176450286c919723d0436f867706313e7e19888e502ce007c00989a3027a049c035903d0bb228147a093229e670c841c2834c9de318dc389830d0cfd379e36892d09a5f169403695c0997301b42f34c5580da179c31f858d1425308625e87351372138c5074bf9a25a0a325e8c379272d27ee0b489fa971718acb094aed81662bb25c2c37f2bad2dfe1bb8ef4957f0dfca8842378c7a08da55cc62f250528de3868a368b5718ec2d54181821a0602530c6cd0911290e0e391fc90af023442b49fb8392418a185c30b05f6037a4f4c04b010d24561be89e891b71714a4183f090a71ae477847e381fe4b7a3f0c2d326c519eea9296148bd7169492e45c1810a056428c819a89570cb419586d1256616945b083f1249e42821f1cd2f1a0e140c6ba4339a0a23fbc0b5907a814f029c9d7430fa25e43748198c5521e5038631980e106fe08ccaf740e18c6603841c080b3045e4fc2070c48701c106be1c392ee8257024c04c845881c304ac18796710a5e038400f806900d6033c09e81f712da264402f94e525a90386095830f2ce218cca4180e10b9a171410986a50b52) (q (ReplayFast.packedGroup 6 0x3602af8c501155617ec55255ef8a1217fc55a55318d5e395e68185fb1a1117066c18d950bfa342a257c4e12b361abc35686b1095e170472484832bc2395ca9855e18d5e1ab473455ddab624672724c6af2bba1404af0848d1c922b84af1c5f515c5578628084f92b7a17c456b55dd8d5e576424695c10be255b46b855c19ae6141c55b4e579cae300c2f78c14ab7b13e42808ad89c9357642fd85f11c91470e27c850115b539a66c18d950bde362a72bc6af0d5a54c40938af10bde2b92724c50115d11706ad886910d1a1a4c2f185e909b6094c16e95bc895f1a4434695c1095e09442f444af8d5a12bc2e084b51b15170624184b52bb112be090959b0b821ab4aee84af096a313a257c6ad0d6212bc25a8bce895f048427080852bda1b14ae0959b0b82470c2f785970d5a0c74af795e31c92175c73482df2bc2395c3d88725095e0e1465a55e382ce101401b80790e7a203428784af2bc557be37886ad0dee0b74167867f096a3652af6c1e9033d578e18e86c5010a5704090959b0b82470c2cb84e10d1a1a4c392883f0f621efcaf18351027e136aaf1c23d0bb2175c7bf95e185a6507c13051c38242138435686af18fe1b143588c03063a066c0cf813f03b607a48e18ce4abbb048427080850d1a1a4c2f885f52bc213e4aee84db09aa04fc0ac85592bc6162c0cf55e38d5e31b418e8dfb1eea258aaf0c4832bb1577635786b117e2123460055c1ab82566aaecc6af2bb217d42fd8d7cabb31abcaebcd810be23622ae0c4e12b621a3434984db02b256f645193f8ab6f1a34349846b09a956c6346869300d6136aacdc6ad2b3612d46af55ad8602093c133559b896a1abc6ac85fb0bfe35742418cfc97bf2f7c0938ac8aacb140456155318d5a1ac4575caeb024e302aa92c65d0fc524f6022893caa230c7c1b9c27306e5543631894e38b5a188aa12c38523160e8c1359424a9af0444018532d845e18ec99654cb845e18ec2e345e18bc200c23f0c4730fc111be239846f1c95531601a8958a0cb073c0e381d320c943a616282c1057243a2a60c6fb038152d637486fca9131574998412d820a07240965473871e0c841b654678c86183aa14c47326692e2e2d68b8aa82f18e42e653f18caa392a9dcc09705b21f8a9d7d13f0bb243aa9d6c2c7048d4e5e21b83daa6e71a6ca6b4cef8d9e53ec5828030984f33bc1c78c26a63700ec1e5931b240b038c03b517d85b20a32880d18b070a481287ed17d21fa1754880517d8bb2175c8be498f944e232c10c88fa930f263c4c385f513254d461bb83c4a66b0b7c3345305a60a05ec0b7907aa6471dc40d2532182160532985c10b03494bee1bd81c0a5eb44b414252e185260ae417952d7879a11741fe52d5806a01d2961c6bb0d7230c295cc32106dd4ade017802d065e38ca001c60b00050bde15c82f6a56b43bc1a4913ea5671b343715287870218c49fb5283822a057a937c04b0279497607b81f6904f37cc6be84f91c29180e2eb92a50f22209c301524fa8ce194a900c633135d24963168924a3fb018c032835085433b8415051e786f20c141de86f30559472e0868160a38f049c97051a782b206728cfc2dd0cc9463e24a92530b761f0a898c1e906f63bd2882cb052142554a87cc05b0475433e32d85e4a1871b2ca984e6d8466417419e86fb0dea39b42e3505d8d3a1a9c36f86f30b8d3aee2768ebaa0b344540188131067d415e2ac92f0a0a708cc2d2833d0df6171a818d18f0e0940be3748f44967f2cfcacd4ff98d62594a7e8c569034a1dc44084f8d8dce18bc4c24f75871e31b275ec5c5088e57b2757c2530da216b42f24c2186ee0f0a54cc37714b308cc1e1444388861522507c25304c1282e189871329e219fc2e3846d0b4e19b416e826093f30b7c3f149f19e824c543d2c7a504c1085e10b92f693bb07a407a49db80b640fa4ebc6c12c15267e66a89698aae32b24b1c6c123ce480a4aec44509a9028e22e80670122073c98892bf0145011e1e58047002125660309350929700dc08380e9034a597c03a494788c64a9a4a1c45d079a0fea144c107038e0692107c289050a083c31043b58b0207347c643af876a0ebc37e493d8792101c25b83e0924b169c3114913a38e1f4a47ed0f30692450a47bc23b04c52376075807690ff1ae490c43a9a5f621fc49e84e10cee45ec423919701b615dc46e83a920b92376270867701b615dc82e917b108e465c036806b0abe4be42c6915721ea0e0c31f85d906ba179c49243a980da157c1d492f890ff23dc4eb90ff0cee24f446e894b10fd237647b88dd20a623dc4eb90ff205e23744ed80db0aee065c33b88fd2352244c18e894313e2480247ec06d00d60d741b1831f07061aa42a581a11e160dba47bc677128e23dc47e855f21fd251e33b8959128e059c7ba4959a20a43fa4a9c6bf23ce4be24a3c9470cee282c49e867721fe252e2919022928f19dc44c900d21fd24f682e80db0aee19dc97d855f21fe30848b043a99d7a43d20cbc1970d9643fc817869b2616152c0d086770d9a31541d4858112961b5c4a38a9925d21f1c3e99614832f19dc1d4819709f2252c39a893d0cee0ea40cb84f909c21b4c81885592bc2243446b806d00d24bc496c952a832f0ea4270894b0cee01ac034894711ee254c0ed858103c22264610819714b2275c09086d3125e) (ReplayFast.packedGroup 6 0x289c7b48fcf1f72294c2e7802502ba24cc04c8093012e02547ee828f0556084c12c822b0642032c43e88fb12ce0ccc1c287b7227e426488790eb103e14f42a8901310653f7649988cb10fa259c1c28fd585da44aa7e9c0d507293da65088a271ed228fc04289930bfa294c7dc8fcf81aa0e727dcc097171624cc049887d12ce29741c58fb904b60964155901711953ee6360838b149616642f3863f27de0c8442e87c7105620fc95c95890a7a124c1ac89f69f631a749b84f698be602144c94a1194221c2c0498015012a3ec404291bd1ed206440de4fb19422005406680870e1610848de4fa981320254a804a1194221b948de86f302561074a634a11819a00545088521103a021a4dec243137a50ec36694350e1a1b8c508c421298d26f651389bd14a617bc51f86d104a60d5a4dec243144e297404c80971f521b9c3158b8b0c4a189c51f863f0d4e17cc35e8993010a226c7d889bd12ce121c50881e12ae926f6042889b0126005404b80270626492424088cb04762844210901909f626f27d8cfb112ce3ece3898f1e9f6303541cf83991f7209642004fa98486297406b80d5012e292c7d48fb1070e3ecc1928915119609cc7dc8253147e3f2e3368fbd8c8e44827dcc0252c1d3ece04b8093002a009c4c7823b04ba18dc1c082b0931f024c04b898f06120aaa4c7c0971196263c13990cc9f630e7c7d7c0d507313ea65258a5d01ae035400a8097004e259c1899249119609cc7d4898f0476283c51f866d0c8e43427d4c96704860ddc5bf920f0906475a50ac9f70aaa26f2124c097012a3f141b48fb08487090c12480d701aa026404b8fa9147e291498a839912ae0e1c7fb943b0cd6285451894350de618927d4c24304923fac2ea8fa90be617bc8039315287603541cc80d70cd6295c4af83871ff53ea606b80d5144e28b498a839912a20e1c7fd943b0cd5090e1248feb1f5617641218fa9146203541ce87909f53026404b8fa88487291449386c101aa009c12a80d70132024c0448097012a18fc3368607048611741ce887d12ae0e2caba8f951f6e3f640e380e505821e4a7d5c0d5004e095404b80951f8a3ec41ce83691f913ea631786249f4715544b74811acee20427d0c0d701aa026404b92628f23228c06a802704aa035c04b86070cda1e4450a8fa10bb2249c1c78a449f433f143058fd4942b3f643058ffa8f230354013825501323fdc7d58fcf21fa0d24493424981aa285412486d107390926124879106af035c06a879684933e841ab8249027e28547f580d51f461a9426f839d2876026404a89f713b21314805853d1f793e8e2f48791942a03543c84fa1942a035404c80950a9e1a6c35285e90f23094c1ce4249942a035c04c809504920d5c8df85770a9e1a6c35285e3090e495ca144551879a1174204932b07f90d5e06b85752cf2289c2438a530bfa12044c94249942a026404b809504923ecc7ee8fa31fbe15041ab42499f42092404c8fec86af03541ce80d701aa026404a86d106ae179ca7983bb0d4a154490489f684933fac1e6845d142a173c0128fa90f2210ac3f992bb258a100c1fe84bd081205941a3835704923f2a3c8c3cd08ba173c01280951fa605947d787910fda0ff42048fb90a823ffa7e9c3cd08ba173c06a8095097a59a42014fa99fd60f3422e8a150b9e035404a8fa91fa610141fe96698fd6491c7d7839c9fa700a400a83f49f5f0d1c1ab82491f6215047e94fa9879a1174014801508561fcc95d83fd080a0fd27d0c5cf1fd602640148015012a3e847d78fab0a82118c1e6842b0fe64aec1fe840508120fd47d44a15942a59a2b3cc0d70aea0d4c2bc4a15ace62852421c3cd08ba15049958842acef4dfc2154a158d92035c014938d01aa02640498097012a1b7c8d486f30dea1c3438592771d5a0bf49e685e70a9a228c35284df2cea095c1588a151fb23fec7f286712cc12856b3b8a1512d6322e64588cc942b0254b3c8a1506d23ef2b3cc387128959de04b8fd6aceb03540668093012e09a41598318ace71b24b32566994ba59a4b37c6d12cc959a6499966710fa259ab33c38b1fcd3b261bc8ec8accb094c2f486a706bd0a8616081ff007e0a82b30c8c504e6291a7fac3691fe959562438eacaca7289c2f985ef200f264c2418a529f9b401c2eb8fcca00358ac04b8fdb01324004803860b14964f445184ef98c723be2b28c02f005a0cbab1ec22b17093d1631b8f44aa930e04aa4456d886615b42a4562b812e02642cf562986fa08ac1565575870e55d4b0a4f278a323c9ab11c0f72139584e348868d2845584635786b12c1b56445fe85f51801581e9bc85e4829f04140a7480ba4d6202aaa4c30b2a91580e03c8b819702250a7a3c30904263d1aaf7c1f10b2556c615d81d8ab374afc76c55318dee0f7422c530183aa418a2e0c6910dee594226acd2b2736340a257d59b095e1704af79603091613842e095312c0e56dcb0686b10d5a4b1c27095b10d1a1a5437886f70d26037c180867f05ba0b7ca6c930109b61354b04813f0ab20c741c78962ac1b1abc34886f7012e00540148093013246fc31383f5281d581e35784fd0bfe140c6b855ef895e54c4af795e92c0712bc24385c0abdf1abc27e95eeaa6354c42068f4eaa631ab425a8d0a8b8354c425a86af0d5a1702a98c6af096a54c42ff95fb8c02)))) (q (q (ReplayFast.packedGroup 6 0x25c90a48dfa3b60aa244dcead0c490aa6051818f1266226c012815d01aa09d44b382a9072a0e14466d0b902de41ca154c96711f624cc44d802502ba3f4c15481b7070a41cc440c16b20910aa692181211412297213ac37b2af5063e466827506ae035404a839b031e25ac483838f2131063e1ab82a90d921b7c0c786f50e1a46c2154c35701aa23341cd827500de035c00a8097004e025412a826704ca0b8c109888105520c2411d962b0cda15441c6838719150e3685185d921210aa6466835700de0354013825504ce0b8c132821311020e6c13a80d7019a026404b866b06320aa4312838d14ae4e7c47a488191de220452248cd84ea0d5c002806f01ae035404c8097012a1b34a1a943b1f5e599437986f50e1a3ab4b3a82fd0c4a153446f88cd071a291451883872391233604a89f314ae28342ae838721490e362f785f7071a24045268a2d063e1674320822f242223321c6c0990126022404b80950c8a425485390a9202242ac161838d08ba038ca6248df812a25ac4af8957129a2524322855d215d09d61ab80d513de0e6413a88df0d9a50ec959966512be148c4ab85f71275237e4b580d50732035c483818f071e1b2c7d48579128a4ed44a4427581aa27bc1ab839901ae09d448b8387031e1b2c7d4857911be4ed4471491784ea27bc037891728764acc5308523298d245e06a83570732035c04c8097004e063c36486cb113e3ea412a866d0af2099c13282e3042622042a890fd06d23a1487d8541122d2206a1c8926831f024c04a86e30dbe1bd40c7427593de0d5c06a839904ea1b34a1d92b32cca295c2918a450bee265a13ac0610132024c0448097114624dc1c29141227e41cc887902d082211741e681cf0216038c01a888104ea25624f7c093004a005404a89ef027a06f2504c6c10eb219ec3d8816f0f6a3bda4f7c357019a07dc67886e48cf70c7c33d4357a62a21f213bc6c924120d5a121c63913dd028e051824304ee50d4a1d86f30e1a27bea6388f187da04aa45ac27313dd1e4645a8553116515463c885d70baa438a13bc2430aa20a8413b962b01ae03545258a3f119623c4139866d12ce035404b8a5d0732191c1c3912091e3090c2a882a1119658ac525809704e63f5c12185510542232cb158a4b04e609dc51f80d701aa024c04b88f104b226f43338a530c824434812829721a126f63198a0a91e3090c2a882a1119658ac525827304ee035c06a88f1125319b490048f184ee28fc121962b1496035c06a80970cce294c32087918f2244922a8c2770146090cb1580d701aa025c2a8931506260c145258a3f0cce294c46582730c823f84892825b0f231764872455191e2090c051879104ee207c18488cb147e58ac525809704ae0974139855091e3090c051879104ee207c31985c710871a941ac8a14903f1e4451f80d5019a0c64529863b045e17dc2e683ed13251e4606a80cd0126025ca1a943b0de61bd4ace831884ef028ca2482428147090cb1580d701aa028c13b879104ba096ca78881e8f2321f43c8481f8cd2179a3c8c0d5072a23c449989672cce29722a8cfdb0bb23f1213bcfcf0486028c13b962b01ae0354336881f0f22400213bc093012e154431d8bd1299608bc34c82b30dea1b7c13b455184ba0354066887d063218cc2e38699241209de06a8395004e095449989670aa228fa124c6a70b91028e7e780a2819718e42e340a3848658ac04c8093012e025443e80cb049224cc52589671146210c1c28fb71fb23e547fb8fe51f4e09dc13980e70145092612180cb10fa0354013892911e209544ab88430bb209247e449298486032cb1580d701aa23c4336881f12521c2c319867e903f0354121962b01ae19b40138255103e3f32494c0d501ae19b451c8a45124e28c4321838b1ff523c6b1580d701aa4f4433488a78e1641ba3c8c2432c561e4440f8a309087025c04a8fdb1fea3eea40fc5d91f5514f631c93568197207c45389bd114658ac04c8097012a28241c38a11125239b47b4825910861b7c06588f11f5209cc471853d2125210e1098843273d3da60498097202d210e36083870132084c12c952b2c1644fc8a093af108524a6b158097125209cc8874a11914e26f45048387054228447d486de9423026404a96791166573c8a24a09926e282415088cc94130e14b158a4d0126025c139918b204244243e48297062e433494b8233120126f6918962b01ae035404c8093012e009c04a86f30dea1c3438582b105fa19a42a693d104aa282449b8a57119a26f45264a09870e28244ec88b5117a4edc4594a09812e598451c8fbd148d27661c3809705da3b9489c8a090aba27ba453c87d120e0a8431c88a72c56256c06b80d50132025c4ec870b12d6257c75691ec93b358ac4ad88a704e6256c06b80d5012e1b7c4b586c9071e3f2c4ab481fac56292c49980d5012e009c43e89670542232c40f825504b253c452989bd85da0e141399108903f0a84465887d12ce58ac5258933012e207c51f85a50bce17a4451863f0d9e0c841c2827314ba276488d906d098a572a150c093012e492a121c0d5004e090c4de8a1112660a8451f82551f9e21f440fc9670aa30e149d742a19ed200940ae8a11113624cc04c80930b9e3f3c2a882e304ba096c065887d12ce0e14880913f20e640b487590d9079a050415045519422) (q (ReplayFast.packedGroup 6 0x14ba45fc00d07f522f61c38a7e8aa31c2c2a886de91732c4c1d248b58aae37ea459c575247a037a421c0fb13d1132624a84c8905312dc2038a9c903f31441c28cb68e4f31741c28cc68aa3121c2a845798c5658ec32c867e8aa31b2c76343958d7e540a050c0f901bd00761898268800b00740508004871b0864aff40a18aaa154c1c64005800a00742aa80a086af094c1334005800a1c9c00e4005803a00143008555048612044b742a9826e490a00ec01d05520d5c43e8325072a48a42bc43958132025c04a854f0d4a48f476188b2803b0074154c2a9105100761ab8005012600a400e857913e658ac31c8601281e0fb44bd401d803a0e5437d86390142155c4a0855100090e5604a80990a9a1ba435880050dae0dfc37e91b30e2d0d5e00280d701aa033404c8093002a025c013809506ae530440f81c125f646ec2a783810d4a189c1548319025622cc4218243092208ec1ca841b203122ce04a80990a9e1a9434d80050dae035c06a84810cd2178c4c385f90c0228e21abc357103d210e42184e709f2271a421c99d09da26921abc0050552210c1ab812b09020fb405085570aa328342fd8a0286af0aa400e80d5019a005401386390c7a0e5411d923d03e60d5c18c855107320e1c7b44843812a02643f8854c903f207c414c48713bd207e002857913e618042fa897b27b227aa3c8c2ed220117ae31c85ea814300144db85fb13550076050801c8eeb46448f9918a803b024c04a801d03790e3624389a481430e34050881f01420e3400285fb0c021e443ba85788f231e447d1897a8f2318e44784579800a27cc2fd89e484eb18ec5e840a181420334243827503ed028606680a103ee121c1c680050af21e421abc357000915e606680a106fe07dc35880d701aa00a431c8399271a46d2050c87d064a028431a8579071a00143c8c7910bf6207e4f987278aaa26da050c87d184215e4358838d000a026401280a10e4e3c7c1d7871316aa094c3c885f10bf628e23c8c9e50eeb15544d5472781ae035404c80390eea02dc12c92e2814302841db4579953221f22a8c00514ae17ec5164395800a23142fd88b8871b24742c5923c86af25442fd895e8553121c91e401d803a024c0148025002a009cadc813c84df1bd48d8418f861219fa051c63d234900160c780a3000a0d5c13740058552063c0518005147e259c54c96528553063c0518005073e09bc51f9653031e028c13bc32504661002137c32501ae035406686cd286a50ec9598faf06c21bd4386920f030a476486194c68147063c43e8005014601bc137896704ee255a137c005031e028c037839f04de09dc06a818f073e00140138255014601bc066826504ce08ac18c8487134109de06a8395004e095406b80cd0132025c04a826504ce1c9c115838d06321c2c36f86cb113e3ea42bc866d21fa154487d8541116a22ca137c0d5031e0e7c1ca8005004e0954051806f019a28fc493838504ca099c154822b117a0c64139870b1462227c36f4005831e028c002806f01ae035404c80950b9e09bc1ab86c904ee1b7c129839b0de61bd4386870b24ee0bf4b3a86690a9a08ac12b8791149a256c45f89d9148d1e4606a839b0e4e0aa413987908e4f1c9c8ff89068e4f0e1c1c289368553024c04b872684df173c0c780a300de024c04b82a9126609bc299891510fa232c7e78967070a207c52582730e4f1c9c810481f8132025c9514727806a038c04c8097223a397c88d45338d3a1a9c2f1426f814601bc0c782a90126025c137837d0456238a137c8a31266018406a80cd0132024c04b809510fa232c7e78967070a14cc529831905da425c8849135205244dc838826f04da11741e680e3006a1c9a299c63f012e2e2c5258a5d04e651cc97693ee85530c9412989150bce53cc1338265119618fc2ca85ad05c6084c52582a1ac9e09cc414879e831f028c03780d701aa063c15482a112ce207c42186d104a614cc2f383130775210e051818f103e0a844b3806f01ae035400a802710860c4c134823b2c5624a2421c0a3031e28fc40f88cb012e035c06a80990126294c2f785f7144e264cb158a4b0cce19041399127204a4c6c1f69122903f0aa4051818f0542259c0378093060a4924996826714a6289c12985ef147d0a8615084870146063c4d042a1873e0aa4051818f00de035c06a80cd012e294c15088cb06320bb42998a3f0bde289cb158a4b0cce1904139910c8a67005401386d104a64abc47b42a18146063c529839f05520a8451385ef147e094c42194f2854318ec11782a126ae207a154c0a3031e237c4b38933070a03541ca853314a60aa40b388fb012e23d448082ed24f6232a480c093012e442474290292472400a47ac967070a23ec06a80cd0126025c17183191d0a0e0410988e38c7a0aca299c0a3031e23ec49988df12ce035400a802711c60c241ca83850a6618cc315823b131e292a299c9330612232c1718099012e23d44fb890104e6292cb158627144e16542998a5c92030b8c88048f58132025c04a854f0d4a189c52588ef84e64402471c0a3031e238c46f86fb1266259c06a839507020e1447d8099002a025c4658f69042639c494b8a4b0f6209cc966918a91c7028c0c788df12ce24cc47d80d5002a009c47188cb072a0e147b4821304764a5cb1587b114964b34b3548e38126) (ReplayFast.packedGroup 6 0x32927b4c45f0b0215a2205c40b1e553d4622f8f9c9e8f070402881be9e5739644a14f1d84e652e2789c11327e93bfe12783932bb53bde307920b06d93bb62e28ebf0b52503a76dc3251ff2556a756c71119153a8e3589115271a1aaa747c6cf04a648740ac86a909b539ce28c84da983f0e1c60f4dcfa9b632426d6cd551c1d282650493611b5a17fc2fc8e129b5b4d846d68e1e9b6718bc9974dad8b724d84ac24d9b805e0a1414582d91f2535ee02080e51f1d35d60c888428b933ba42e44d638a32553265dc6351e55322e3738f5091b7236ca418ee907e2539a643c5232565309e94b91fb27dd195e32c8656849309249144bd186ee308402b920e978b0c9409c834096b30e040df4b5384a6179a594c5af0bc52c662e386fb07852c1e192955295bf13f46b74ac186fa08ac1e144fb93fe13ec28085071aad2a6eade95c0951b1bcc37d83bc89f727fc6d889ff09f6357a545c55b1b8d2a1e6cf855f1b9929fe6e8952f1bdd295e6ff855d1c59138e52b8add157a138c5644a5d86f6071219cc33914ba40ec0bc8fa494bb05cc0b68f9894af295caa58ab294af13e49a24a458d361aa41b049c78e2a0dec77f49c5857e314a186c30d0779240660385f5181d1e4e160879290a74c14480472983420da42a78425248916ee394833282ff04848e7414790a605fc36786d10d921a6c0a385bb138e271490388490f8e2912529c38f2405271e6b88f75285e481c42c88490ab21f1c81e854a8b77051caa386cf0d9216ec4e2d3d926cd16ee0bf9207108e465c2dd88530d6628444e28561071e486a4e2cb59108e465c42487c7071e1c0ca39863f04d609cc4928dce8b77214c36785bb1976051c6d486c9138a36b45088b5304e6440417693d901c236ba4e2c1470d9e36a49b782130c5a214c0bf85bb19760e2c4e386770d921acc34c823317aa0c74b05952b0e5e50e43e1817101da4d9c73b810311b516ee429817f071e0c840a386cf1b52355c36486b30d3a48a45088bd516a616ec3d987c725ee3a44109827326de36b22ddc7bf10920d3c36d813f09c24d9cab0954a828f214c0bf86cf0d661a742e781470f7e1f4c424885d0db617ec8c985bb138a355caa58a0717aa0c741c7834f069a1c0c90188450592119c52991311975294e97e961501da4ab43c995ba947303b491b45bb8d661b6c34e84e7232a2acc5038bc5063a0e3c2cdc34f0982480a0a3c85302fe1b3c35987c7147216ec190838f14a6139c24a920723be21648cd883f108e05240a385610b32166c3da834d059206a6a3992e904f606a40d24a5390a605fc1c783210d9e16ec3e3869b0aaa366c529816725d206842a58a570ab2258a52bc845021639ca529c6cf10a605fc1c783212a962b048ef88592336050c0a084671fa24ba22ddc7b31aae294c6b18acb09361acc34e8321071e28fc8188ab30b764bdc5038bc494a7355c3e3869b071e28fc5598a4b178a442c0d08a4da992152a525c69d140d28fe1c78321028a13d48ef4a398f8e1ecc429817f0d9e50cc51c8bc5147e11bc5188d74947f355c34e8d63149613d451f4a4b8d661a749038847100647ac51fca07156528e651c817f09ce1f1c42986990d3628fc522d2e9071e06847848858947f51cc1c7826b04e6466ca32863f1f0128e6429817f0f8e1b3c2aa8d9b08de36b4518c27328e5214e368885318da17ec2ff8c73090630d2429c6d10d924f6461a80e10c0231ca237c62f0d9e1a6c2378efc9037564c0ca417f90a62fec1bf881b0d9e36cc51886d118ee1acc34e86db1092211c42787fb10061cc4a5d8121026e2b7c6bd8145092a4ac40bf84bb08164f6469a4853903618e436786d118ee0c743598db31462206c36d88490f6650c4199481b8d9e36cc51888530da231dc3678db31bf628fc5fd9459146251045b6881b148911be237857690370e046bd8dfb147218dc7a3881a948f0c748e38849232928fe3678db314621b4463b91911bf651643678db31462212451f8a458bf6383251fc7fb06fe1b3c6d98d7b092a37ec34e8a39097654cc40d4a399bf60f7c2418d349037206c8098e090c6a10ec9f84a3189ce35ea516c43b1d85289e6aa8700942b1a9c34c835e854319042ce82a0942318ec117935693d70dec776490781da27aa45ec8bd071e241a506c2d30cf20c62505c377241d28269288edb267a353a501c6630cd611c431349f3886a27624f7c18902bd27ae15f92c093cb073488849b7820226da4efc61d22f915c623585850ae127663178e4a8bbf177cb2e49b785a64b7a4d5c0e902f601d24d2c63f0bcd26860c48cf082a30d240a893ac933b19e4248400f822e57da006c00d001e053492a81d8814301a4050499788da16142bb499383124c624c7ce331ee5261e0c5897b89a24a0a4b7c18b01891e76162827b0f3a194a3c9c08f0f2525ae148883292cf3a8c0ec495f9e16442a4adce8f09bd255ea678951abd2539428485031565253628085071ae1252631b83092c5125161c38ce49277309c1c28c86926f32041c28ce692530e1c1c78c24924f0e1c6134917922e2c1c1c78b28922f0e1c1c28b18920f22f41c28a9a917b22f45464901a1823efc0b9905e91f7536cb0c48f7a322320247aca87151523c62508efc91c742ec7f448df87923d8a465c8cb0bae17647bf48cb9e3a175478948c58b1e))) (q (ReplayFast.packedGroup 6 0x502c7184be1812a037a5eacbe117aa2f8a8bace0b27be35da80ac291202945b66e685551ae545ae69285551a11413e8278d0aa11350bc6ac46a18da6136c9a786a10d52178262ec6b918b91786a8c85e089c713ec27144c1a1121314260916aa11345b42619174a10b019c23292bca1074224841845f21094226231845d21114abe25b850c87cb12dc02283e4a5571ba435592a389524a8a739ce7309464f8a951c4a700614a1e2d39263a24e4002930cce32652388213dc1ff058209ea92ac2892cbe01ca928c6310b6a0a04311488191023f9a807c0771f8200dc807501f86fa407a925d3c51c0949263f3924106bd329e2738ca6a47312a408f51cda39a5682918c097270548762608bfe97ab2fec2b08bd4a42b52146fd520b8aba156c68e5199a32246649f7520580d2012ca6b51ff894213628fdcb870bde2df28f5ce2f1c6e17bc71151db96fa2e1c2f78b74a3b3039c04f4073806e03a40ba8072a39f04042484641a02e19028e4d095271e250a71dce3b2745469634e86a70bc9450610992f684230a042da8210a27310ec4ec49138342244a3dec7bd07491f161c287c52239244e48983a4a26f08f4171821304c144d637a87d310ba0e948919328a01708bc18494ef0cfe16ac9b7845320151da635d83850642473c19a87b10f661ed496687d329a64ae41d283a30576290c085817101da053485d87690bea4aaa895c26b2a19449e3308e4aa24b08841168030a247076cb2d4ee7874a1f4c3ea87b310963b9a88ec385257105460ea8150a237504cac551118aae3832886c6a7065a542a884d40921a140968129206a1fb412485c816920e543ee082842685870b1c16190e0926f084c9cf4929925224da872c197260d438e0d08f08a1a30e1c88550cd8d3a1a5435186a917f142ee95c836d17fe495405e4117822e0592857c6a70d3a1a8c354912d272245f42f244c78936158426350ab871e4be262ec6bb0d6a3172854cd551be1301e0e38c06979707845e54e738d9e39ca124c2330491252e0e3894aa14f1afca2850a581ce4b82851c37b294542660e9935e814f0dec05350978d4a590284ac45d264d2676080899ca1271c54af749018c7a2402594c6cf165128360808a0ca0e31b9c9435043abb257827ecc0e325a93f0601a92049e8b061c92e4b058d9e2c124a3c4bf128d304e36b8c12956718dc5594d75884235d275fc62d1d7d3d0e31593f09da71b9c34b869f0bd2198a3afc0ff004600143af4e758da639d21a1c37f068539de19695f89cbf1bbc8214e478dea5932177c46505dd39060758e5e9c53005c7234d1f8dd23d0a609c6b526c92ace1bc8fc089ff2acc27f4c1186565232607cd0f1a52157c68f4c0781ca07925ffc1cf264120d6149883497eb0e04b1c43b3875a0ecc37e461d85b218747694bdb82e239da42dc2c910b5237e20488de979758547148fd897770e148484ba98f820d325cbc37b062207b41e24b019c823bc253cc20522f9254e0d0854e90730e3c19089528ce70e047a244c98992548c5fa44c9a0e23044264835317b513263398c1317fe41c4608870d1072156458094351e8247c45cb8ba909c214845e584c914f12c065dd84871602303a5ffcbbb20e230442438c0f0d922c062fb8c068ce741c4608870d090e303cab8851d286a301c3fa8b972ade1b145d48c1327ae1a642f7864517fe19cca6582ed16014246190921e9d971c541bd8ecb138d41c62439093181d40a6239866897d30484a9b483997d2121c41c870d296230425f4c8390e1a30442439091181d24061f6939c9073121c60790951202304c289851d179640a45d48bbb090e303c8388487181e2fa441c93f697d31ba45f4483997b61afc1c08b01070e0bb4339864520de301a339c703107219ca814c487181e240428e8bbb0bee3d046034901920257bc5d44901a12e29e46098487181e3cf44808c1123e21b343648b97180e1914ab94901981e1ad448085fb17fe284458082ed20524c3284bc487181e28f484acc11212752c4848c9010bf64f645ff50718c7217f45ff506d8d5e4c4a81ec4f52b0540ee7998833231540a62808bcaa04b38a4b0a50198c760de41829418861b0de4389830ca02f405c71586471c61405e32186451c4d19067178e370c8238d2466c8cd1fcd2676236899c90b711942ee885aa02315bc22080dea01745f41554e4188da0de4a278ef501fe3902803c5a701c20fb498f50018c4e188416c866a9aaf1c5478f4ab3956613c4ad34ab3956613d42808cfc95672a742738a9e89df13bca8a8d01156613cc6ab4795811e1e527ffc05907e93fee2d2948081fb03f40fb4ff989b60434acc4ff7847a478a19bc31f066d3fd685a906902de3f1a7f2d0e106d243aa7f0c2db04a91ef63de834c9fbf0c8441f4fdd8b2a1a0493086229fb728b43528f149fa70e1c903885910a215fc7e94fd98a0e481a7e9c7d72c293f3e10c8fcda466481a7e5d23b10593f2650a85e49f8b13b48bd4fbf9a0614045524fbd8bfa17ec6a94fbb86220f127dccd951f6f155c7054fab9c1a155c6cb4fa9839207923a8c16f0ea13e9e0bb8e7e929705d44a5418f8e16063a7d1c3ed282d3e7602c93fd07e93e5604d829312213e3e015802f1df20fd27bfc0591d293dd632195289017061c1ae450d88c6160425f83fb101614327b9c385071e) (q (ReplayFast.packedGroup 6 0x4c33b90ff0abe12f400990ff019e3d0452089191cda29542f78a288047004c3fa80ce803f004c28e801e8043033c00980230042017c7a089832cda39b44c585ef12fd008625e80208047065c02f84bd075221d2010c01321fe408c33b401f8dca004e009802111fa065c0b7802319724d4c00f87350279008e0a1802311fa033c0098197003e05bc09e831301b60364036806b00d21cc442991b707761b3c29441438902050a011c8fd26a6065c0b7905b0042004c0678023076e18bc00f813d0626036c06c866919721cd2010c02107da050a0b7c0cf06f623f4036816f1e5e0d1478c8fb10e6905be010814307da240a010c14300da01ac034849926aa213c4358423004241dc83485d902de32e4035907700da41a42ec80691f4a23f40678313032e008c06d80d90cd20eec367852903e2355c2c2905f0c32185c44e908301d241ac0e6879282df23f441d8a3a8043050c03488fd0932213c0678249080a0c4c06d80d900da05bc7f48feb1f8e17641e4802110da216c6f3866b1fe50086034806d1f8e3fac0a1840511fa033c18280d9004205141ff87eb248e02f41428fd682df01a447e849926aa213c43580cf04921ac4011806d00d605ac442886d028a05bc7fa90ef21da41141dc81b50076468480d844901c6102c878416f909e050c0678499049223f49aa886b02de22144368141028a101418280d900da00841a4888b256a44f49d783c900760ffc14287e51dc2443a445c8fd109e050c20280cf060a036401083b111c64b4c01d83c90bb20ffc3f28ee1050a42da442c8fd1bce1cd641d873490db23f40678313125e24842fd892a90d7033c1bd88fd060a0364035806900420d148338fc3050a05bc86590b1076206ac86c83692119213e3988499909e13840098197003e04f40a188fd019e0c14036806900420994109823b09324b241dc8e428933065c44c886b0f861262427c8ab02851cc60cb88851131050e47e80cf0626036c8e7819702864f0224cc88b10d9050e4c880cf03e2065c0358069003e004c9648853024204f4270852b138612f402f92d312da24248c885551092213c4bc87fb0e6215ac0a184989117268c067806d11fa0c4c0cb94f311151cd647e80cf0626293c39a8a22910b065c47e80cf0626224c03680690bf609941198884920723f4067806d00d2004c0108305119b08ec1324197832e033c035806903d206720cbc8cd032d20ee11980cf062625cc481883b12e717c42fd8a34921b0ddc38a81f3077d240e0678313046628720cbc8fd019e008c0368069002600841bd8197297a0c14132823b25ca1abc0a541978a3e065a47ec06d00d2099a472c213063509e638a837b04f1235e09392189117226444985f5111505f631a8fb28287050c83e81cd02f912662bd80cf00d601a424c81f1113912662318498919b033c035806903d223321d4c167019e007c009813d075207c4697481384264dba2b4c1a1223912662aa856910264aec75483fb093212ea469c3852c96462a455c069084521e61c082ac907717d450b47358bde28ea1d5c2e306370e04059863d0569066e1c0863b27ed065e0cb806b075214649839376817302e403a40cf819e25cc43c8973107626e4469819b13321ae439a806b00d20c6c0ca8121026e486446b431b8cee26647e288510fae076c18d88d72712240c486431b8cee26647e288510fae1cd4036806906620eac0cb82e306362434ac687c28337234c455806b0a324ddc0cd813721c9233609b8194863701b4035806906ba0d8c1c1831b26b21cba3cbc1eb0339033e067816700d601a400f8013027a0ce467890408bbb23f483d40cf90760364036806b00d2033c4298ff525a613844dc8797137e1774486839b11991776036806b06ba379c1c185dd13591e5e0b3806b00d2033c429879711ca234c29448e5819e01ac03488531156144447249b98f2e26e44b9c8d311c9033e067816703ee234e24088ab8f2e20ec45588d312da23944b6899100be01ac03489732782214c280852b097a279c42487c70aaa25e4981856b09420684798911d1211279e02f9191240e24244f392d092e704dc69748d3915634bc09087971322017c0358069003e004c469896d027a067427085570cee145443f89728bbb17748cd48ab8f2e264441d80cf201a4f040fb81db00be008c4b6850125b224248c88c5510a2234c3eb86b106fe46d4455935b1976262a8dac37f0d62008c31e91b4a5b301b4035835d13460e0c02f806d074a1f5442594f30db61adc4c148e380d601a4471500d92da07ac47248cd87162332697c06b00d2065482093c098ab1aec36d88490f6601b4034831d06664b6498649958a2e14741d44797a5e620ec06c80cf00da01ac034839b0f2e2074861867721fe31544ca900d03ee07847fa88cd0692417a4cad2f500d601a429196208f2f03641cd883b00be1e5c0368909132a25fc1c58d2f26091e5e036879700be24244ca898b07161c2c36f86c9260b4ebc4c147978cde1e5c02f85ef13051e5e06d80d900da1b243cb52f5903a430c1d449399b661a9477e483b9076120449c405580b201520cdc06900d6066a971c6210c4e0b6497a48b388f2122c45952e187da3e1296fc2131f454b5631f8c268a37146c95ec6cb0dc54ac6016801f1eaa393c1e14d3984e637d25f1cd391c36) (ReplayFast.packedGroup 6 0x5046808bcb1d7619dc67e8b310b0624d2598c5590b0215743e2941d19fd05060a084e109f2255c9b3903f176a2cc442e8f111f792cc63d987c728664bdca398b31042609ac31b8381284d40fe0a08137207d3ef619086bb0f7e2174799834f0be21c0c11e813f1f7a34b20a0c32123223b5c8cc902523ca19dc4248467039a2f2c51f81410f8e15547e896468e9b340c64d8d2b0e9a51da82cc48702fd19de19091911dae466481291e51092214423387c70fae51ccb2392fd057219da827c1cd08ce19340ef90498aaa20527f4c52f2c5a13727c1cd3f1a1a3e0ca2b4fc387023b027c1c7111f062f0435d88d7155e07ac2aa8d291f86592468e4fc389ce21fca2081211da22cf246bc50111ad3e0e38885551a521ba431a91c49eef05fc6208c1b090e58247e98c349d6309cc82a4d45828a15844b14769a2563a4233bc0ed10ad13661398f7482ff05fc6a78c3f1aa60e3c3608d3d1a1613646a28d2689b3155468544438e2a49a20bfce571d623e940bf8443071e136488d90810bf619dc2708fc309ce4f7c0f58d191c8e4c0c2b5874b0342424c9678ca10896071410c81210ed119de1c783210d6a1b6c90b91df1092211c09387c70f6a463c85d94d289b319dc0bf4443888605fe7588fa51a7630dc5db838f0bea34dc81b8f7709c23f0c273874d1a2607ac2508e470ad61d2c36784d9089604fc0bf81c49eef34ec8cd863f0c8644e45f14eb19d623ddc6a98d3d1a9e30fc68586c1071e35166a287cd1f0535164328703274623b431f8d452272352a7c1c38f0d824ba4a3981a104d6155c69993031fb6346c6a5849511da16647ef885c9eef3e947bb8e570d6a0e3c7f48fc30a0204dc81f839720223e0c2fd93dea07f12d48244fe99f4a3ddc7f48a089f073e0c1c7837f1a762ccc55281e9026e2e140e281bf0426026c0d092e90f961f3438f8865053e19c43815023871e0c8435a919923225014424884710a23b5c0e687c70f6a1f5c2339473069a4bf40768792a0231384514500d90ba23b27c1d63d203e08ac1828349027609a437980a7010d3ac67588a091f4a3ddc7c1904f1fd31b041c783210b9e1b6c8f28ed71092211c3e387b525720db41a6810b017a1e243b890989f070ddc2708a2912ae07a409b8f82945307c49168a289faf1384622890b03e228a651490929d633ac482784e106fe395c7e184f9026e3e3c8ba85fb1a553f0eaf88e569f7b18fc8e64f77888630da758cfa51412001475884bd1e62413c7de920710b2466c424885108ce53747b987c70fae3dda7ded01f122a04ec8cd89790c7e2ca27bbc32123be3ddc97488450aaa042c7e84fa59a7e3ef46a84f8f83d63e0e0df923f03313dde6868d0919262cac176957c9ee730bc789c55518653be632f866101bd3ac67898f3109fe3be4190904f1d6217eca934f319dd23dcc60d4f139e264d9c29283971df23dcc8a14f13940e04dc1bf81eb1eee06fa77ccc41187e306c6198c310ac227b2774c385070e310276dd12d051522661c288989d973ae45dd4eb19a9e3464a088aaa9d470be418380de9ce7290424c4e6b8f861aec10983ab2619393e94b91f7042604846f3ced127f60c6a6abcd2d0aa6348a62acc55177d12661c084989a5f09941308cf181f2021a677d28301e132e6b1680f081430984050826498ab086459d40f3862203ca5f0c493084a254a009c01324612c860098be08d43004c35048b3802622ca580c0132555295600992a28bc3004c2f04a4f802639ca520c013224928ee009910c946b004c80849f9802627e2514c0131d95288e0098b008193004c06445c98026172250ec0131f1d285e0098f1293cf004c84d49db8026558a4eac0132209273e0098ea29393004c76d46578026195a4e1c0132519263e009898e9383004c4ed49b7802626da4dfc0132a9126e60099604935b004c77440f3802603ca4d1c01319dd26660099524932b004c9dc430b80260c2a3f1c0130fc52576009895c9323004c82c47e180261f8246dc01311b5079e00981e68adf004c2b7434380260d0a4c5c013207d260e0098b2092ff004cadc4229802608a24bcc013222911de009847692e7004c850496d80264fe2497c0132aad24ae0098ef887e3004c1f8492180264dea48cc01326c524260098f829207004c73541ef802607ba222c013088923f60098e4e8f37004c3cd48e380263ac223ec01308f9161e00985868607004c18140df8026037a455c013233900c60098030913b47e4a19489984e63bda449c5571a65222e2ab8d30910b0e8c13582e324f521d62ab8d2a90db0dec50c486ba8762c22427c7bf243d20ee89889568e9b4e6c695473586f63e32398c63d280d1a3e1c28e848cef17ecad446178b3235221a4c377060a08ac1a444998c7a02cc1594443987a17ec61f43a98166070a0c7c637031d0d2680f826923ae0f120cbc5411a1d05be62094411679050e367852c81b7004c951844300610366009874c819f004cabf406d8026088caab85b3255501ae31791a31df901a631886fc80bf004c09d95e4804704049bc4021821a057a007c00f02bd007e34e86de8027008400f801300d627041a986cb0cee43fc2ac84df0942017ca6e4021803e004c0118995019e004c387868f1e82273c48c8e6d13aa17bc4e4401f8026033c010801f132a1fd200fc021003e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e965da85ff17e13e465d785ff178d3dde5e085ff18093d6668685ff1b0939d657385ff155d395e015832b2c49285612986d109db56fca5f41e1a0be2fc2036c6d700da078450a8a0909da17c42fd8d890a2217ec2f880051e6e2ba471685010d6a395cac89611064a0dfc7aa840125623d6447e8e750aaa1d2c6f044ed80da28542764eff800a14640428eff234e11149f944ed8be217ec2764ee78aae37fa561c55715b5078636b8ac3141212040f04ac383c201b436b887f1dce00145fe8ac322353b9e43f81e1202221fc0f0806d0bf617fc36b8005158609e47d283051f9e2ce272bc12717bb1b6c9a39217109216f43448f908937126c6ff41e180da17c42fd81e109db37fc2fd85f10937155c6c444298aa637820f0c06d0bf617fc0f08d310bf617fc7bb41e180da10a472b849b0bf60014368825316c23eec35a84ed03c22fdc6bb88d715b513b66ae8bdd11ae2b1a24dce5708522ff4129806d0bf6126c252c4b31799126e03685fb00fa01b42fd84ed240e21243fd86d11dce18fc2f285ad094a36bc6bb8adb092a049c24d85bd097512962528bcb15753b9e27695fc9caf10a403685fb17fa565460b8af311ae365a276c4ed1b5e13d456d44ed8a0e13b456344a5894a12ce2ab8bf6894b155c6d78adb0d72235a24dc5571b5e12cc702442988521b44773966488531b441298497000a2d840428265125e10a203eccb30aae336a036c49b00fa1b5c72b8a09094a384c0028e211e6e2b8c6c085010d6e1b4c46b8c01064a0dfc7aa8133078604ec03680ce9e6f14449334e57894a126c03e8bfd180236047478ae31c422d4e35a88d6894b126c03e86d7094a28242888a29094a17d403e849b0dae3cdc5708ce10bea385c83585011af9129636b807d0936180479b84a51f4a2a9435a8bfd176e235c72b44a5893601f428886d3000a094c5b0944716a653ec2d684a527ba00c4814807f05a6108c02d82629e6f14540ac8e8f141202143cb4e8f8a2a3a3a263c5610d72465c40193310baa131a0fac1f5062203d270cc4f509ce2ad243fd03f2cdd125e19684968adb4bdc79b92fc8937126c36b8a09090201f224dc87f1c4236e435c807d000a094c5fe8c011c320dec38a81f1077e0f141c1839306220c7c06f856d1bb2126c2b090310b2a511a70cc87f1b7238645718bfd18021ae446b8d809c3321fc6dc807d1c3234ec278917b108e465c83e90371bb141f68cb8e210ac2498281bcbfd1802094c84b8ce31c42498487191089a43147c514487f84a6180403e86d7000a21fc1bd871503e20efc1e28a2907060e4c18884e101be2b0c7d28d130ada34842b0885895870dec0f88715206e0efa43fc87f195a01f443f860115862ad483e8d5909ea41aa83ec87f1b092b0e681851f1452386243fc07d0dae0014561816710fe28a44e3852b206f0e4c455487f8a022ff481b8ba510fe32f281bcbfd206e140483550378a0230146de887f824e21fa561c60100fa001456189c704f20b4481b88ab154940de03e89c704f20b44002831101be2ff41298601085240dc2b6d0970ad92b0e300807d1586326c70c8a9495874204573907d15854206300807d0dae38647d28d1320fb139c835c38720d538660f582530da200145b0851f010a067c09a89731dce0d7a03ec07d1bee17d450a8df28947235c56b406d89461adc35886db0aaa211c6ec91970dd201b494c8e1929d215227e4c1a724712ff6368938906fe0c940028f5525620f0c1298bfd11f901f603e8fc58aae360203ec07d27120dfc2fa80051eaa4ac41e188fd20ce0c94368825317fb2c14b12407d80fa17d450a8bfd1c2e2b8435a88d71af92856129944716a616b450a846d266907863688fc880fb07842fa86010dae3f14276882703d201f42148d129f8b17d483381e900fa3f12214c2530da20dec0f4808506ae099418294470d4a1a7c34885b108524e1c09a81c49f8b18047e2905e80fb094c368800502b2275409a807d03293f1612986d10dae3f141098265010a3e947e48d129f8b3f147e68dbc9f8b48cc7e24fc99d763ef41c1863f1f9107860f085f520cf155c6be505f8aae2f1a82dc557156908e685983a283c341f4833966f0706416c82f823903c2301283ec6d12cca180436b83831dce3e9464d84d520d53b9e04292ff06ad07860f08ee7024e361211cc23903c2417a835d20710a21f5c8cd86710745419e27c956c8473466c90386710471417e573919b0c7e2d4a82dcce7152a2d4c283863f233541664f38b00a07f0e6416f8b529f770c945058fbb021a0d8a73bce772c492f161188bc49fd334ac3008df69f7b157c276858c9f7724bc6104f839a623dde2ab8d089e3f128c4ed4f11975e15545d94d3383ea3eea680c169025933fe64b8555192530d61098c268757084c1d54aa38282416454fcd330aae342a437c635135d20ee32a89ae8e9b0ddca2743678ad647fa0bfc279263a271a0a0c74d02fe050441d817f02821d3461a950722623b5c2ac9207108e465c54f886f06cd2a7e35d86770dd205f455190ab153e2ec446b8cfc95472a8c51f8d10993318d478f4c358e9a2cc66178557186921be7f489548e9b0504b36817e8cef303c2ae85611a2105067bb86bb1e620e5c0bf8f8320b21d340a084f719323b5c36d8ebb0ab215744248c95192e1f1c43789548283) (q (ReplayFast.packedGroup 6 0x35423fec04d26de084c7e64535844a0674328804d1d7e4dbc109862d010221d4aca8331000a2ba49a3812103d614d49ca815511b514d643a8eff1a850896026819d1d7e194429a85f910ea0fb4445419d844a21d4328819d0102365c6c793c31aba3ef427a8d7723360e0c4e38387196508960ce88750102565446b419d90ea19440408225033a36242fc8a56833b21d433195950ffa371c5798e2d09ce12542fc8d51010a147c8bd9163108e175440181eb099604fc0ce47fd90ea1ff42fc8ac309ce120468c4ad98df6236a561c7fd090217e443a8d4910ea4f1c02686af0c72155469286e90ff657f465047fd90ea2ba46df84e7009a18e443a86af0aaa378437481eb0ff633ac3fe822f1da204bc2e647fd8c9e2dea3fdc71523410896328887501021fec6bb8d971b1e4f0c11247fb90ea444456180810ca214d43fe87fa947729542a447fd809a001431c83ed290628ec46d8f8502aa1a641b1824f12d91fee2fc88751a6234646a486471f7914d643a849a844b3ef46ae408181020134832822515b217d430087fa81031b5c02690650d420204112853515b218043fe850109023b3a83ec383138d3b3e30085f5009a351c5dc8a9920d6327256cc04d10ea089429a906515b217e4240827717792b6613b8c088d130c1413c4535809a419429a85f50c02089456c86890a021fea344cad90a6a18042fa8225009a419434487fb89023412344c04d20ca1a242408d468d13049c35a9207294e4d1c424868904261fec7674ad9809a419435085350c02089404086d70ffb12049a046b78c761ff229ac225009a1a84040887520ca001456c85f90a6a1adc2808a578902342235bcabb1556155456886390ad656bc46d453590ea013483286a101022b6435b8535042648cc36d4535844a0134350808110ea419456c85f916a614d42808fa31a1114d635b86db1092211c415919720fa365c6c7942d28c2109429a8a56a0fb1b6c42487fb024e485c3448ecf89760f74a0b4b539f462aaa56ccd891c5a2d4c5744a578e9635aa112c04d10ea41947678233044a12942fa908c844b013476782250426295c350808120ca1b4c002907d0bea2a6c84c86b50c7228ec46d815b06c20e0c56c93472336049c3218d8695b32adc2ab8ad8a0fb21d402686a10102141c76782250426295c83280050c7228ec46d815b09361adc83393470242049c6bb8fc92999419e56d855715753b3e52b8fa30099141e8e18d770a0e2aea350c6d30d5e001437385a70c5a4dbc75f8ecf2996520c82f89c107a64b8a040c159009a1abc0028081046a089483385190d41419e0268081044a08d40ac86af000a295c28a86a09dff17e46048d891c5a13f47e64a5790ea01348328a570bea180483e8d2c94af126c2fc8f82810302040428eff04ca093c8404081809a18e40ac804d0b8e598c1c1887520ca4d3c28a84e10102419c52b85f91a623544ab48d2494af38b46f08a5710b1020602685c70d4e554c12781592cc61a7c3578005252a037c040826907664bfa833c5f50c024d248cd8d46a0cb1b4c81f505f846a0894018505ba6ae520c11a8030a0930efc4718592a07f1694a114875890621d27e9c05f1ea93b3e35786e70b4e577a70cc00507e226b42e24da98dae03824b4cfef20a205d486045cd800a17341f5892a90eb1b5c070804c85df42b48bf9183220644ec894918520ca0bba186cecf000a3bc44fc830c9043122c23c80de8ca35124026464fa40e21443eb88490f8e0e1c7e695c925f9174670c95651ab1135626a8d5b09ea2ada26ac50109ce2b12036cce10bf2326a026c04d090e01b2263c5ff274107762a99558809b0134833905f000a077426a8dfb19aa35c46d4942f0ba22b5c8ca8847232e131c6e586b709460e1c4f68bf10e0615641928f550802191cad7813b0446036c6fa45d1a0ce13546b881dd1b521254a178dfb20be335402686b7070e4e245f8917b063e466c42385d10e49135683381dd09aa54ec1c38fd31d76422226ad06712d1077602685f920ce417c03686d703ba253426a882103bf2b5c27c8ab483bb12f402685f920ce417c03688751bf627f45008cd51a5635c41c3882115ae40944f6919b03ba077c328864f209121d683388752a7625a45e5905a92d3417c4b44875809a17e4833905f00da208443a8d0290430214ad69080809b419c026903e8b7f20842df5067a0ce120c03650999c06155c6c6508d97e6155c5e450838aae356a66bccd70aae32ba840c6d302b214641cc8a4509b5419e02685f10bfe351c02685ff0be2419c696507d8aae3412833c5ff0be2013482f8c9d1fa613e4682505f80da417c8338005072611b424580dea0cf01b41bd944ea0bf21bc036503fa0ce37ca815d2151b95196e3898a8d0cfd083e107862486071c4c31f865b0cba466c18180df0706428a43fc87f06c53eee0c48362944755ac6b84a0f8df640aa43fc32502be043419f404d8da201b40028253141e2c1443f83131f76288c1308357009a53ec11d4f3d9e7a0e9281bcc930bfe32b27e7ca950bfe2a3a66fc05b29d532de65b855719bd395eab38ba4941f01b443f82530da200141898a23141e0d5c0268fcf206e395cb118b7f047540de1898357141e013412986d1000a125cb37808113ce0e4c86780de9f9f013412986d116c202147dd8e570475) (ReplayFast.packedGroup 6 0x2a8a5d3c7110cfd2bce0b7838110ea2b0c35885cf009a00143008af318fa08ac1a2833d027242bc4bc9023160a338c128839d23cd2bce0b78381118a21d251cd19110a21f5c8cc8467280655f40e68a38918b1ac41158949215e0cf243ac8c510ea3d647bb8e7515e6013454d8c8095e701342ff8c4115371aec18e925a90eb231454d86b5118a05bc02686d715862bcc551860110e92bce5d383090c6e0c345798ba5233218fc33f871128f23e925d3c04d0d6a2e5454288d7188d2c668fb961b02d2500a462c16f009a1b5c4628f591eee27b427e814093db01344f68c811a7e1804710830915e527b602685ff1a9a31042cc86bb17ba12c492948c5809a1b5c58c816702de0a3c25e804d0dae2b0c46289ed240e212442388510f66465c3da87d7174e2a8c3008bcb19c52e9e561816f13da481c42887d7108e1ed48cb88490f66059c14784bd0cde2e9c5e5cecd2332119ca01957d039a03b415f82f50f5a33e45e588eb11d248da5e5d1f720c6586a5d3c16f06122b0c46289ed1cae2bce47287c293db013461b8c470c0231f4486c04d174d23161c0804d0dae0c14186844315463fa43008fc482df01340b7890d13da3d6473a8501158634fc3008e2116ee387464086d704e62bcc3a68b7f2482231488949ed921a2a6c486816f097a2b0c2e7804d1332247c3a68313073a03441289586923f26640268929123e35cc2438c0c923f30945428923123e311c63d89ed17964094827919a9333013436b81410c022f8c63e8b73232247cc518490d809a1b5c0a085ff0c0224346408e1d1b0a2ddc71084fd04e630244cc8af38eea339a486c04d0dae050430085ff15e6013436b816f028218042ff85cf121a0e5c6048d810aae37dc28a8a2898130e5c1ce865d10dd243602686d7028218042ff890d12523024671902318f930264868c09182635ce81190369827013436b81410bfe303428a9142981b408ca1f4c09809a1b5c0a085ff17e7311c5d3c557090e31b2486c04d0dae050430085ff0e9a2434181cd810aae37da0b7c3031eb23ddc0b786d909fa34fc6a6955f167905be7bb816f1a7e18047108557090e37ea0b7c04d0bfe05ba181cba706062a6e5618bc91f7d0c0e181804d0dae2fcc0a08383233618fc90388490f8e21bc54d4ba7809a1b5c58c8303009a1b5c5f98ba715452fce0268396974f44c4a048a9a958701343c6c6d70bfe2a8a181c04d0dae2a8c56184bd0b9e01342ff8bc9240e0c0c42391970f1a3e4453a84c9172a23ac4748ba52332500c7669479209d1e3602684bd174e1ad418e9217240e211c3da88490f660134494919b10b247943c68b13024e500c81b4bc98a1213f455a4303809a17fc30086b5060621d66008c7d1b0221d45714bc594622bfa181c005060621ba5d3d20710921ecc5a9ca85188e049c3ac4ac3809a1b5c5618b1996322a8a5a1c6d702812c662ff860115e713f42818d81090e35c2561c04d0dae2a8c25e8a578bfe059c2e7804d240e212442387b30f8e1ed454d89991252466c42c8ab714ae1e363e194d3063a1d6495291e50f1a075c8e99062956f30945ca864f16212a6e30085ff009a1b5c5f18c7d14622dca52bd02317492666002944f0626283c4cc80f490eb0c7492c48038b5219423fec5f90bea2ce23cbd52d168519461f58f848b9b04641b045c980a6015c0e244f5953617d428342778c7217320cecc172bfa2eaa0aac1550bea52ca0aacbbd0bf23022040c1a12a210136040804d033a17d40aa827728922f220aac19d02aa0134040850109ea0c9411990531f463b3a27ac081033a17d43288c0d02aa140427a906b174d13d60ce85f5010219440aa85010aae2fcc0268ecf09ab1c54721419d809a09dc02688750102512460485f9177a12042524155810221d40268651033a13542fa8bc902aa2ada26acbcd02aa2aea0cec651009a02040ce85f509aa09dc53b44d5809a055402680810ca206742fa860109aa155c2408bf289ab2a9c5dc8155978a05520cec651009a21d404084d50bf2067453d823316a5067602688750102194426a85f9033a13d41f6804c82ab0014119815489eb013427a808110ea194402684d50bf2067424084b289eb00141198bc51e3604c42e4419d800a2ef40ce8aaa89ab00146048ae9033b08cc5e281559e362c6409889ac81030204026819d0bea18040aa84d526de3afc1098651182614d43cb44d582aa059c0ce85f50102194460984d50db6211c8cb84f51b0e36346ad864311da3ef41c18d730bea41ac4e38cae8c2309cca88928f0c2113d660988d682ab05540ce86010bea013427a8ebf28921e5e1f68d0489eb05540ce85f50ca218046828d8d1b0e190c040804d07da17d455b86011a0a02146ad8fbd1ae6147c2114155833a19440aa84810102067432881550bea0134002863911b6155c23a85550aee56bc6e642358aae36aa0aac5f50c0201340028aa70aaa348c31c823529060fcc1f5897302aa00c211ac04d000a505c7c282350d4e15544d68d2302ab0554112c12f1f9106760408875009a56540ce936f0426089429a8d971aba13d47e64535824e14049a34225809a067475f88750ca208946c485f907da3422112c04d033a18b40408875000a089429a84e109ce13f468c8ac711b602140aa87968a6b06740268ebf10ea14d42fc87fd07da))) (q (ReplayFast.packedGroup 6 0x1aec6a18d41193a19446a34217825a26ca0aac637201504b6040828f02de01342ff86010bf222ec0968e13190636247128a330d5e18eca6584fd0d3e126c3fd8ceb0c9a38b2096c487010205bc09685f90bfe35f41848141845e0c6a096c6d701c205bc325408182de050410b808102aa1b64270816f090e13dc4da850114520f8c2fa87fd1a9204b465043e39a822cd40968c9c810305040b78155042e05040b78583136a05bc27b86bb01020f8ca4384b10bea494c2ce8d48810305bc27b86bb03e20dec43a85f50ffa02046a448759a82020459a4583842e26ca27bc04d187217d461e43e39a822cd455b8c9c842f05040b786010bf2085c27e84871b11085e10b814102de05562438154842f17e4300814102de085c35d83e316f6389455b8ceb03e20dec04043e3842e1b5cb3680e100db17e42ff816f16de384455b806c842f17e430085ff02de013436b8c7901c2320a0a0c16f009a1b5c43a81410db254749638c4512ae0f8c0b3812d09ee44c44da93df09f217d4696412d84e60c748c5838522021f243e382eb062e1f043e98759042e0d3c1d284b50b0604b20a0c87502822ebc2ab8bb4828321d4486804d0dae05040b78f9b0f86084c4d986390b8e165492984b1136b34142fa8d089367013448fc6d701c20502486c04d166121d60b788750bf218040b78da9093523be624855718dd21d62fc85ff1afa192e2ab84c68103486436d8121109206fc3e380808b8708cc5c244a39bba156c6de43679426217211cc6b50e0505be0b78a1102de17ac1b3823916562ebc0268c2f121a084c94b8d07094634321b3c16f0bd608e443a86011b1e2d2c0268c4d136a26cc0b78bcd06ce32cc2e1857b121a084c94b87c30f6614243e98d97287254ac613927905d60b940e6864b152d170e6bb8503123d0d9e43a82390c022f340268c4d0d7605bc29e8213252e1eec428836720221f0a1b3cf351aed08e611c816f0466243211cc875009a170c56182390db20d9c2648af7173a2e345de82ed178219461c5957d25ce23b21b3c23909ce1b640b788750b862b0c02685a50aaa12d41b388ef147e0c7419a87b10f66465c3e9865114ae2cdc59e838b11d9295e1768f31074519462d280052b4a325c31c86510ad6295a51fcf7318621d2c2238f8491df1b5c62283e309ee547417688ee86cf155428084e709c2169435793df1a322aac69286cf0c723e141f986e906ce12843a5935702ae081c4c5423990ea170c561804d04722bdc5ce8b8d177a0bb48c888510fae55f45e0423982de170c5618a3f123e01345848c1b05da18e49ab82131e6208e251fc16f10ea170c51f4ac38b862b0c026816f10ea170c30085a5000a2e645d59437108e15548cb8beb0c7219449ab905f2b5e15647668c16958713f43008875147e05ba52bd3572b5e417a523ce0519b631cc55b8b68947f28fc48fc91f0f8528fe0268c8f162a193c61549ed8342026c97d49998aae31ca48fc2130a79170e2e184fd09c205bc2d286d7123e26644f68a29258d27b6a0f853c933313f43d892cd133207c435786391f0a114c72f87fa93331b5c1f194d91462547248fc04d0dae3f5a2e1c90d10ea05bc2d286af123e26647c285c30aaa2ecc37487fb0aae52ba4ccc2130d5e01343e18f850b86155461986e90ff62cc248fc8750c020134486821302de1abc4cc855517d61ba42ab891f17ed266635787c30aaa319c374855718e6247e31c87fa921b14f40b748c58f621ed48f148759b5205ba388c2570bcd128e3d892cd14610df617183498c7e283a0b7c16f009a1b5c1be8aa317c617fc30084a31c4236e46c08c7d143e286c388828f0692338c326c38b2332193442c434998fa0de418285571bee1c541a48c01148e110c5714711809a1b5c1be8aa30bfe1804710816f094626621bec16f0dae0df42439366894717fc27884fd1ab10df656184a30c6e05bc026830d06fa311c7ac8d59206e0c241c591991d7618fc5d38d7086fb128c38889ed06fa3dda388c16f09462b0c186890d0c6e0a3c337804d18ba0c2436d8847232e155c43a91991d9a18fc33f87111bea28044fe864c90eb121c66a437d86fa2312251c04d0dae050456185cf10ea128c52b8af3123e408c51f8fce94af01345f944a382de2b0c2518875009a1b5c5a9852514ad2d4e3588a0706fe1a8c65d487589460134604874c89472b0c026816f0dae128c43a852b14af0e5c494914290eb2b0c251804d10ea295c579cce71c3a2ddc55bc2730ee9295e026816f18ba128c1cb86db108e1ed442487c7158621d449485cf14ae466c75d8d73092a18fc55b8bc509912adea699253047a16542f28487028d21d655b8c8089472b0c0b7913110ea013490388490f662bcc5a98c5d0aae128c2438fa496a72ad451f8d588947155c24384a295e72d4c5ca4875809a36f47ac8f771cea291c640416f82de0e0443a8af3009a1b5c5618aa30c0213f44628d8095e721d40b7838115e62f741158ac31a7e1804710863717952f7602686d715462b0c43a816f009a18045ee8c7d0456464442387b5181919363268a38981b013463e86b50b9e0c841c7919b069a18fc11e91a523c2408c6714bdd95e621d40b783810c6e08ac5e5c30912920ad4077939104c52bce43a816f0702013436b8af3118a05042ff86011c412bce02686d715e6) (q (ReplayFast.packedGroup 6 0x176057805c87830f9c1f789ce824b0214092437386e634742738d0c86c71ba48df84a113b5056e19286d104a60d8c358815b2aa224ba1b9c4f109fa35821a8d5391c110d0645a8d8480b308c402c8344858f021409b812484c70bb497e42258f2e08941399464844b09cc6b4421f98be51d20fdc3e70845033e4bc80ce83bf10c4a5b419f845e0c141344123ab8e23b2040c25100db40a4a49401180da120404085f5002201344778a4f0245055e6368557188d048e0368481009a02042fd80110a0631b42ab89268023055c04085f50bf6140c03686d70022048c0ef882682470044270819f02ae1aec04085fb00da048c5e38d7f03f602145148a3e83f7055c04085fb024635fc2fa8d7d033e2f1c28180110d7601b42e883c1195a3614328864305c60bb461388e51689048e00884e1033e055c35d80810bea17ec281806d09ce048c1638085145227ac6db8bd7197a098c6de4123809a174411283e9068100460cf81570d7602042fa85fb00da013452b8123010a00445e38d7d0f863e6c36d8213024227ac42488510f8e1f5c092899f1bce1d7a092c37b03d2206a008c6bb0aaa155c5f889fd140237d43e18f9b0db6010c25881251092494c3e385a30b42004438c92850f06087c69c95111d2207440d2412394ae067c0ab86bb010217d42fd8503009a089436d8847232e0d444d48bc71ae22ad44d38d7f063a1f0c7cd8d650086048c0fd8d590d9e160c2ac94a51b090d462ab8bf115362b5a163c06d0a3e055c35d80810bea17ec281960d26d202145148ce104c6385a0fdc7b5028a487c1a881fb058e07643c4871d0b4212743924225ac1a35f454d8ae083bf08940ef419f94ae067c0ab80810bf601b400284b31ae20dcc6b244b38bf601b400285550aae372c1b9c16f068716bc1f384a7272d0d062aa85011599067e0ab80810bea17ec6be8a570aae37ca0abc06d27b201b40cf8085010217d452b8ab702ae0fb42708422833f2adc0368503010217d452b84f502af3e8c10987c32119051e19083728103140c026808114ae04c663985571899047e3d289eb144613e4aeb408180da140c0408a57023e04c41128503028e0d04036808114ae047c09886bb0db6067c424884703b627ac3d981570aae2f346598d811cd654fa1a0c08103d201b42818a57023e04c40cf822593d61e920cfc06d0a06020452b811f028e04c435d86db1092211c4f587b302ae155c5e68d81290e50cc0908ed11695055e7028df71aee2fdc6d78599063a514a0a3c11f14ae0204281806d026e281c354869d026214cc7d882dd028e021400284e10f4a25740cf414794ae140c026806d0102047c0988147000a05bc50386a70d5258f452394cd07ce4e5a0a3ca07026e02140f489eb022e0652098ca230aae575a08fc06d0102295c2818005026213848c983ed0c723e1446d86a50d4e04bc0ab9393044a047c0d68eec826304c403686bb14ae140c36d88491f4624043e38213028e1f0c25940cf932200ac0674147950e363a098c06d0102001411983f106820cf40988ad88103140c1a18a570a0e051c4938d811aee17c46c494cd01022f347cd87c3288204841098b4b06360e0405984991da20c1416683070386570c59040818a0e013455d86cf0102160c31f85590b1a365a55dc6d7157614a46ae804d000a05bc81e802d02c1051e52b8503009a2b0c1a18a57157e140c002816f0aae155451181471ba216bc94a94b6957f295c281804d157e2b0e4cc9067153612ca55fca57009a140c83389990a06295c36b8529009a00140b7802d02c2155c81e8dae878300141bd83c105fe22aa1f4c6cf0ad6160a1a1c3e90a06295c283806d009a0d0c7d18213157e2a243e18a7a957f140c026855718e62a6c5fb43e98a06295c283806d009a313455b8bcd25be1f0a1a1c50300da013400283e907e22afc1a1863b0aae291a1f8c6a7064e0ca41f8951a87d33cbc914824902760fa255bc06d04663e8a543cb4b1462365a52bc48100d90fa61f48978949f4f640364a3f995a3614131c31d0c8619449f78c2705c6217c10982630f823fda519cca71aba14045634a239bee17c46ff4a13809a31f42f88c828783144423d87150d9e26cc9f584db0b160f0499a929f0bcd110e1bc8305088527ae36780051ac653ec1f383ef0062055c52749b597ee13e45e646b98d721aec62c49b38d361a94a5b494d95ce2a141c58a94927741cc0b98fe6924f013462685fb188d1e968c985fb0f49247e2a09254921b22f48a14875924e24ea3fec15727251e96a178a228ebf311c6bf8b451d4a32b21a1c00504660d0a332ca870aba4eea0efc94d03bd196e189826904ce199416e82db0cb51b6631986af13d5193610c95ba82df0f8c118822302dd192e63885571895160e25095af2925140e241806c89ef1aa41949598898f31dc2ab8c5087c70dfc2008345027625e2040c6cf29f602020b7c37f02dd02061bf8005165214cc04042179812513a0b7c9790103017c19f406d82de01b404086d7141208cc0028639282e0fcc1a1406d809a247c040816f042e17e42ff804d0dae18d40708c7907c601b42818487098d0f8e5bf874d135e1d7c7d94217809a04b64a4822b06121e92040c16f009a1b5c040812d042e2a8c27b822f06360b8c18283e30bea35246508d51278e52721f1c16f09ee) (ReplayFast.packedGroup 6 0x1a743538327184221f4902805301061aa41288533176a4f4c0c64229a3c230841bb8345003a35d427b40a1a3c2007434e8c09235208a4050852909c600444c8411789c614a43318573022d028602991e1003a1ac41bb83450d461a743538327184221f490282ff04b61aa427b841f07b610c40504229a3c20074353832718120bfc18282851661045e008864123d635548c2401d803a09a402991e1184221f419482ff07c6045c3c7418d87ce0f6a08bc31105fe1a748d486a90a66045c29481fa822f3be4036405380a6045a0bed09d010e012c1a240538d461bac029837723c20cfc12e91d726a1059615582b50c622fe208bc053022e0ddc0be81651842282c5e8825d04b2475c4fc8b07010e2964066815b141105960be8053022e21f40b7816516a62e142e182591591059643e816f0036014c1bb8165010e0344188839d01e905f65bf805306ee475c0b2818d0689014e029817d138e0e4c2b0417d80a64e240be9315045105f60be80531532531c54f4b318c5e280a54fc053022e30840ad93151411102e563913322b23fcc8a8915f01d6102a029c053139f09e44e382d10ac348b423b4053822e014c3518a07153e08a6297824880a721f4029822906ee08cc59844d3805a1b3c4e7405382fa0ddc029833f1796045c54f8b490fe21582029cbcb10fa045c1bb8bfd03d204dc5c28c33032a0f149de84d100a606fc4bc84d3086e2c8a5fec3290d3a1aa408b8a9f139d137e353869d0d52595c26f84370ae918a63f38c0d05ba18a25e5c31310fa2f2c1bb833f027604cc08b86b102de3c7c54f8a08979721f45e58bfc910322048394b6398da37d45b191ed1bf52f2e19d83290d3a045c1bb82ff062246a45e581e901be4a54b0b4bfd88021a741bb8117170a0d1409991a917971a7435489ce95932c14504495b8e9e256a54fc6cb23510b6e16d839c90df0d7c12b80f48f1f4784132832704a915863a791c109b909264ab878e823b1b9c2d693bf1e3e00c208bc377022e04745a98ac882cb588c437411d822e0474514827904ba2e14295411d822e149408e81371085047608b837714160d1419f825d065204741e293bd02ca0664077411d83d2588a08bc249262a0474124870f022e05fc2934249823a149438a81170a5504763fa8c13049228a408e83eb048608a208ec249186628a4a56878f153e016c60983f5005200b41e9811d0f06282208ecc330a06158408e83388ac3092454f805b07ea0f441e98c33145252b45fe8bca823b2a7c1248c33145252b4281805b07ea0f441e98c1310a606ac2a78aa30ae604742b0860114fd2ff6763811d0a920daa54fc377049201642e883450266262c20086a9186628a427f878f0d62114c2288ec70a9248940e083b704d109261248c170e2a4d9c60984d7153e2ff45044a9f96862a7a622c0a9092130ce09b95ec984b1774611cc4f183b155c63a4c17822e13fc60984d7154621fc5044c1398261c4c08b966d0a4d304e3898117145213bc3c78c98822f07a409b8116981f3eb431445618ac204742069156981b42fc313839d151910f621e80de90ff094c43f4add95e217f45724ac795ba2b1a604c25b1f612fde31792e297e7026421c80ce97e31a6c1ed4173a1e605cc8344be38c5e3e4c2d98b770c4d2f7631893a496932d2407a4bcb96862ab25e2cbc50bae17648ac4bc5a1de175487b4bb584a210fc06f8ad915192eae4c58ec2973f1c4c645443f9df20944725843f01bd280e5018622973310fc3104b7785b20a125b3c6230c4a026406c49f986ee1c3c1e2486fa3ae0d120c6c71306ee09740c683c5077a483c43e89f910dd045e1bb8117077d2b2638791a92a1e1a74564909d06792d4e1bb87f52352064434e833e96932b649178490966318e41f58f3e961f10c406f487f86ee0c94368887e8cef19dc607920b1a69045e19f811703292b769a48b0e8ac32b742fe8dbb1bb615847114add9b8a37b42b08e3695931c54699444988920f6a545ca8b0a0a13ac5644a8b95ba13cc6d84a7f951629fa595c6a707b52c861398b7a962330e42f78c36961f4f1c6a84b0b84e62d3257ec4730aed29fe6d78e0d0ac229fa545d52f151629fa57cc01f067d2bce2bb8ad981ba0e724c8c641132106360c691dc95af38142ab8d8e958f4d0c6a64ac38dd241b255fc5f715c126e67b389e713710b3618d8499059a2fe255dc437034e00c255bc21305392a1e588864f1901295e5858557161d293e5b385571691291e1c793a2947f53446544a1da8da35949d9438995f2155c57e4149871205241a749fd819a035418c49db8aae2e7a4eac26b28e5273e29795989393058482049a79846155c60e49918cc6458a27bc69d09ed24ae49584ca92bb0b3c12a492f8c6646ba495d59709751d7e06e875e92031ba472a48e586fe4ac246dc695215d20d607188348ba3009c2e848b5900624aa1aac70f1d9103fe07f8ec4822f0d5408b4827802e1bbc37480490096574a40dc6331d79166e35f859a8f4b1b4c4ea47838d6227223afc0d712b91c660e98fd0881700ec205465185c63e522e8c0191439168e0e68f688b1b1444aee40478122011a114c22907c5147e8e58cb88a07472c0b083291e3113e666c8557196113d634d9498896718f4055933e851b0ad414682b2893b126418d828d85f20a321f4d17d0bcd)))) (q (q (ReplayFast.packedGroup 6 0x18a42ab855528b20e1c66444df80da149a269c663025605bc23685af296d11c673680030d6210f4238805909a605bc1fa826f113e148a269c02f07aa0f9c305822b133a0c6a238c62f02562bb422bc16f087316cc177cd9b05dd0f6e001839703be00e43588717087a471400886631eca23ec1ed84570872281c09b86a90d3a1a9c19495d30a9211cca5b443983be000c8d881f702de070401683d307ce4894269872687b710e450381370d521a9c92183db02dd10e600191b102de16bcb2b852909bd077e0ef8503013205bc21c8011089f10dc6b641df800602640b78439086e00b423886690cc63d9416e844f0e9a1b240ef474d80061c5c76991c4889f489422794c12c86574a393cafd0a9116fe494862910ea170c24a85970b7e12ea30ac0d101a619aa1f8c66301b2186c30a80d507e11b8e16983188b87170c39346d58d821c0c5d4885e8b870e3c60f42179b2e4ea46c94117842e045a291c5230dc504e66ca86431b31033e2e18bf324ae04e4067822317c51996aeb8d948c53207c1c395cc8b8708c486d41df8b5e077a19ec26912ba099209cc6e7068a0cf409c86a90d3a1a9c2e1460b8c5e3b0c5bb86208b871ac45f98bf68b6f38a40b043e38cc60f8a122c24523d515d649d91428ac32bbc5788a6d1dca2bd2281d2090d2e286226fc4e32285133e2f78af0899b42e40b89072894710f400843c187822b7221fd171223e182c8bb443d8dce3952211c8fb07c719048a343c18c0217fc57143b985b63cc20a1c6c902850dde068825486c3149c29786cb24110a164bc8d9b05090b865c5865527cd0b6e43a85f312510a1635382ef12f1000e00193890006014c042828518650b1e3228dfc850b000c0298519058e014a122c2450bea17ec70b418d831a29fa0fdcef90bcd05fe2d982ee81034314177401d850a280a001c00300a600744e3922d084500760bf800380a6120c029837700060cfc194801d141621f411889790d4e1a8c35486b1010207ec5798efb244a06fcae983af07ce0f8a0fdc00314160204281805306ee0cfc34e91a9003a08ac43e823112f208cc11183610a520b6c54683b90516198c4b682e104b207ea1dcc4390ae90b6e12b82da86c31a9c34e83610a6611b4a5b42db84ba0ce427185dd11e902061bb8003067e0ca400e8a0b10fa08c44bc805309ee020456c82db263a05742b084de8103014c1bb801d044608ac118800314160cfc43e8979065213dc34e86a70d52020406e815d0782137a040c08104aa10fc18883b9087a574a21fc0f50ac207b45879656887b0f9c225965688630a1417740818bd20d84040941a86c317a4041c7e705dd000e029848300a6000c98a801d06c214a42718005009a020c211c39312d90f5e2b9843c810721fc0999315067608ac11183d7010626421ebc24f2c1d020e14280830d322cc21b0c05300060d841c9800512d90d8600186d30266007419d837706be095c12c83bd0dd60d8400283d686c30ddc00e80030da60cec1af8257077a1bac546822b04a6093c3f38361026608c411982230d6213341f885b71c66133a1f8c5b316ce082433543d78446014c358898f08450bbe21c8ec2810721bc0c083608007014c241843f003a21f4111805f01060fc419d82310d62000c3748a55149a06ac07a89f915e61b541eb8548800710fc2818133003a08ac43e822300be020c1f8833b0466014c1bb839f0d6215cc25187f509c61b5421883e71b36133c7f08ad9244a38fc05b83d705de06d40c6913b230640e48c2800322510bbe2b9818d05dd133e1de84cf0dd60f5a2bac5b30ae910c63fa84e30ae610c2267ca8d01ea06d422c44a3887e140c00e887d0446017c04183f104660ddc294870f077a2b6471f8f93099e128c50e85ef03b9128e2519546899f15cc53f94cd18e62b6c9258daf028a422a251c5ef22d910fe21f801d10fa088c02f805307e2133cb0f84370945133e374823110fa088c50b805f06760ddc3588437237615240d881ab099e0f1471986f308b110fe2e187f5087e35b22e1c053087e170a2efc5571c01170e28b8d6c8aeb188431382d9181915be6ed85551b0510fe21f80108ac3107c13344a387ce595a21fc01d046221f41118a170266036447e805301060fc4115843f15b2218c71f8f80887f03d4546874f087e13742ba92dd173110fe2b0841f138218a41334083803a21f447e80530686014c7a086b1003a08c4111833b10fa04cc47e811d09c614a428189e707e208ac2b9843f00223ee40418f8b2276128c338869b230a177c7d68c24887f1b9c251843f10c615bc4e08c0e8adf1a6c2b0c43907b510fe07a8a8d03da3be421f85e6894738cca7c411d942e268c367811d01022ca221ec08322c110c653f916087e3014c17f887d12d90f8e22783da877310f42b7422987724bea0c6c18d042e17bca0684a2842f19946f2855b1b85063608b85ef2055045e3328e02814341846ca401d86ee30848f08327003a0c4c3a68261042e3f82041cd551b5a42a42ad8dc8803b0074050831a803b02843588377068a4784351869d0d4e0c9c610887d003a481402986a904520984041834304aa3f8406e80f50aee06ac2a54083814209843f3805323c21a748d482291842007403f887d07e20c9c194808304aa3f8408b82dd151a2d9a041c2610d620ddc1a291e10d46) (q (ReplayFast.packedGroup 6 0x57aa013c37f003e296416d8e69004e155c7058df90bde3802013c00305b6009c1bf801f0786084c5608a591cd2088c19280830d620cec0504027803e2b04177802681070dfc16d8003003e2b049c48f5514b20f0c09d81330426088c04181df090e01640b78d6d07ab295421b84de83bf19040ef8e3719ee2e1c70f8e311b820e1c75841df83be19041ea83d90bde38bc7138dc1070e41521ecc3d523b617bc1398e2687ab38545ba83d51c350286a3480a10aaa378c5af8de907ab0bb415043d3957212147ff434584b20d1404343d18d9a1c3436f43b99abe362c1fb8d0a87432514711437784ce4bfc5aa406d80da386a1b1d36f00210d1673d835e867f420c6d5433b9a3e50843a542ef890e0a12041c2ef01050ca619284008107036404142ef9f5e3e840af9662804f0c9420082231eaa04ec09982850c5e495c01382ef1fa50c9e77c8f8085b7013400f42a988e64002142c37f0006016422b426fa23a085c8c5425184d63f6a0eec1dd22d908cea669542846316b4a0d422b82161c6210bc26b03423f6a104d295087640020efcced0bde33920cac0d10c2a083a0bec5590c7e24e20a1d39107d104de5b485571695017603f805c825b28ccad5411d809e021a00fc37f003d033e2da8026819b58ec18c408385de00c2040c5ad224e42fc313406d84e62dd201cd41508b1009e06c83f1012e2d9a00fc039090e01b401c8003072e02040088663003e2074211401f8072007c0b78027002a024c4bf88a312820334040800300220e5c036817d019e39b41dc80830b1e15d2067c8fb072e0f8a00fc0030102004401c801f103a23ec1cb806d07c5007e01c811d003e129c358870d296a04b436f401f823a00e400f81370a423e3a00fc039023a1c3457c8039023a1c341a98e6d00060e5c03681211086007c2008213019e1d949fb86df0d3604b634c84510891007e01c811d0e1a007a08ec06d0102198c0018011072e108a040c0390dce020431793f6819f18a44948f3107be0f62041c897111a17bc4444081807212040408401046601b4504408180720204b1e80ce810301b43538fa102de006c041803900da1a9c7d0816f064e006c2408080810708ac1424081867a34bc1bb817c80db077c001803902c2020400888fb023a100448a962f0b5e00a419f806d20a6281c2db83970106050c09685e70ac209642ba412d825a18fc0ca82511155065647d83970bd21acc0ca8209042e2a4459f8fd52b55085e83f85dd0b16130462d4209872e133410441438006047448a8401010204b4036803902c2281c19f90530b6e004447d80831aea050a0cacaef15ca2bd47588a6c828700a4133825112d904b612b85e71eca1b8a041c397154614ac1e088430ae902062d7811d122a1004111808104b2179c3308430810304742d789150802020c2d7808104cd047601c806d023a04dc5c281eb037e3d740ca82591f6104760ef8143068a407c354803902c201b42998fb105ba096408e902927a6152409641438a663ec416e814327a60aa47b283270676085c1f3817c842f000c7b2826907a61b8a104c397074224341cb914311f624a42e185fb207a30aa0a1c06d06523ec419d803902c214cc16e80290cbe07bc455814282c31c348374143a6de0584551852b0782214c07d817c825b000c00888fb065205841cb888115a5047600d8029050901b601c86b100da1004503833f044608c40998363023a05bc104922501260704367895b24ae26ca08ec029023901b636780390d52050c096806d03bf00140b7406d80721b3c3548329165213dc58282dd00da1a8c358862f0295050e2b593e10b0504b609b85151f1d00e600181df042e120c10b80391f26050c48a894911b604b20a1c003042e113c0708aa300723e4c00888fb005e0e5c145826f07a20f540a1954f07b644842f985df08e1050e0168b290bce14cc2f18401140e050c12c8a8b02c215d421f8aee84df00bc145800300220e5c497844f154623ecaa782db04de2ca41edc3db0be6177a137d3670a4a459c137911e889f33d49048a4b06c10f6e6c88d8b0c8e366216dd169224209be1ef8470842f00e40018f9304de200c10b83e70772127210bc0391f2609bc00182db042e0b1c401839707b6140c0c6857322f10f6e2028f9300220e5c861844e842f000c1cb8803005e3e4c1e98d9b07b600bc7c983d31b36000c1cb8523158e085c1ef91190be617f45908e248a47000c1cb914685b700e47c9826f058e000c01c826f1f26004447d880305b63cc486184d30a0710dc25384df9d8e1522269c18d0ae6459224ec397228e0b1e10b855724964f141638350889f3e4c320916f097a113c8b991c90a6235b2238cb0b1b210f6e1818b630aae36146bf8ee51689085e10b93c327950f4e115849c84df00e42d783db07ce0f4c9e6826e87b700e42f58f9300220f6c5518fb90bfa553a1edc5af27990f6631485c3117a13a42df43d38b5e2fc42f142a98d522caa137c3d107b2179c299941b0802281c29494f683bf05bc02cc2a9236100e6001839703be00e402c86350cea471202cc1df00060f6c73684710cc641bc36486f309a601641e9816f07ea148c13743d383be0f6c23886630d9241bc37984d30ff239b40018397005a0f4c1ea83e7296e0374239854909be526c28191450cee29fc2fe8a1c8a07) (ReplayFast.packedGroup 6 0x2acc62983c50572444a17bc45b225e1c4c3378f57073e0bdc88980a3078b1c4c1e2924085ef03ac0308347011e213415c82f721e61eac3d4929f257e1fbc83d8835039e40cc0d6909e8ddf2854a278a0885833bcc97f82b084472bf411141ff83fe0b043ca41bfa50606fa375d2eb00021d4235cc4472c891ace8fc833681570de407a926d072602aa2e6c5cd0d551a7698a852a86cf0d9c38144ab8d5e12aa34bc48302dd19de321859d1e3a4844416882f03421dbc4308493279e3c2451344ab8da212ac12985a529423b4c73b416fa89205ba336c633290659c4401803082df18cca418313240211b433a866d253a587412795ad02de561a33ac5a7103519a62d38db28cc328fc17687968cb32afc55243f38d9a40fa0dfc021037d0fae1f583f312e5003e377800f0d4a122a2e0d4431b2102ae05580de878b0dec1e283bd03da0e4c2e0461f8042071214fc7b70f621c7c966829f13da442a2f5d4ed177d178e93d80b306362bb410281c3045a2aea238c4711b3236547ba8d908983094c00184c1185249bc13245e186f60d7454680f5272206b415845c18c56037c32b8469041d16fe37986fb0789084619582108b6f383c2ab8d988aeb1a944be848ba506293221ac27905fe11da1fac0031ada113c1fa848307de0f64104869b094210fc52a42098c5e08242ba84d287df0fbc0578ab887eb10e41bd858307ea2ae427b843509162e7c77a944f12121704481458388720dec21d8019015e182c55c86a5086210043f88efc841318bc10485759e2a069c06745238dd2094c2919283149a1b3435685618d4a1aa473b45338a464a0c0018cef09820604a89452384a6147ea25835d24464692260c32d021a130228bcb3b0be62df2283cc150bde302a09ac37904a607a409a87a489ef2ae421a8c4489bf1b4435389e71f761722108c2210421134e77e8db3145a547c00944cd8aae29ca260c2532895015e02b823a893b094c77c85e4890b2db42ab8b4e88e754d45fd412b8dd204aa22bc28101b5020e24283f480d31b9c0344029ac4e4e441af4015802a00a4041443f80560cac12596248047008c2dc84830f1910a606c8db288030fd47ff94fe85531ecc3e3840080470aa42408022878708ec1028e70855316e43c6411f825e1ff2013c2a90c41008e2dc85ff168617ec011811f0a0d008e1e180b30b7200442ff8b430be2008c298843b1572106c8aa915b212a4e3c96b402388b200440018429004617ec0138213087e08c431f821f0f86067221fc0030d721b6c42490d50949009e22c80110dae1b9c21483c30b7217fc5a18499004e1b3c30f871715da028c20d8f56804f1b5c22c80030bf60f0c1c085290d72147c83d84a520ce235c0134023878602cc14785b90dae116400886e70bfe2d0c0b3808500462ae420d843e804716e400185ff16860f0c2fd8005085227ac35c86db10921ecc2529141004510fe21f847280470c6caae8475004510a62f885fb0b7210a451143c38bf60f0c283800308ae0f0e2dc85ff168617ec08f85b908b200443178003078616b424e843b1b6628b404087e7141a098224ec0030b7217fc5a183c313d617ec53f821f1dae5162239c71701451166001812481b756bc06d4125824a17fc2dc8481168504960928011000a16e422c844f816618bc9d2837b089e596222cc12508b200442ff85f109060ddc4a88b35187251045dc4459824a17ec283812508af17ec25285fb0b72115c4cc892688af17eca208f9b1696049c53541258bfe16e40928d211685049689885f10bfe17ec2dc8b43024a464c4f58ee72bad04962fd85b90bfe2d0c0f48125024204c47cd84a4886b18bc06e843508da083a092cf2702490efe92f83be841318bc104444f83da18f40598305274a49ec13f80df086a2bb423a87e31f26518a224c019051910fe731883d1d1110c631a871323d1108e34b93b0826b04d4a7f43d381520f4c52e440b8c5e10ec6d98ef920010e76086951285af0e7416b82df1f0110063ac8be922150fc6389837907e10f8e1378db30f9a18fc1f1417da7de05f476643f192021a446d98659104102c605883ef15710fa68cb87b50b350f8e43293ee87b718fca8643d98b5a511a1eac26b26b90f0e2f885fb2c1a284ca208b7a86ef18ac41d43258c5a0c921a2c32121750cee1c391348653121c45940db923a036a192c0dd250d0bbe0e38d7a85b71f1c748422b88ce08aa142c37b296909261c08ac28447262c51d41df815a4e2a0b7c80b01e902de18280b682b7170c79883f710e904ee1608784825729543c14059935a2c02016c3e72371009e6ae81451899009621d82a4803f3afc0084003804e00943678003003e0c94129835f1f5e009c19280030d9e094c1af8ce902b60ca2012c01f2712009c00f86d1064a094cb12802511c9009e013801f2566009c09586cb24120d4c00f8ac1050a000c736837f07863d5402c816f27120c9400d802d097a1ac428b8345027650d41bb86eb04ae4a64331840b0cc60b1c93a413b9efe1bac36f41338dea50d2095c0271cda000c1bf801f158250ec7aa83c30276088c1e88059050a05bc33183d5058e134a050c5272565020e1fa812a804f000c358837f0106007c19293891eaa0f0c369813b0266088c0138635090e01647e984830a5e0d1412485e1131e4a649ee845908f2))) (q (ReplayFast.packedGroup 6 0x1b0432a8d170c7e2cb4518838f261d028605083571a323d0c1ad84471ff90d5e1ab8d1b073a17ec689439d814224949f38a1106b70d5c68d80a11d5e2d0a1abc0a10b5a4f32050c0a10673004468d40a19a2e000c5d885cf12ee3d0464a8d1d06ae344c2cc83391a32190c1ad821304360284618831d0d820e2ca84812320aa217405e87b3105620fc3c491f72b120f3c0848ee081431b24a1a92b304a648ac38680a104ca17940c5897c86b734747a08c950d92000c5d88977184e30c4a1a92b304a648ac37a870d21be02842f2849709bd0ce61ab8d131a3a3d040018bb1031e2cb410c833886af34747a08c950d92345c0018bb10b4a2844a5085e5165a30c411e831d0716478c09187bf1a321ecc94b8213043253c46894339965a3254aff8d1682471b04091834c864b354c1c38ca2861f2e4c2ab8b8e85ef019c048845d25810bd68e3884e85e707140e0810f24dd0ace026802284eb3fb47f885411f69093e315867e846f09ccb278f172a51089e6278c1d044e121c64642279846089c11b424b8d0e0f547ee4227873e373c64880031736092c2ac82271845092e125800317360c7cae5870704d6217443287c70fae43440d08fdb049e2c5c059838124f6070417183a6849f32246118c4f0c860a3c2aa8c6900062e6c1278227844e08de11b8c2c84bf167c19290be849f2c5c648824f10ba1ba441587c7063e09cc9ae9529185a31fc1bd82598e2a3bba127c5590ad655dc38042378dd20dec38a84870902323461f8eef0bfa31fa113c24b073e089c42e824f2ba232247809576844f0c7cad789330f8e20ac868935d034209ac2a5854d1fb61a4c34d86a50d52109464495890c2231fc58b82370932089c02c424f985a536cae887072aee1564948424b8c7e190c3228c89227232120fac6cf1ff1078e944926b098a118c45f900883ab18540fb41bf84fe0aca0adc3970eca056c3c34141ab864f52050c04d001d01de3c481cf02164c8a007c077007e149c05087f9295a0f5c7ab86d10a3e003c29940a18a4e02840a094ad22aa3e741dc88931086135a0a0c52700ee00fc36691f10dea0504077926f23ae56d20a0c6cd09de45547ce914d079243cc1a384d710b6458c91184ec81434acca5681bf22a901de02680a1007e0754184863700ee09640778381056901dea1d852d295a0c24897828f0cde093c7f780eb02820e648a182bd05ea1eb439d8f9d229a135c01d807682830e040a041d5814250eca56852d04a6075412d825901de58d428b8b7483ab0284a1d8253049607520dfd051037e0ee20ead4ad0a5a45541dc81bf20a2015c7ce90dd09ae315469e41bf8bd62bac1fb8bde833f49749de40a184a60284504414199de41ec19c81c903aa4304703914280ff11b4335403f80fe00fc2408483262a013429484e3095606fa01fc04d007e01fc3578561262a05042958a2882834c5429694ad02820c3434b4141a62a51241eb89910b4e134a01fc07f028209647d1825926de096c98a839f01de09d44e8852b09fe444cafa912f21ba40cc15c803f10a90506129807f0282067c02684d5262a138c2948697037f3e7c4c8414180fe013498a84ff0a56094c127824b01c226442d3862d003a044e182814081eb1e6c5e2407f886a4c5407a84e30a5201fc9378113021e013452683d680ff06fc98a852909c6414407a807f03ea4c54271852903c63d5c3688b6104a610fc4b98575160107d60df8483262a0134271852907ea26420f1c57303ea458207ac1bf262a101407a86d104a60d5c21f830504ca015c0f140f5837e4c54202839f068e03d4182825f09c614a47f781e305e60ec401090c10dd641ea179c37b06ba4a0c0c0839c83c7138c2948fef073e414401b82f3076243044b4830f03c50bce1ae91432506427c1b49113112258e212fc0f506260c1498a825709c614a486e804d2a9e47ec10c850681eb06fc98a8405068e03d41c9847f04be138c294912f1fde0bcc0108c29106e41ec01583c485e73fbc8978393073e0bdc828835b006e10fc46e933705e5158634d856088ff03d41c981bf262a0e7c1a3824b253e138c294912f1fde41ec17b83c50dd643021e2c0eb1eae10140d581b503da427c81980df075e02340e7803508b6256415f82b922c6444c30c917c85ef44bc83d833903ae3b1c8b040f584ce03d40df9315080a093c17b84e30a52450c8978fef20f603ac15e81d5067207b40d5909f01be06d4046845b298a40ca19cd07b1fde0d1c19c90511d2604148a542f781ea4c54941818102be0464526857309c614a48b0905103eb0dac5ea8127159651ba0dfc1bf0e2a0bdc0fa8279075a1a74824432d890e282217bc1f1037d07d650a81bf03ea4c541968087002e057c17b835c865b06fc98a832d06262822196c7151d9207d417b835d04be057c015801704750bde12780df08fe2822123d0ef08c643d20dfd3150a5a52b41bd86ef05ee28242e786d104a610fc12381bf01de187ca25832d24de07120dfd0c1061e43cc7f781bf01d20c14b1c80f32226116c3c9430f8392071c83d9283213d06fe1bd8347037e20da123d0f307260e7c1a383b1225e0aec12392c50f5a0bcc0779623061d0bce879912f05763fbc12f80eb05e60a3c85f938721ad0bde1c9837b073e1c4c1898ef5172e44bc06f82f71fde03bcb11903321ba) (q (ReplayFast.packedGroup 6 0x217442f8a4f0f8e20ac2cc9589223a2f84aaa451796ca155c5a34507819218fc1c0837f07121e5c58e86fb0d5a50eca418a5700b2084c613848480b359c4a0b9333088e1a9435386990a9e0d640d3805888f34fbc24240c987020dfc1c48797163a1c2c0648841141e0b8ca1a8a57070a3a141d182130fa6505c99987c7088e1a944a9911c8193120c37d85b9002a283c23c80c8842f1b041c7870310ba1f1ca39821725d1140694b84ef84260d8a276c21309bf0bb4a1c44d79006417c45a44d58f2e287451f94c3043e51c4a2c44ab8d921b3c295436592e60d9224ec4331d4511f623e8548892f4e6405983810c7608bc2d5828c88ff11fc09087590f621ecc96687d3110a3a4223fc0b307023b440e181db1225110e1dc8e2e886b56bc33643b987720eae2218ced08fe0b8c1d595bb04d610d4700927b16fa0bb42438e2a875711fc198844319da10d470083ab16fa563c1768e151c56120407043ab875611fe2218ced070e0e8c2b687d30f8e3a4488581a104d6084c24c8b7d04e6389c7ed907888c70e1c05984630fa61ecc3e3875927da442a231d61525fa076c1718ec10636068449b44439b16273c2ef44358aae362a1fad44f07af198c88b43c58dd23bba1dcc00318150ec647d802312510eb693b8ef8874f4f245e0439d800613221cac3cb1ea2517c04f43798c6e21e21adc50718050d5e4ed8ba2849f0044320420f841e096c5e2420f8baa3fca0b7c607085904be2988572803b4e647cf962b00061b9c00e86a1007d007600e862d290500760b794490c5a169c00e83932c76277207bc0030dce271c1c980f7000a00fc1a9827906260c4409781f3115628220f9c9c70dce09e41d68258825f1b4c2d6849c81ef271c1c9844303e603dc04c812f0626093c317820e849f035c04c80971c7904be06b8099012e16fcb2a820e81ef271c1c98476810318b475f8a111006417c09781c5089a0202050c0f71a9e01345a1801126de084c357862d0dce30f44c689891f0615ec3fd8ca11a1202842808d510716000c1178bbd16720c74613952b28721cbc23382bf039a0bac54b40a181ee353c0268b4300224dbc1098c3d0d761b6c42487b3252e028209fd3e90eb103de684888b0e1a04fc07b8d3b1aa20f4461e86c10642093c006835719420d6c1bc8aab146e34242ac84950aaa40c469285950b320f8c6a44379828a487c4b187c10ab21f5479e435b81ee34ec1e88c3d06ae3284127800d06423544360813f0a422aac684921f1a8a12543df8d250f8e20fc137861686af1c341e8837b03e20efa127c6ad0e1a144c8b586e90e96391cad1413f9aa204fc1c78c3c84930d4c006413f87a23e0a07bc0f7155604fc5308f82827f028407b8aab027e146c006413f9aa230f41c7824f19420c8407b8aab027e14841248d311a86157c837952b0de650c209fc24f19420e5c6a88c3d071e0c8407b8aab22860fa43d887d123ee585409081db033204fc41c89631a62156451b424f9aa230f41c7832101ee2aac387918920de00346a191bd0493354436084e10a42342469884950abe4be40aa903110be176c9d340f781ee02820aac6c1069a571c90140f79aa20c7c7c183d106a630f4006838f243e1efc8e38d088143000c5de400d86b603dc64a80a11a263474006863302aa48044de94830426092461892970f624b345968a310cea345a124c00d2876013468d415581ee3254006871302a9066e1c78ef6801b003468e80f7192a345468c8645049e066c59687351a2e167418f82731dee0e3c98a8c308337093c0068d151a3a346432280a11a2609240cd90710673198c7b0424981ee3254127870f0142344c1248d0f0aa63442127cd191a3600342fa8d1482ab02840aa8d12834709cc945875881ef347400683950142344c18f838701ee4f6c381821310ba21943e387d726ba4bf413582e305222cb431d887881ef0284689800d1a2a18fc32286471a32345c2d3892504d656ec10993328143003468a8d1d072a02842f88d1b0bde346438580f7043257fc9ed856d1a2e18fc171824e81ef003468a85ef1a322cb40068d151a3a02842f88d1b287618dc0c78c310c7e309c9f7821310ba21943e387d701970e04a1240a1801a345464a80a10be2346a050c00d1a2a02842f78d188143028410c80f68143032c18f92f70f621ed405040f7861a2cb2050c00d1a3a0e54189943b1dea513c050865b186203dc1c192212b0d032e18f800d1a3a0e5468a85970df60de459682190bde4bdc68c87b1232e4b343928493287626bc618863f071e4ba438481a10a7e15642a58d0e81431fd477a81930cb5003619c800d1e823252006c339001a0d5c618400d834634640658d1d1a26028431f85cf12ea25c4006835b80062ec2006d3ef10ca1f5c42f87c110ba1ecc1c58c27063a47dcb0d83a3074a085410d91e3162607244fd810505d21d8c006871c8673032c0d18d191a2617ec68d41a38142195419c835b0612028432e835b070202cc50c81a324f50d6e0658d1d1a26028431f8b2d00062ec410c835b1862309c64a84591e82346a1adc04d1a360d5e1e88d110aae33f2065d44914222cb41ab8d1906b6346c7a08c951862169406582ed00062ec410994391a390d6e61880a10c7e4b0c001853d1762084c94b87b1232e575468e43578b4a532c61880a11a3a) (ReplayFast.packedGroup 6 0xa0402d812b044604d422740c988760dec0ac846d07e218f434986f10d223bf49318445145d017e056863d001e0dec064805f087648f41f8815908da0704378869124c60b5c4df41c188760dec91e815908da0fc40598ab900aa1ba431e8165145a4004140846f014e016c4c7811b065e0f9c02940a78c7a0fc4053840a82cb1a9c34c85b50c36263c24c415981662ae402a843b0dd218f46d992510c4a1a9435386910d3209fc78a847d131e0592064c00f015a044c05b8d6d08b2287202fc00f015a044c05b805f068211642db405f815a02dc007815908b2308c36085c10b320e3c064805f03424ba43e688650e0623b431f8ef11f71032605b8c23071e0c8436080c903424ba43e487cd0ede219425692030afa35e2064c4e1015a02cc05b800f06f63b040e181e909c612848dd81f5084a4914221405f816e308c91e86e9015a02cc007837b1d82070c0f481210e9e032422280dd05f60bf493d827d063610dc135821300be567c359947282b3003c0568113016e0044aa740c9801e07b437480ad0c7a02dc2a5854d12aa1a4c2198529076e0ebc06f85dd05aa49ea056c0b7001e1e5c05680c914ae11644208485002204de334863f042d032605b804d015902de05b800f0d5a0dec387837f026e032428b87970dd21d4c2f7884081933d0400740b7801e1cd43988f41061a0d5433180b68163070c13593fe801f003c06480b08287000c5e340c98192511400183812b3e118c2db41338006567a08dca552bce00c2064c04d0192125c4cf85fb0bfe01f42418aa281930134064849700462872064c011009a125c0118157068205f442e87c704dd02c600780ad0f2e2c7424280b10ab203240268a568193004477e86a507c502c600780ad0d6a1e5c58e83870e0a21743e3804d14ae09bc00840ad96d62d3202ec31f070e1af4323859d218e3bdc42e87c7107e4344249872880731afc35a8b56801f03242b08039163a003c28b805d14ae02b409b826f0f9a2194ad98484815b00e40648561001e145c52780ad1082090c26b81a7095256bc2a78559084a51ac24240ad8072293c0078b1d0192017452b8003071202c409b405d8a2e04dc242800307120e1cad98e3b10ba076c09982a8801f000c01c85610dd2032435686d700ba50d412992b32892147c91e86f5015a425c608811b001e06240c2818b29fe233208dc253252a134477e85e7266a59ba056cc872186148a02ec0390ac2000c1c4831f019204dc58e8a57070a02b4420805d028610ec52780b1890a190c296405d8ac200e458e80c9026e295c0018389070a046c0d092b90f921f3418b886523ee04840ac80b100ba0702058c03914ae032409b8561163a13dc05841c1812a15840d389e700722c7452b838503424ae43e688650d920d0c018824d0bca18fc23c41598ac2000c0d380950d921ba435692b702b200e458e8a57070a000c1c481a125721f1c3e983a305c61f243e0831f19be08f48f184848287158401c8b1d0a9a15640a181db126a12120a1c54f0952129c00183890d92050c3d891f7024206f404980af02b353ec01841438a9a15641c291972406121208dc0030712084c94b87b1232e4b3413780b1949e542424240ad8d921ba4356863904864d5c26b85a52502084c0d384a92b5e0444397854f03b64ce202ac1a709523c5201cc561019201540588039247a11d44b68ea324f60c6c13e80ad0d720f9c0d38a40815b0c6c1168a55092e0e0437486ad15da178c21b94211482069c08886cb149900e6059863d247a02c41c086ad015a3b1cad780fd0072140c52084b281fb02cc31e849707021ba422385490d361aa47b684491d2902b691e80b10dd21ab425092950d963a8c93d8bf901a2124202ac6c9016201549c885e90b62050a02ad23d0162056400180552b5e02b4b288e72815b056405880552b5e48f436486ad015a1264116905880ab046c02a80ad844251fa02ad23d0d920e0435680550b5e03f40d38031148202b414686f30dbd03f6352854f093a49ea02ac3810dd21aac5808543015a08b402a87231e8e0aac0ef80fc82371b2400183810dd21ab4353811b065e069c08883a882371b24a7d40b182b21ab49cc923d01621b242d692a1041228b4318800307021ba413f828102362c0411681c082370cbc08d92a90222079c07841c18702005c056832f056a1aac48c85430381082605885ad247a095c1088307081502c605882090422095e116822101b508463188381056a1d6c0568456841348f418382090d4a24e4236840a841315242208ea2816318c41c080b308762ae4013846b0d4a082405893d50b6610020acc159042248f412b822d01b6295410486cd04a61fe4950851f09a215da12bc159070248f431880b3096606fc51a83d900fe3b1c49c415987320e0431e80b3058205649c8825724f50566110822d247a2954059800307020d74ae28a41086e2bb42a483e70fe23b1c0ac965887331b3437486ad0636126416682f927220e649b945758c860c6c93d821304d63dd482a918d105915863cb9459147e0e1c23f853e8abf166482a86831ded14ce4db831b14f249ea064c6ad0e1603241bf86730dd214cc29fc003298514ce33986e928b228fc283c38708fd0dfe3cb863529690326064863f07020dfc1c48b1d0a0e2104a1d8a57090a14b63cb93ef042e))))) (q (q (q (ReplayFast.packedGroup 6 0xa4109821929e2055a054c0a9016f00b400e89a6815300b4001830f043e131c02e80310c95020e01688ee806300b4001830f043e48f4263802900aa19b40ab80230432308cadd826b01b900b600e8029051e00b40018113247a020c03e8fab094a02a424d805d15ae18bc21c843b00aa00c2054c003094a00a400e807d01522b5caff8213043214f418140a980061294014828f003a01f4317843900aa16b482d8a2d060609ac3264083822648f4014828f016e18bc21c843b00aa033c2d6905b0c16006409280a901062ae2092d1390c5e0eb2067c113016e015421d8029051e10e4317923d0063036406786cd032a04941f78c87218610fc0184125a37212442368938819f0154317811b019e0fbc504411b887618bc6d9846d200102de014828f003a02dc65b835105da09cc08d82c70cc642642fa85ef054216dc1a082130d9a41749249116823700a4147835104e6007408d9673248239ec7329106823701342db40b78052000c00e811b0156017c139831f015a0e0c05b81252ce60134a224125803a335a05bc029051e044c08d800300be0c7c055864304e61ba42e786bd0b3a3c742fa8663016e20b435686cd0ede445c2498eda82370e1c064c02905da000c1d187d1232e4e8c06484c904e623b434180ac81930e8c3e987c7005215b47488213043209cc035853d0191044e001801d00520a3c51f823328b2530c0899497044a0e1c18f80ac822708cc0268d6d0d9a1ab400e8029051e198451f86e7000a044c50e85a728923afc26b81dd07d6173432286bd293d044e00e8029051e198400194c3147e08642b640ab803a13e2016c02d287602aa06eca2d0d4a154477e40ab8052007402685b7288a02ac00181132b3e553c10c92cf2bfe0372089c48301c10376add81a104a2170205bc01d288a0ee402e959e815700741c39444805b50ec016405f803a0d5a02dc6c507161914977401d803a013402d923d00be00a414780ab0de6037421c805520b6016c02f80dd227218fc00e845902ae02dc1a040dd80220072055c01d08b2017c02d86e906f63bbc0ab8341016e18fc89c801080bf016c055801d247a017a055c01d01ba013405540fd80060c3a06ec05b00520a3c00e801101b310ec02a825f04ed034e13980ac8157007422c815710fa0d0405b805b00520a3c05540b780b600a41c7801d0472085c42e806b0f8e28c2055c63f058e015405b842880bf02ac008401d803a04cc98a805b0dd221b439a801d00061324252830f0642017c014827306da1f2c417801d29723d04846405f803a0e3c239401d80b61ba402f86d901a616dc7dc80d90b8204dc00e822681b300a4139860700be034c2db805b247a0c7c1bd828f0c8602b41c1838f184651241d583f50d7a0a2c4e88d9b0cee00641b240d380b61ba4357837b0e1e1d4a02fc05f2a9e0c7c02d8029051e1cd403582730dd221b4181870f06f60d0432180ad07060ef4b1f91171e82198a056c64306da3bdc3e6868110ca23b2035d5411be9017e02d86e906f6017c4c2806b015a00a410c8fcb0b6e1704014828f09b23edc23840ad80b600a4147805f066210e402a80ad016e001406c8031145a0a0c51a80d30d26134a069c05b06f61ba44c28029051e10e40568055016e03645168031050628d46d9863f0416083421d83c30b6e134c10b869b044e0d7c1d98260816f0fbc2c140ad83da0f4a035c05f00520c7c10c805b06f61ba44c2871323460d64014806b070602ac2e0859904e650ac77b40ab88621c4c2bc882080d7016c3898431015601ac2bc832881570dec02d86e9130a1c4c4d780290b820dec31f823705c60ef202fc0ab005208643178635063e017c13980ad07063a32056c0ad016d017e56b85ef00bd03266fe85571b0d02de18f8029043216ecb2740ab8052086431785c10156593c91d87a2815700a431a862f0b8202ac1c180ad85c62a32055c59904e60c7c10c8e911dee1f243e5831710321c7c19b90132c9e12e43388d9480bf017c2ab954480bf3d046c3405b80b618bc31a8639046628740088d6d1e8217bc0ee405b8006016c0408d6d0156077429e805e815702046b6805b0be228744de85f50465029e303801081030dec040405b86f6016c6b680818e1e108c8d4405b8006016c02fca1d009a049202dc6d70426000ca61837b000a004402690071d7e087c11983ed0f8618042fa89571aae07a4040402980be02dc014802d809a35b2014c0a7001e02b491e80290d261bc4059863d06f600b417d830b252a10cc23e8a4c805b49b41de4029a47a029c02f800f0dd202b4059863d02260deca5a802d0d4a1a9c34c82cd040e00a493d82fb04520edc23e81a70b9226e4a10402d801e02b431e837b296a48f40538713005a0374069843312da2bb48dc80fc805b003c056805f0dd248f4053802d086e016c05586d3130608b416640aba47a18f4064830b0155032637481e9075e0edc24585e11499016e31e837b0dd202cc25085471d82070c1d78181148900b691e80a700be02b4007802d0d361aa4254805b06160c6a02dc0ad15da1ba4007898f040a0c2c93d402d95da18f41bd94b50e2648f437485490aee0c2c3698d1f24f60c6c89690cd00b60344016811a814f017c00786e9015a02cc31e811306f610ec02a8ab9247a0fc40ac846d019205945169001014e) (q (ReplayFast.packedGroup 6 0x1d3c06e800703ee48344ab400780063c3c01090b500fa02bc7e3817321e605e48228167021a06dc78681ab0b1643d42c8908f000e406c01a80e3291643b41ca95a321e10376240805902ce008485a8007203602bc7e3807d02e643cc0bc904501ba439c3a7810d03ee06ac1cf908f01e643acb07836921c2265487b8c29138a4322079c021216a02bc7e3807d21e605e4822805902ce05cc0d5908f03ee1d3c003901b006a038c7868f0f07260ebc4e1964521e246b487a839508a243b206ec481004242d40578fc700fa05cc8798179208a06043a786d302ce01646f581ab21d64dcc847875f12420da4870407d804242d42c78007203602bc7e3803501c6059c7868f0f01ba06ac0db908f01e643b499d807d080a3e5a03ec007203602bc7e3803501c601648dc849121ea11a403e40f38006163c20d8f9d23820d8431c89850281037601090b50b1e02bc7e38f0d1e1e41140b5906913420dec06e841b01e628149ea40f386f602bc7e3904502d641a400381671e1e035c235846901e62c8c91f81c281e7000c01f816281bb008485a80af1f8e41140b590691342001c80d816700b243b406484051f82099c8778737000a26dc07983c924d62f1422d83fc819326841bd80c9022a070a057c007004242d40b38059015e10846ba91d1002f005c064c58f06c205048dc849106f611a40e192251646149a057c0af21e6059c06290ed00b20324822816d20d20374043801702be05741a990f3096e43bc203804d1a1503768798167018a43b40649045096e02bc01090b50b1643d42bd8059080a12348778005079212fc4a387e50fd21f7440683e50a1600442f885fb03f63622064c0af02ce120442140afa1e6059c06290ed000e406c01090b5015e41144218405000643bc00283c90356423c9378103021a41a40e784c3019214c4ad781a501fe11143b98777073e0bfc95d87af21ce0ffc8528bc505b24382064d1ab21e6008485a816721ea137427d91bd0fea1c2c3fc811703aa2f12057c1670242008485a90f302da41a402c91811e8a001c0e181152c5a4a0c90684bd2ba6255c29884a1080a49fc8778fe3239243c2003c021216a059c78781b5035a06e482280fd015e112c22a845321e243b41e580071f8e03bc8e8840521e643bc22e893d0fb603c4935898513fe0fea003c44b21e2115407e8021216a06b484781b5208a041c0b38f0d1e1e05ac0bc906921e6268406e80c9075e0edc87a90eb21ce117c2a082bd01d6001a07ec021216a06e47868f0f0dc1037601090b502ce074c87a80c99326134408c848b0ae502ae46f90ee804300847e380ab20d205c40b490f31aea4112055c16701924a0c25e962d012a00847e38059009a02ac067897b21de43b412384091d5210843f5909d2b0e209486489b70b7a2f1430240ab82ce032408a80211f8e43cc0bb80ab208903260108fc702ce0324822817701b343cc21081db01de06f2067c41f009e34bc12e9586819300847e38167021a02ae001926e804301bc0ed817b21e6008412390ef02ea41147fa810d01d2059c0af84bd0006522c876927300763964754407d872a43c2035c0030279008685a80211f8d018e847898720d1017e0c5906880bb3f1c20890ee80b3040407d8266805b07340e490f520d213444cb402182ce3fd40ba84d100424112014c44721e1007605b801d00d600b402f83850052016475287c70fa60e940ed801d04e6440403187cd10ca017431c82e306421c2c33f863f27de22642ca85c508a6397c8e2847280bf007402f405d803a02dc031805d00d7000c252406380c60044099405d80061c2c31a802d00520164139910105c63a943e5882f003a0784a48952880b3007405b80630022525c56b84c90b821ba431a870b2389007602c8063005a0074014805d196e02ac4cf889d1461017602e863500b200b40318011005201f4a4b85c106a201ac81782190d1e0df4613407d80ba18d402c802d00c600440148ea504e61f243e69101062e21941719433143a0d04aa7902f06924fba02ec059016e018c00e80291f5601f456b838d0605016605b8063003a00a431c805904663eac03e8ad72bfe01741099357093501660148063005a007402c8a3f196e02ac91e838f14621f3443292030ab210d202cc01d00520a3c031802d068e0e5c31c86af29060a2c064949706a248f433695af0ab254ac109805881930e1475282730f92440418b92f704260a5ca0b8453204102de0148063005a02dc1768385220209cc0648350816f00b4190802900c6007465b80ab01070e3c069405f8006017a031c62f005a00a41478063010610ec01883410b4e02a62cf93e50c15020e0319459143a14fc01686c1003a28fc1c28029010609ac492863f184e0a449774083803a28fc40995ba80c70074016834700520a3c2dc8083147e51641c286c1064202a4a39911d011e09b4521800329861354a1982190e5e0bac3d8952b13ae309c2bf87b508ce14dc031885717762052054c02d00521f2418b94330a7d020e016801d005200c465b826f0f920c5ca19800308e500c621d862f071e085c31f89390c4a1564135920325da51ca016c02d01fa00a405b802d006204c4176828f043e131c1c3856d0192086406c81568063020c0168003061e131c05b8029006257fc3254083805a000c18780a90106) (ReplayFast.packedGroup 6 0x117c0e68001208a001c02c8061006e03a403a87370e7a49ac3ec89e50f020adc0f280df08da43dc87783cd12864b5c2ad8649085d024e01090f3005a031c8788001208a001c083854112960a247e38773018a33e40c59069201243ba010c02d039a001c2c0809303ca039401040938efa4afc229800102564112016c0c721e200b422e90ee80d7000482290f3096e076c0039069033204140778427203500b601690f3022e02ac87b806b21d6072c01690f321ea031c87880910002411402c80931f8e00dc074812f01fd024e05590f700d643ac87a8059012603cc067812f80260b0a079c06721dd024e07280ed2036439c04989b6819f02ac87b806b21d600b487981cb018e43c404887ef0ef64b043ef8007152e03cc2bd90e7133a107406790ec815701ac87581cb005a43cc06390f10122000482280070c7e0b2c055901b007a039409780ff21de019c1e690851cde083c3bd80f321cd03fe03080fe825f00b48798117881a43ba07fd235135502ae055845321d902ae01690f3082600b487980cf0fb649ac05540cf818e43c41e58001208a12dc02283e08053018420a80e9246a00a2035d0f500b211ac48490e1005a43cc06390f121de0f34002840d0f36238c87b927121d22f148738f630ce2493a016c02d21de01ac20490ec80d7016401680c721e243bc229901b00d6055c067406b88223f1a016d0f500024114003802d00d63f1c01b80e900ea1ce495f8453025501ae02c802d019e062c031c0c721e2114c0a6901a805b00b406390f121de0f3422e811707fa161403180e901da439c4ce820e80c711ac06390f121de11741e6806b21da161407f87390002411402280670122001c02c80751f8e018c98882b7025e024c06f412f80b211ac063802d0b0a50f42484063838e0724031411780d6031c87890ef079a11743f2858501ff4dfc06390f1025e10aa035d0ef018e43c4000806b208900b620d802c80d712f42688943022e41a2016c0c721e243bc22e80670122001c02c90ed08d610847e380e91bbe4c940028bc50e6e00b403587ee818f03fc85a8133018d045e8ea89fa81ff03fc04d8447018e000402c801724e6016400080c7088e026c82280171f8e43b40228116802f47440c98421002d049680484c50ed61fb42048ea8822b4024262876b0fda3aa2086c11513dd031e06380ff8896406a063d0f30002411400380c7216a05cc87a80ff211e111c87684b7021a43ec834410d8a8a48fa07fc0c7216a03fc3ae813481ff1dfc09240c78262043487790f301fe05d48348407018d05d68798001208a001c02c8187010e013c41490ec81ff43bc8798001208a001c202844721da12dc0639069030e03fc87a84bf128e1f943f4924d101a421c287908f009a58b207fc18701fe1fd455e804d0022116475f8ab4818f43bc1e48001208a12dc00384c302ea4a9c9b680c720c61d8c3b587dd101e0f942f8850e82eb12dc01e93090fc905ce0009045007a43cc00380e5039a160474c4131a1e63f1c0009045006e001c2258447203604c48764165970201d20abc18b0299045e0038116829b0004822800720d2072476c85890e861f642a9909521dd0506000904513f6566c3b14133888e112c09990ed20361d1c3a492bf0116039467c8781029a0504847414d800241140038107180e154c1774141800241140a085450ae212f4268814b93f641a20a0d0ef00ce016487a8247039a4c4415b89c2826f00040399044826b00048228107000e43cc73f810c82670004822844b02573b6480d412580b2270c234812521ce24841688fe4824b071c02c89c3024a43dc87781c7011a019c2328906824b001c16982df21ce03cc875410d888e43b2079c0ed0e3501f64a395171cfd017e25e84c500824a0c834405180b211b44844041897e131402f90f2805300ec4d54001805243b4000901b036a42d40d8908f038e06ec00e857b000e3c3478780411f8e00ec07481e50efe1cec03a84150ec243ca020cd7521e600a48768001203606c484781bb00a2007402c8f0d1e1e43bc203844b0902115487880872366060c87a854d09ba12fc0cb402980020086229901a800300a484781b3004242d40008fc7008243b400e8f0d1e1e01f48798451029501f601a80e31e1a3c3c228809f23661d2487a8781076900a601090b500023f1c01a80e3003a15ec0038e97180d00860008fc7008243b400e81ab211e00a48348181097a001c2c7844721e643c401090ee8053001c0e7858b0b1e43d4879921d0ec61dc4985854100510006877804121da01f48348007003a15ec086841d23ae42d47d4877d257e1dfc67c81c900b203cc87984c3029a000404f410d81ca42d40f580c48083007402080e301ca3f1c85a848123ad010600e812b21e6043483480410af6001c2c78124821b04ac8798041003a15ec003810d030a4c6487a858f216a073474c412b825641a4099804b1f8d04ce02080070263105408b412b8256130c877412b80823e2400e857b000e474c3c08bff1f52423c0d590b4824b42d474b8fa8822f3f640718b7880d70adc06f404b821a012c0c1806a822706444f440fd863a23148fb40f38322033a06ec0dd2bc62b9206ec5f1099d02be003857306d643d203ec183018900862078b811fb1001e02c8167004242d40578fc700fa43cc0b98179208a))) (q (ReplayFast.packedGroup 6 0x13461b40f5803a03cc64d837b01fe03d42ac8347168634f40298bb703e228dc84982a9154a144c3df9091001903fe1c78d3e81eb00f469580f3193641f401e8d2b01e6326c0f8837b00a62edc69f920305522172079c0f501e603a407ac01d154630dc1908d3f070e028468180f50d9234dcad9805b10ba219417680030f661f5c5998e4f176d03d61a9800d0e1a30dc8f880030a422edc17a8aa481e7013469e40e987a20072072c7c70ed1038e07b8aa281b30c1480c822f13e1033e9f7885d0f8e44740e9918b10be1f041c580211e6655d41a780ed04f6042c0ff87990ac64a140d240458432166418f827325ee4eac41187b70f62011438f882f259a4e04b27860f0c263a4407382cb08c2074496540c989b208647e540c78342257a061ce37070e33da05dc0e31f0e403a05cca6d1606049c5a640b1809a39a2057c801097502ae0088442814b084c10c8fa31bb50256001807c81270d4c00e407d80ce29ec03e801d103a29bc0498a7700ce17dc53d407d80fa29f2049ca7102c2133203fc04d08b101f630085f50bf629bc53b93d914e901ee0018bbe80f358c42e340758d7a4bba039cb89070e2c9a035c6af1ff5019e243801c80c3089c634405f898a298a02ec0ef05e5016636183f9208d01265e680492b01014635786b680930074008805900a20124334863f0339016602486390dd21abc3fd4051979a13f44da8481014101261598c00808f09cc2af4041aae2007201ec57b003900de780801c805f0e0405980b10931006e017801b047500b6b06835a8053368497b40178b3a191c00b402187164bba00bc2730642066a003c0d105a6581a000c021216a031c8788001208a001c02c90ef08ba005c014802d030e0314876803721e612dc9538ab10fca4af49268abd1cfe013408186dc806f061c210915d019100b68778fc70822000482280370052031c87890ef000e580a014c4bd004242d400b802913de062408681190b1e29340574029897a43bc87984bf21ea3b1c010858b2169005e8778021216a41a4014802d098643cc00b804923a1005e01090b50002016400b402d800241148348105018e43c487783cd08ba019c01090b5012201043b1937f257e42542168607005a43d42a0908f035a406c01e809f01ce029438e90e7051e07e413894a921c100b687780c721e201043b1937f212a14c495f802d004242d4028908f008e07c496e4051804242d40009045012a06b43f0901b21ce00f48ec404780b2004c8708369244643aa016d0ef018e43c41e6845d20d200b45e284028083031c87890ef20d200b41e6845d080600048228105000e01648048bff260243d484790eb012a03d2016c001208a041406390f1079a117400380590fca1fa49bf91d3085a053c8048bff26020d1c87a908f21d602543cd8eb324e100a683490ef018e43c40009045000e3f1c01b802d00ba00a44a1402d805a3f1c83490ef097a131487a841121de008485a80c721e2001c191853108a6425480d87f30e763f62016c001208a3f1c01b9069020a031c87890ef08ba008485a800721da49cc08a802d21ea12f41918531212a1fcc39d8078805b011475480298fd21fb48e987410172418a010c001208a008480d8ed9257e01ac877402180c200a40238021005a073406390f100024114877805105ee010467c805f24e501060238001208a00848768045005a073406390f1000e014417b92bb0e7601d44a180411f8d01ae02380c721e200b422f81cd0122019c028931080c3031c878802121da0f2c0168001208a423c2a082890ef201ec7a8405fa2ba017c0a540518052008487680c721e200b422f8001208a001c07280e920363f1c8ae9069020a0492014c047018e43c401090ed005a117c0e680910002411487980291f8e014484780610a6201cc91f806a80e7031c878802121da00b40009045096e0f2c00384050a1a43ba030d0f3018e43c4016802121da117c1e580611022168a028c1070a823e9c8028288808f011c0288fc721de01060168001097e017c02080d880c7001406f4051804243b420b802121da00b487780070002411402280bb00ea1cdc15b80c721e2117c6ef81e30b9e41a403190e7178a19e403f404781760004822802121da011406390f1000e011c7e390ef24e60592023c0c721e2008487683cb005a00048228007008e101421090ef255e43ca023c05120d20084876802d0ab2031c0009045008e040c083908f247e43bc591800d02be101c0c590f2808f0144834806321ce097486480c301760084876802d039a031c878800700e6438416281fd21ee011c4ce87810af60792039c05120d2018c873802121da00b40009045000e025c4db90f721de01f4879915d20363b6473088de80c7016415e82b9057e43ac87090f7012e3a7a028c0c3056e031c878802121da0f2c0009045008a00b422f81cd0122001c08289fb1d021d8c9bf80631f8e050480d807300a2439a039c1f9018e43c412e90c903fa4384151816f050d014615e82b9057e43ac870805121ed018e8e9873d026d008603180210126423c0398531247d01ce87780211f8e000482280c721e201cc39b87d92129024e7e38001208a031c878891f0059008687780c5031643cc206802080c312fc8774021804243cc049908f012a018c030896f1f8d018606390f1005a) (q (ReplayFast.packedGroup 6 0x4ac045808f028e1f2c3e6871f10ca291c45d8a110a7a2adc450409181121b5c0958601003e0fb446a4051800605640b9808901ee11640288089011a023c0ab88bb002217d450f809126dd055e04481810d6a481c00885ad02f2055c49187c90f9a0c841c787c110ca1c0c2cd863f2836272a0bcc08d011e05e20c1c0b70f460a720c0c08d011e28ac0bcc0910a790566044804d01ee0564900808900220d8c00f8377233e114c45d843b029d056604480f708b2120c07980110bf218ac41d88ba80a301440ac415f8f8e4e149be4159800621243e3938501121b5c033812a80a303dc0b98849011211643e38051124628ac0a3c08d011e0dd2028c14702b2014400e41478112116442487c7011a057c0bc8923028e22da0bcc82b011e52e445d863927b2014ca1887b30f4205e40c088a482f3022c047829c82bf21240bc80030f8e057a0bcc8490f8e05e400193851141060694b88a082f306040018178830321243e3938482f7155431789a90d5e1fec00e41798112116442487a10116023c4758ab70b4e19bc29e88d90aaa046c4704173809a02220afd38509910566373815e82af4e1447540f7811201340b98331120a02240ab894f016e1f2407b4157804602220a8c72b252d03de9c288d081b7000c47f409184264eaa044c0890f3e4b3407b815112ca02340478f3b14b502260a880891192007407b89650116023c76f848714a102260a8838101ee259404480910116036c3e5882f02ae27d452d83870166125c5128eb5149210ec0ac92232069055e0ab815182a200720bbc2ed00b505d643485d712cd05ce00188d082a31ab4386815120e2028c0afc0910116023c37485ed016639e40ba8e8682a303dc0018173147a05441a9870d02bd05460a8817391a222840b9848711e505ce046808b011e3b7c3cf92cd1e7623fa0a8c1510116023c4388867270a1f2c38f8edf090e22520afc93f10f6266c9c287c90f822eeca1a890e81ef007438a80f70fea1474290805302be0dec0f8805d02e622bc450815110cd05ce048808f20e205cc37485ed0ece1e2c0bad401244d05ce35680a282bf1fd428e80530a4205d446c828f0e2a0dec0f8805d02e64fdc3178eef1362057c4d44175851e1fd428e80530a421ab40ba88e70ff60dec0f8805d02e505d63fa85210a3a014c147871502a20dec0f8805d02e64fdc3178eef111e057c4434151824e05420b9c08f0bda31943b340f781ee0596344801c81ef232407b8a49003a022c047800311f205943cf829b02df0b8c13c4165811a4b34a88415f8116023c76e40f791920074045808f03e6289400180f711f2517449841578aaa26ea06dd38501b505467859384829f02440458e8b2039036e00188f881af0e0410885c901b5035604b809901aa035c44d414d81fe2efa0a5c3c1001d052674d8e9d0df905062f785f301410376001812a81630374001802d024e02c43328e69004617d46be40dd81ba2ba457080d98bf6110a034c38100d1033e40e801c8193120400e40b7862e140204ac63f026d003e07a809501922ab400785fb01e5003e0078aa90c5a1abc0648aad0dce2a7405b855515423c0424b87fb155e13fc52f864f151d0326064870f019e50d454040cf955e03247a08aa700a601f40078aa90bde03cc9b78213252e1ec48cb8a4681932a3c0648aaf000601f406c80f3019e17bc55340cf8b9e2a3c001807d01922abc1c580d901e6525452f81410d820c7400788730ce2309c06795cb12d605520a0c00f155218c41c586c100b600841d18aa70c7e1f4c2d686230f8e275206cc00f15524e6452f84ed26dd032654780c914be0bb4001807d155e297c547856d043203fa064c381001e2aa431886e727ee0072007caaf001e16e4001807d01fe0324547814101b202844539209154e1a643238c352665036618e838b0c8651340919137184d03260a0800f1e82036498a8aa714be2a0400b8aae801f050407980c9001e3d041868aa70bde0282007c0f30b322abc001807d028221dc4398a8f001e084c10d8215029202840848a8102961afc35e800d154e0d4ca1a825304ca1304077819e82972abc5478387000601f455780f3151e0524050864301924bbc17185748213190ca84831d0d8221743d9882b107e47dc30683cf021212c439f4149801e084c5578a8f019203cc0a0943b0612063c540863f07161b0482a826b06f1003e54780c9155e000c03e8141001e0284a1d818f25aa2a02007caaf151e000c03e80c9051e05043218c2715020f4400740c981e62abc001807d14be086406495ff151d0326001807d01e62abc0a480c90141052655781411e822a9ca1d8017150105060538aac826f0e3ca704135a5b6164a099c6bb29e904c631881be825f073c985412b80923052092c65f13e504660a88344822f4dd45d541158d8e0522086c7a1124a09ac8c3410b89de50e207fc05501fe03ca081cca305da2cea07fc0e9003a01340338d0b01420c7c6a986af0c72125c59d85551a4e1ba43fd8ca3064a0bb406992fd1a961f4c2d38a2d0f8e0f5202ac05501eb019c050405581e6242c02a84d7092e30bc07a8b09188230ec321866f063e09cc06983831e623d041bd870f0cc60ef4b1f911680ab30fc008890b09ae01547b940f580aa3c4a079c06701e6326c07a8c3701fe4c5469e40ff81ea) (ReplayFast.packedGroup 6 0x73c00e81930a6204bc0d487730b3a49f40a383cf1fbd064e59783810012007c356870d00d20ce49fb417d80aa064c050817d003e1af4a1d830d031e306c798863f2aea431c0ed885d07020aa20bec86b003d03fe0a080fe80ab05f403380a100aa064e2f780fe830b0bb40d7417d800601540b9cb8d029b03a400f40f580ce050202ac6bd00ce0284322805505da008202ac067014201543998865148d015600f805300aa020400780f50126003207ac31d068e3cc490f4081811e007a02ac01f00120202029c01f000600240408b9c8013007c00480a10dda1bec50c4009800605cc004805500122e340298009173a2f04a2682ed0c7a2bda02ac62f0991002602a863d00122cf40298ca502e6310407a80a11e62525207ac6fb0dda286400f400980a61bcc004814d01ea306a0a6c053001218d4050862f193e190c2cc863d16360c7436094330f6e1ec441791970e4a1834a7e84930a7210942ac8549192d0026376801f0df6002450c80a0801318f40a688a90c5e2cdc2cc864302e62c2418e800882e71bcc07a414d8432040e176856c81eb50d400f4009aa120e2c613807b10ba219410d82150f661f5c45c800880f75424ae3961a80a71bec03380a1003e3d04029863901e63e342f78d4080a703d402980558c7203ca029c0530b72015403d8b1080ab18f4337807b0282015203dcf41003d01561908d4701062cd2029d315003f014c008801f01e6014c02a8022803f007c02ac04d00a5007e033801f014201ec1768053000601541b18213020621947748e85178205f47884103873e1f5c3dd9297074e52aa03dc0530006007c02a80a100f60d8a071c67d02e501ee109822f15ee2cf46138671287101562dc8054803f000c00f8849108e1ecc8cb801d0b720154050862d03e62e7494b821326ae32746528f312745007e2d380530c5a01e42dc800300aa1aec36d801f06c6520c00e807b016e217c07181f319fd038eb158f0114aa3c841b9407b8dce2e7412c84470549014e03d8d53063e0cc40338053194602841c3847f1676040c06992fd0ada352c3e8821304320534317919701e6291c0c24053803a014c0f980e280a7014c5df81f10e2a019c6a58d53032628bc59d4193863e02840c8d07d01a50266360838f0552403204bc09701323b0a09dc77511a604ec79940899222022480a9026830f271c00e4185a6ae110a0c1c1672916272202ac055171905ce9f78ecd08ce0e2c18e87d70f761ccc1d183a5252e478c07681cd02e500fe0c28191158a00fc65f800317b20cfc2bd83d118ae061c3d887b3232e1f4c0c181748323007451e8184807f064c6da803f032236aa0c9cd5b046a06143fa851d001a17f40338dbe807f061400187f50a42356c38789d30aaa0dec0f88d9f0dd200fc1df4191830a1c3c2a98d9f06f60f120c2c185088505d64e68dc31d9a0e2c93c93ef08ce0e8c07681cd057e05d20c3d53d1ab506166ad804d18ae370c2aa8d9f006300c400841838aaa356a020c041030603a465a4183809a01060338cb3030632bc02085f71925060e0488cb500ce32cc0208601192502460b0801c8083024465a8041003a55bc34c92e081230244020c041196a008c656404183060104657418380ce32cc2f78cac82130e3c5e04009801204220c0c009147105ee0048a9682f30024a3e4175801220520b9c0092559057e004823e82b3002494d415780121d5a0a9c00902a505460049310829f00243aa414780121c8207bc009246d01fe03f8f5681b733dc67d88fb164e3b9467940c1a9c6110a05fc5bb230d02d675c94d281230fb400f408b803a022c2408d28811b4e64008408b811637c4046808f947a0072045c00317de022c300804d002217e42ff8def18d618ac6f28ddd28621f0a046c08d1be2000c56a8bef1ade2a6c0268c6a811b2b540468da700062fbc6b78127092a022c00e83d118d60c7436381452a7a471c3dc876d100a1ffc495408d86a654146ea408b81162b54284850509e637c46ea83531b4d022e2708adf1be2146c3728da709d63752044c9110ca20a54869407f895e3a6a028c6c1262d01160048044805f048401740098112013404880db011e014403f918b0f920c5c044910101161aec3df8f33016a002405f808d0be217eca198e66811b023c044805100fe462c3e480b7145501fe03f8089011a023c00188cf2756084c011936f12450246048808d011e014404486b519ba18fc045885d265221243e9807f240e4bf4b0a82e30ce21604496891b0c562e9a048c08d011e014404486b519ba022c3df807f0c0e002406080bf1e6605d4880408b811201343e38051011a44749c2814680ff00440444051811603dc044817308b228ac07b807f01160144001815f10ba05cc044845913c600443158377117617e407989af090218fca448a0080ff024404480f7011601fc50f408b8122053c00188f3011201341b1892d042608bc04588c2829f03dc044920102a20044026801f06ee111c22988bb233e053a0a8c3630111024604480f7009a116402880110122278c373817a8117022c0478150812303dc3378089009a116430085f51176000c04880110116023c9b782131422055c07f81831159055e04485f527b222ea048c09111d5051e00188ce80a3022407b817308b20564001805111d6233c47f80890dae)))) (q (q (ReplayFast.packedGroup 6 0x110a000c6930d5a1a340028015001a138400d808528aa00cc00d8005002a000437b86f10cfe021400686ad025a3d7c3388f38806712f426d84af00963a9c7508e490065003600a80010de21bdc33f800d1eae0054002945503161abc37c86f10d5a1bdc058804b029100ce2ea8442801b001400680850037005400086f70de219fc00d400d802a000437b86f10cfe001435786f90d5a3d5c75b84211aea00340a5814902d23baa00ac01d09021abc37b800501f611b424380150d221a343568a090bd20b7406f400580ce001200fc5ef01b1006e35786ad28aa2822002c005000209a2006c6ad0b1e00340c4852e801b1ab43f8858f0e5a1492003c1391b21001600280010d5e1be437b86b11ca63d34003820321f23d3c2088009083600342e785d520863d7c23682dd0cce006c226936b0561006e7ab828f1ca6000479c80eb0d221bdc7a98627054e39f401a8f2b09d220f2006cf4f00023ce40758f4d088e006c8f78f52800f00041334005800a000479c8e531ebe394439b926b11be3d3a002c00104ce11b435786910dee1ac410182dd000e4e1c153844b0c4e0014333400784060f7400086af0d6254c4003823b0c3a015c0198f391ca639f4791800d052602ea003c0010df21bdc4ef82b0800b173c0008f391ca63d3c7a9803b1c8100060008007000a1abc348868d0d5a17a433c8a088003000400f40078002001c00fc25b1ca5001ea2a8007000a002435786ad1412232c18484430bfe2dba00dcf4d08a639f2000c00500120034002800700120004356841908223de4295845302ce400c741400d80de013a003c00500121abc358828f000e006c12e9463009d001e003800d000a002400f8453009f013c9a58e5c809f10242088e5a803f3a0c2088e38801b096c006844b1cf9003634686910bd2001435786ad0dee282433c88cb0c4202aa003c007051e007c002800900021abc348868d0d5a00347b78417082639747bc825b0a4a17a4196401f800a0024208800500121034204809b00021be43568101001a396c7b885250226163c0e2400d800a1744b1c4007800a002435786910d1a1ab4003800d0822174400f825b009e17a408b8a090022110c33c88ca803f393414a8e44800f001400480070812003678282951e59001e78182951e510016002800708f60072003c00d0d221bdc00e848f091a001c75180cd0021001e00e848d091e003475186910d1a1a5435686f70632399437180cd26f2001c00f400d85fe22ac18882ff062600043578693001a270c2c38549031a3d6a006c9b728a90006006800100c60bfc188805d000a4de4348868d25420874a0d405d80ba0002031c313001b0004348800d06020c543fb8062801b003400089fd0d221a3408089b72c020c62006c07f001a0be41cd400d80fe1abc356800c80ff584c000405d8d221a342f4401f86be23ec3208f6a8003000402e82ff000a007a02ec01d0002001435786ad1412017403f86af0d5a2824346869511560b44167835e80ff144425e868d0d263fe403f405d8d5a017422180010d5e091435e8a090a22001417186910dee3cdc24795b71ef624848db8ea30c46405ca6d92ef01b5017600280110d221bdcb1d8001003f1abc3568a090b1a0072000c00500ba03e400f86910d5a1bdc1808f4f0002176422180110cae270c310405d803e1ab402e8443000217647a7405d803e0c0418486910dee004433c8623217e0992015c5150039007e12d801f005614640048e5308223d3a015c31304b60b3c37c86f10dee1ac4729805d04aa0064015813d0292057475b816b072e22f47a4405d86121ab4189804d08863d3c2ea8a0d1ebd007e1678315000a56dc06f400d87623d22004c003003e007400486ad001a1fd429087fb06f607c402e83c680a71afc1c791f4801b0244006400f824e0152006c0a100a632741c38053193a3414049801d003e003461c8a61001e049c4af813f034209ac02985551a4611fc7ed8b3504e63502006c053193a024c05086c10102014c6828981003e0074386857b0196003c093953d00aa19ec3d8800d03b6465c289813481970074244801e8103014c68280a11302024c00e857b003e1b2c366800d187201540938081001d01561c5831d066a1ecc3e980550749028600f801d0e1a41bc05040918122007a050c0531a8d024e5e0801d003e09245d78093092a05345c686c100a62ee400483a7173a02840078bbb0f7e1ccc3e38fdf10ca462c12593ef0c121322050c01f0d92122400e4093829a2e340298bb9003e1b2400e870d00121ab42448109001e0c846a28285176501561c587bf0fa621748f1921f022a0e8c76693ef059203b42b2817a80a7014c02a801f0e1e002435680a1050a022a02ac05300aa024c65540a18aaa3432049c009003e1ba400e838127ed015602a805300062f041a3801f287603fa02ac05318822cf400e8053194a007c0338a3d01420d4c00782ed001a3cc4765405380a605f4001817280a705f402a80090126019c0508a4710ba219400187c70fae2bdc029822f0195024e1c7832102fa015435e801f01e60504049800d0006023c57b800f031e051431f834f2b8e431a049c093003d05f6033817d071e0c7402a86bd0b9e02843228a4700a2217442f87b30f8e20ac3e092970eb23a448fe834d069e010c08381fd0482) (q (ReplayFast.packedGroup 6 0x465c008957d27de500c76682e30c7e076c2ac925101ae00142aa81428077003c42387b510921ecc01d86b5007a0a3c03288d7188e2c640204065801e21443eb88470f6a465c5428883129a2a5476680e329a655f415d8180807b00ec00788510fae211c8cb803d150a220c4a68ab514ce2a5476683a323363b8c0e682eb05ca119c2ab817a807b1ad400788510fae211c3da88490f66235c0208c472c3649e40b491f6807732045738a9b1b09006e000837b01260072007d20711ed001600e8065001200140078067199e00ec2fb8ccc800b0074002801b06f607c438783be801f000c01e8005003a1c34837800f00fe2f4c5e1849500ca002403e84f300362e440a286c700ce2fac5f383f70116132c404867c80ff00141a9800f1786003ca2d4065819e001202ec3210105015632184c8801f003c01ec08f0009003e01e800e809f17dc004400f80ce003c00e803b82c20012007c01d0036003c045803b1ad6359c0bb8c428077006c007808b007601fc63186bd0c8a061201dc0050e1a00ec093808b2a7a03f43d887b3010a01948cb87d30a2601549f781750c8a013a00ac31d07161cba007c01d0116017400a8b0d116215ec01d800506a62d040078b5080bb005400080050e1a0e7c0518cd3072e3d2a01dc08b00ba00ec532801b1506019c3458ad080bb00ec532801d00ba08642b682ed090e2b4202ec03b14ca006c02e8a8300ce084c26f8ad080770e04231808a8037007400ac3d1000b022c00a80050022032c803801b1bae17e4004803b0902372a00dc0050022006c14782e1002900ee00a8005012a030400890070196332ca3d8c60803700ec06580cd0036125c05a40cd8196025424b8cca8077032c0028011002a401c5ad401b8182032c00d849718c1006e00d80cd000a0e1c18f80cb00220054337939913c200ea066c0cb16ba125c6eb401b870e0c7c06580050182004400a85cf171609ac9ae95bb0f9a1f1c10988650fa60d8c994823925fa58545ad8c6108ce07340bc801a8197001401180c1809a001205ac00317c900be3e387b325ee1d64109802e8157000c053c0a7099100560028011000a013400a80ab1bb2008c0024015800a02ac0018095009a17ec2fa8ccb18c22f940458dd70d760c741c585ad002a2d6c17694ab016a00843ea87d1047a18fc42587c1232e568436d859b1b390056002804d015617ec630800317ca0254665808b07160c7414780148157025400280ab0176333a055c005015603040268c668183001405dc601016f3e7c00440ab8116001400180ab17d602c605b87c910be4fbc31f89d5124902ae1c580050d76125c00185f50156042c57d8be72956008429e87d30c7e084c08640ab800a125c00182ed15f602dc42f867127dd029695f8150812b0074000800506f6024e38a84a280a71b041c78a5300a64ba4381822b069d001600280671bd9001604580931bb6125c04a80a507da37a45af8009000a000c5f6831f2892020c63440a5800202546f480931bb6125c5af8639014a1a7c2d485a5281e110c04d8f1d04e620c43d3801d1dbe1fec66840a581263e146ed40958126376c9b780010126376c31c86e70116125c5af801d0ff6084c00180ab17d9024e049882b011627dc04a8de909b21664a338b5f04d60e04059863d0a660ac424c8711003d025604a80a18bfa002204ac0930f8e1ecc04a8b5f00062fb418f91410166022c24c8bdd04d64d74668409581261ecc0018bed063e029419940938116217400f85fd000600245f6809316be02940508de90c5e0254055c10319a102867e584d8812b000437385ad0ff6374c0508da5288e506c04a8c688143429c855863f1d5e31a2049c00317da022c1c080b30c7a024c158849905c60c14109856d19a1024e2fe8009003e21744fb80930a664e442f34093811619bc092827f012618fc09b8c690da2094c1dd4093811608c47578da518d242ac2408dd2812318fc32280c0810b0e2c3d887b3232e1f4c7669123074902061ef800880ff019c633406381da03da02ecacd26de2b3a027c0671b45012e0018ba4806b000c602403381da194c3e7881702ae0564032834a8053000c5ca40158bea1ad4303801519c216b400d823d1066454c7488cbd0f921f3442587c110ca166c36d401ba9a61b543df863f01c900562fa80151066534c36a87c10ce2484a00ace9122021f3433888650471003649480110dae04ac18f800d16e618c400d400d98fa1b5c0958ce312521ad400a92ef001a02d200ac6d71252338c0958c7d063e005450d86b50022181c17282eb0052003411c93db10ba0a4416d400d847a004436b892919c604ac63e80151c2616b4327863f2b4200346dc87b109e2180c97b40298daa1ef40aa84670ca6073440b814e802b1ad40088607002a0b8c1758033006a0abc01494d2803731f450d8ce30022006c01dc03b002b01d41d185d7002900ee35a82e300660ae401a86d50f7a055423380ed039a03da01ac23d0bae098410993da80673a44add87c904261f04a6a826080371ad43038e130b5a006c0198e91027e1dd43e487cd0f8e1f0443287d329a604cc381921b0b360e9415d816d020a119c0af40338c0e09ac311863f27b625ac36a401b8d6a4bbc2b6910125e2119c0fe879c802b1f543e094d2801b04ac6dc8c7d063e0fa2002c5f70c02) (ReplayFast.packedGroup 6 0x25c03c801b013600cc00e8387019e02562438094819f00cc00d809b05da0e8c3e891972746032c00184c90ada0864066d449006d025e1ce80330036141c04d400b8aaa025a003c00b000d00de00580368123002c048406180160182061c00b018502e600580b880e7002c03940cb8016110a064c00b09c903060059578817b002c47d40bb801657ca05bc00b118d02d600589608163002c67b40ab80162eb2053c00b1735028e0058bce8137002c67940978016364204ac00b1c61024e0058c88811f002c616408d8016313a045c00b169902160058b868107002c593407980162e0a036c00b171101a60058cfa80c7002c71b405580163662026c00b183101260058c8c807f002c5ab403580162c0a019c00b1c69008e0058d948037059400d8383030d006e005801b03e2170200dc01d0016000c2648b83003600dc10c92f702de0a7a00dc00b0006132400e81f1090e38c400d8c89007e38d4360837b063e0aa43df885d069a4e8c09b823d134a110a00dc00b003a121c71881f106f6000c2648e35030e0e0c154885d27465124221401580162e1c5c18643171100460058c1900aa04aa007c54b00090036ad780048017002c046800c80170074006801103e60034008800f0036121c005804d06c6084c0368015004630ac0198c5909ce193a019c36304261ad429a804d090e2a240f5862d0b4e01e428a8033001213f43274033a906047c70c402386c6084c01187c2802b2c9458a88c1184e042c4eb80152a56119c15f81d700c5003e034800e804713f405b400f80220034026800f0426002c2438c8f252e1eec428801b286e02da00dc01b001a121c6cb80bb0021006e006801b008207cc008401b80220034243801b016e01343008c4c803702c4005400f9f46008a006c01d009a003c2468033009a0acc00d800300da0032019c04d0566003c00e848d00da3882005c003014e000c0338049017600741598035000600cc0058ba4806702ac38a80328017000c159800b009a2e5202cc56500b101de2d6809701a209fc193405391e20012025c17f14810116025801c80670dec042403180ee02f2005c38b0022181c35d832100a600c43e08f33069e2114005804500a24ba43e282c90f9a1f1c43287d324364bf4233803280171aec01887c11e66212c190920700a651ec005838b0f820d3c29b853b25e224d43b780ed02e208047d492652b6100c61c587c910be00c495c921b0a6e0012029c38b0062001402987c910be1bfc95c40538062001419086bb0f823ccc2e985d70ede14ec028400b86420e2c799834f00a64bf41d280ed057605c47d4877f0efa4b143b881d9017a04bc0058bdb06e1014e19087d30fa21f1c8cb83e900a60462036c01d00d31804032c4810011011602892e90f8e1f4c33892fc806f15bc0018c03008a339471183a108fe2dd40228ce50006300c1c3831f006e386c069808a806f00dc7118dbb2a9e1afc0228ce50006300c1c3831f00ca1c1442e88650f8e1f5c1b783a503b601a2032c00318060c7c0228ce5070e1afc2988a210ab2159c03287b30f8e0cd4199935d06de041c02181fd034206942a5854d0ee6124c0a3883f0b4210ec70d40658ace15940228ce5070e15ec35f8003180628843e9885d074a0e8c38180ed057e05ec0a98167250a0194047895e80cb076c2ac95af0ace000c601831f008a33941c386bf0a6206840d28289093e04fc19a951304d61ec437d83810e4a3f740364045aa9e05945ba837b073e1ba404987151c4631fc0018c03063a01140328e1f0106386a049cce50d12339438a837b012601fc21186e700da1a8c37392491e49024e3768ce506f6024c0228e1e8127000c5ba871506f6300c0428e1b063e0644711408f824e360a034c7b30eb204840d08b59037a026c034808b80ce387a034cb750f423b7c1358fdb00d900fe644838f1c69009601280671985009600e8069147a2a4c034870d007e00240018ba1004a32f402086850432155458f80050dd200f201fc025197a01a400e95710bde00fa012c0031742009403480671986330466386430c72520c24b8b1f051609cc18f80d30b860fcc1eb402580d2019c2d3862d0dce010400e855527ee00140129357023501a60648009198a01a465e80e10c02330a034c2b3198900060008068810b000421e407f80021fea032c0011201012e0008f7c808b000465d403d8002028a01dc001022100a602281a280470d8c007c0230036002401480030022003c0208ce709fa24a442c919b0ab218fc2aa89390009003e0b3800f11d22e546028bc7071613f4a1b8ee310b2466c424884710a215640e684670f8e465c3eb957d01da0afc0bd948f0aba2f5c002856912a9003e000803b002224a400784e109fa00746238d85168a07ac01e87d3067652ac7568d80807b1ecc3e382a925ee462c37a829120ae164a007c0110c0e003c424884710a21ecc3e387b50fae4bdc3ac8043150e1aec09d403b80221b9c3188381125200ec007884910a21ecc3e387d725ee0e8c10982e3055a09ac748403b800213f400e8f7d2bf500a600d8009179200ec01a801b00122f2401d8029003600245e4803b0dae003c42887d7007a012cabe8003003a2bfc17684870255012e00d8009179200ec025403d803600245e4803b0096006c0048bc90076003c42887d7108e))) (q (ReplayFast.packedGroup 6 0x26008800b0002008c00c80370042006c0018027002a1a640148f8500124104a908057067900262438001004600840044029803600f2013c58f0001006600c80010042031200cc027000200840118cf10016006c06b8827003203e4089825d04b6004c07780030b1e0bcc01e8bf500522f1401890d9205a43f4887829514d1009e00980010042008c077806f0016000c2c2858f1aea03ec1798087213a0e0400c8039006a00b4044828b1d7e009c0008021004641d48a784c5006500e60058001004241ccb1990fd228a017c89f4033a29204747f5400180020072013c027010200ca002c00500e900de002815a806b00142e14033800a24a2018c00510e900be00288bc805b001448b4029800a2832013c0050c51009600280f080031b9400040238a3a0002010c5210001007e289800080371c3400040178d96000200ac6df0001004e002839680230584000400f81d20002005c353000100260048ae301ea2ba2004c0a10cb1001e067800901b100060008005939e0072000c067000600040168001001618bc033831f000e003c002808b010601cc2aa809500a6167c783803f04d618fc35f930f26b9001600780070002002c3178067000a004c97b87b70f621ecc38f9197259a1f4c00882630aaa02d404a80531f3e037c2cf8f07004a03241ee826b0c7e125435f80af053a0a6474887010252039c04f82e70722159405240138016204c003400f8016001c2d380010c5e01542aa80950151001e01b800704320c7c002801f0002022c2aa801d00e601b4005800f0072028a003c001006e002c002800725ee17bc3d887b301964b343e985ad0022155404a8ec30c1609ac1958e9107062dc2008c001000a015402082630115000600580670c5e03543738003000a001c00d8497000200dc38b801104264bdc2f787b101964b3436885ad024a01dc0f78fc31da2068401d8ed504d6012a008c0b3070204c423b400b800a011c0058003000a019c009827300220c7c00a801700d201fc05f4017800e005c2cc80cc802f001c002864300f202d401480cc802b002c0658f1d0bde20b401b831725ee084c7d1804e8027002c0018005011601b40418035063e004c065859d0d7a56cc42e87b3107e12c43ac4013800a022c0368003006a155418f8073000e004c007801c8027512401f8037092a1afc2cc8032801f01cc0018035000e3a3c02280650172031c007400580ce018c03380dd00ce02c401180c3002a002c18f862f00264d74b23826b0342155404a8eab0009004e23f8015001618bc18f83310f920c5c97b855504260304009807d006d005618f833108fe0214aff963704e6084c06087cb006e20bc31c94df01b5001e0268067063e02f400a802300aa010404686c1003a15ec00b83810156008417182f1005e09ac013800b000e02640ed9574805f4d74add87c90f8e010c3e087d32c363404b0a40278c621d6c0488c3480435134880805b293a002c13583db0195005e04584df00ba0bb4a4a80a6802b02f4033804d063e00bc04780150092018c04286c10aaa004c00595ff002e0084049401380c60cc4051862f012a065400281a100264b3c0608036800b02543178005012e1a94013401580ce013401780150aaa018200ac31f017a023c00a806d0f2252542aa826b017600dc04a859e802b1b042aa807100d60bb417482f12c2a02dc02c80cb0146002c00a807b015a048c018805080b3155c2aa86c1148e191442e885f00a21ecc3e08807148654f48fb961b02f612d402c9292811f02c4047806901061b04069800b0c5e15540518095019619142f78051006e06842d38027000900be05e8067009a0c7c06880b1011e01a4360802f10ba291c47680cb0016155405140d1817a11fc02640ab8d820e0414787590cf61ec40ed91970f6a4b3404c95b3207501c6a26805b293a002c065863f00e1029e01b821300b6002c31680da809b000c02640a38c5e02542d689d90c4e18fc135836680d71b043e987d10f8e465c95c8a5311da06842ac806a809b019c09580ab0146029c2aa801b009a034401a86c1030901ae002800a80a7169c373809500a6167c3058027041a01aa06fc0951e0e169c31382d9217e172a035c04500d501fe10982190a7a00da03ec6bd01b501d603e88bd12bd004e2d381a1012a3b0c783826b0c7e004c1d68cdd00a63702016c0a3025600d401680ab05da01341c380110aaa0344a4e80a700ea0f64065402d806a0044317802d00fe007206dd3570195036685e934d20ed026e04d904b209a033c7cc80fb0239026e04d904c81af14ac25586de805b00d43738011802200b2068c04d025618fc0088645019601c604a89d8800b0254002400980e20022067c4110011026e2048008800b153400240978a9e001204ac43b000901962b58004808b1284002401b808e04ac02286e90035011e00e8065092e17f401b401b80360012016c00b0256013402e80a700f202ac051801d0aaa001437480470e2a0dec777802c812700dc109853d0195011e09580790156512401b907d008d01e60c283870d06034a019c76f10be23b2010c89d1d49006e2aa80a28017002c00d809b012e01e40678093003a00841768094804300cc360801b01360e2c00283a300424bc43e987d50c7e15643e387c125d23ccc0d0823d0a96121c27a824e819f) (q (ReplayFast.packedGroup 2 0x140158017002a1bd400f962d0e8a0092002c001000a008400e400582c6000e00e80130012000401080230032001c001809b0b1e15ec0178fe720e6027485c40038002008400185850242522c0068013005e001429b9144800f000400c80090b1e1614011800b0af6000c8208183088e043c006800704e9) (ReplayFast.packedGroup 0 0x780030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41653 : (runProg 6 (evenMask 217) (s41653,get4 s41653 0) p41653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h64 h78 h79 h84 h92 h93 h99 h102 h104 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s41653 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,(R Z6863 u99 99),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),Z4651,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1790,Z5405,Z1790,Z1790⟩,⟨(R u52 Z2683 52),Z5845,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u84 Z184 84),Z4022,Z7266,(R u84 Z184 84)⟩,⟨Z1056,Z4801,Z1056,Z1056⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5498 u127 127),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u57 Z2939 57),Z6068,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4312 u127 127),Z7622,(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1215 84),Z5204,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2258,(R Z5665 u106 106),Z2258,Z2258⟩,⟨(R (R Z3232 u61 61) u64 64),Z6368,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z573,Z4493,(R Z7831 u99 99),Z573⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5307,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2461,(R Z5776 u106 106),Z2461,Z2461⟩,⟨Z3472,(R Z6652 u99 99),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3782,Z6973,(R u65 Z26 65)⟩,⟨(R u84 Z891 84),Z4685,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u104 Z1862 104),Z5435,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2766,(R Z5861 u127 127),Z2766,Z2766⟩⟩,⟨⟨(R Z270 u38 38),Z4191,(R (R Z7359 u28 28) u92 92),(R Z270 u38 38)⟩,⟨Z1103,Z4841,Z1103,Z1103⟩,⟨(R u121 Z2121 121),Z5595,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2959 121),(R Z6142 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z440,Z4346,Z7659,Z440⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5240,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2287,Z5681,Z2287,Z2287⟩,⟨Z3321,Z6452,Z3321,Z3321⟩⟩,⟨⟨Z599,(R Z4560 u106 106),Z599,Z599⟩,⟨Z1614,Z5343,Z1614,Z1614⟩,⟨(R u57 Z2524 57),Z5792,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3528,Z6748,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,(R (R Z7072 u28 28) u92 92),(R u1 Z42 1)⟩,⟨Z935,(R Z4706 u127 127),Z935,Z935⟩,⟨Z1911,(R Z5453 u127 127),Z1911,Z1911⟩,⟨Z2826,Z5968,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z310 7),Z4241,(R (R Z7449 u28 28) u92 92),(R u7 Z310 7)⟩,⟨(R u7 Z1141 7),Z4869,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,Z5621,Z2196,Z2196⟩,⟨(R u57 Z3031 57),Z6212,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z496,(R Z4432 u106 106),(R (R Z7735 u28 28) u92 92),Z496⟩,⟨(R Z1338 u92 92),(R Z5269 u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2310,Z5698,Z2310,Z2310⟩,⟨Z3359,Z6512,Z3359,Z3359⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4590,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1656,(R Z5362 u127 127),Z1656,Z1656⟩,⟨Z2596,Z5809,Z2596,Z2596⟩,⟨Z3575,Z6789,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,Z7196,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z4774 u106 106),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u7 Z1993 7),Z5482,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,Z6008,Z2864,Z2864⟩⟩,⟨⟨Z334,Z4283,(R (R Z7568 u28 28) u92 92),Z334⟩,⟨Z1177,Z4889,Z1177,Z1177⟩,⟨Z2242,Z5638,Z2242,Z2242⟩,⟨(R Z3120 u92 92),Z6292,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z543,Z4461,(R (R Z7763 u28 28) u92 92),Z543⟩,⟨(R Z1390 u92 92),(R Z5291 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2413,(R (R Z5760 u106 106) u127 127),Z2413,Z2413⟩,⟨Z3422,(R (R Z6568 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨Z777,Z4625,Z777,Z777⟩,⟨(R Z1734 u38 38),(R Z5389 u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2657,Z5829,Z2657,Z2657⟩,⟨Z3641,Z6828,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3722,Z6870,(R u1 Z13 1)⟩,⟨(R u65 Z847 65),Z4660,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1821 52),Z5409,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2732,(R Z5849 u127 127),Z2732,Z2732⟩⟩,⟨⟨Z194,Z4028,Z7280,Z194⟩,⟨(R Z1073 u93 93),Z4810,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5504,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u57 Z2947 57),Z6086,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4322,Z7634,(R u1 Z396 1)⟩,⟨(R u84 Z1221 84),Z5210,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2262,(R Z5669 u106 106),Z2262,Z2262⟩,⟨(R Z3237 u61 61),Z6404,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z579,Z4501,Z579,Z579⟩,⟨Z1559,(R Z5312 u127 127),Z1559,Z1559⟩,⟨(R u104 Z2488 104),(R Z5780 u106 106),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3500,Z6672,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,Z6983,(R u65 Z30 65)⟩,⟨Z899,(R Z4690 u127 127),Z899,Z899⟩,⟨Z1888,Z5439,Z1888,Z1888⟩,⟨Z2771,(R Z5865 u127 127),Z2771,Z2771⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4205,(R Z7382 u99 99),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1115,Z4845,Z1115,Z1115⟩,⟨(R u121 Z2128 121),(R Z5609 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),Z6168,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z460,Z4356,Z7682,Z460⟩,⟨(R u121 Z1271 121),(R Z5246 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2291 u106 106),(R Z5686 u127 127),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3325,Z6462,Z3325,Z3325⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4567 u106 106),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5348,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2541 121),Z5796,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,Z6756,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R (R Z7128 u28 28) u92 92),(R u65 Z62 65)⟩,⟨Z943,Z4715,Z943,Z943⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5468 u106 106),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2838,Z5978,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z316 7),Z4247,(R (R Z7491 u28 28) u92 92),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),Z4874,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,Z5625,Z2212,Z2212⟩,⟨(R u121 Z3046 121),Z6236,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z512,Z4440,(R (R (R Z7741 u28 28) u92 92) u99 99),Z512⟩,⟨Z1358,(R Z5273 u106 106),Z1358,Z1358⟩,⟨(R Z2342 u110 110),Z5702,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3376,(R (R Z6534 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z710 7),Z4598,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R Z5377 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2610 u116 116),(R Z5816 u127 127),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3593,Z6809,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3984,(R (R Z7217 u28 28) u92 92),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z4779,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5486,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R Z2875 u127 127),Z6026,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4289,Z7587,(R u7 Z339 7)⟩,⟨Z1191,Z4895,Z1191,Z1191⟩,⟨Z2246,Z5643,Z2246,Z2246⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6308,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z547,(R Z4466 u127 127),Z7775,Z547⟩,⟨(R u29 Z1461 29),Z5295,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2423,(R Z5764 u106 106),Z2423,Z2423⟩,⟨Z3428,Z6592,Z3428,Z3428⟩⟩,⟨⟨(R u78 Z796 78),Z4631,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1741,Z5393,Z1741,Z1741⟩,⟨(R (R Z2663 u99 99) u116 116),Z5833,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3647,(R (R Z6840 u28 28) u92 92),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3752,Z6931,(R u1 Z18 1)⟩,⟨Z859,Z4668,Z859,Z859⟩,⟨(R u52 Z1828 52),Z5413,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5853,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4036,Z7323,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z4828 u106 106),Z1077,Z1077⟩,⟨(R u104 Z2081 104),(R Z5508 u127 127),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u121 Z2951 121),Z6112,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4332 u106 106),(R (R Z7646 u28 28) u92 92),(R u65 Z421 65)⟩,⟨(R u84 Z1225 84),Z5216,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2273,Z5673,Z2273,Z2273⟩,⟨(R u126 Z3304 126),Z6416,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z587,Z4506,Z587,Z587⟩,⟨(R u29 Z1569 29),Z5319,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u104 Z2500 104),(R Z5784 u106 106),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3506,Z6716,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,(R (R Z6995 u28 28) u92 92),(R u65 Z34 65)⟩,⟨(R u84 Z904 84),Z4696,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1898 102),Z5445,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u126 Z2807 126),Z5869,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u102 Z292 102),Z4221,(R (R Z7401 u28 28) u92 92),(R u102 Z292 102)⟩,⟨Z1126,(R Z4859 u106 106),Z1126,Z1126⟩,⟨(R u46 Z2143 46),(R Z5613 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6184,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z469,Z4363,(R (R Z7694 u28 28) u92 92),Z469⟩,⟨Z1288,Z5251,Z1288,Z1288⟩,⟨Z2295,Z5690,Z2295,Z2295⟩,⟨Z3337,Z6472,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z683 78),(R Z4575 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1640,Z5354,Z1640,Z1640⟩,⟨(R u121 Z2548 121),Z5800,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,Z6766,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R (R Z7133 u28 28) u92 92),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),Z4723,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5472 u106 106) u127 127),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2843,Z5988,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z321 71),Z4263,Z7511,(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z4880,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2222,Z5630,Z2222,Z2222⟩,⟨(R u121 Z3059 121),Z6252,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z518,Z4448,(R (R Z7747 u28 28) u92 92),Z518⟩,⟨(R Z1365 u28 28),Z5277,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2347,(R Z5706 u127 127),Z2347,Z2347⟩,⟨Z3385,(R (R (R Z6544 u28 28) u92 92) u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),Z4603,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R (R Z5381 u106 106) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2614 52),Z5820,(R u52 Z2614 52),(R u52 Z2614 52)⟩,⟨Z3614,Z6814,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z156,Z3999,Z7239,Z156⟩,⟨Z1030,(R Z4789 u106 106),Z1030,Z1030⟩,⟨(R u71 Z2019 71),Z5490,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u52 Z2885 52),Z6040,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u71 Z362 71),Z4300,(R (R Z7591 u28 28) u92 92),(R u71 Z362 71)⟩,⟨Z1202,Z4901,Z1202,Z1202⟩,⟨Z2250,Z5647,Z2250,Z2250⟩,⟨(R u126 Z3200 126),(R Z6324 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z553,Z4477,Z7783,Z553⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5299,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R Z2449 u79 79),(R Z5768 u106 106),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3443,Z6614,Z3443,Z3443⟩⟩,⟨⟨(R u78 Z800 78),Z4638,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1754,Z5397,Z1754,Z1754⟩,⟨(R u52 Z2668 52),(R Z5837 u127 127),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3663,(R (R Z6845 u28 28) u92 92),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z6955,(R u65 Z22 65)⟩,⟨Z882,Z4675,Z882,Z882⟩,⟨(R u52 Z1838 52),(R Z5417 u127 127),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2749,Z5857,Z2749,Z2749⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4042,(R (R Z7353 u28 28) u92 92),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4836,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2091 57),Z5591,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2955 121),Z6128,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4342,Z7652,(R u65 Z428 65)⟩,⟨Z1232,(R Z5221 u127 127),Z1232,Z1232⟩,⟨Z2277,Z5677,Z2277,Z2277⟩,⟨Z3317,Z6436,Z3317,Z3317⟩⟩,⟨⟨(R Z595 u92 92),(R Z4554 u106 106),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5324,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2512 57),(R (R Z5788 u106 106) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,(R (R Z6738 u28 28) u92 92),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,Z7031,(R u1 Z38 1)⟩,⟨Z910,Z4700,Z910,Z910⟩,⟨(R u102 Z1903 102),Z5449,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z5954,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4232,(R (R Z7444 u28 28) u92 92),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R Z4864 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z2154 46),Z5617,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3021 57),(R (R Z6196 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z480,Z4422,Z7702,Z480⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5255,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2300 46),Z5694,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3352,(R (R Z6494 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z692 78),(R Z4582 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1652,Z5358,Z1652,Z1652⟩,⟨Z2560,Z5804,Z2560,Z2560⟩,⟨Z3569,Z6771,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R Z7154 u99 99),(R u65 Z70 65)⟩,⟨(R u84 Z999 84),(R Z4730 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5478,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2855,Z5996,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z328 71),(R Z4275 u106 106),(R (R Z7522 u28 28) u92 92),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),Z4884,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2238,Z5634,Z2238,Z2238⟩,⟨(R u52 Z3079 52),(R Z6268 u99 99),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨Z529,Z4454,(R (R (R Z7753 u28 28) u92 92) u99 99),Z529⟩,⟨Z1385,Z5285,Z1385,Z1385⟩,⟨Z2401,(R Z5755 u106 106),Z2401,Z2401⟩,⟨Z3412,(R (R Z6556 u28 28) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z725 7),Z4616,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),Z5385,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2623 52),Z5825,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3620,Z6820,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4010 u106 106),(R (R Z7251 u28 28) u92 92),(R Z165 u20 20)⟩,⟨(R u29 Z1041 29),Z4795,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5494,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u104 Z2914 104),Z6056,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z366 71),Z4307,Z7601,(R u71 Z366 71)⟩,⟨(R u84 Z1209 84),(R Z5198 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2254,(R Z5651 u127 127),Z2254,Z2254⟩,⟨(R u126 Z3206 126),Z6352,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z561,Z4482,Z7795,Z561⟩,⟨(R u126 Z1541 126),Z5303,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5772 u106 106),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3449,(R Z6638 u99 99),Z3449,Z3449⟩⟩,⟨⟨Z811,(R Z4646 u127 127),Z811,Z811⟩,⟨Z1782,Z5401,Z1782,Z1782⟩,⟨(R u52 Z2674 52),Z5841,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3670,Z6852,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R Z6865 u99 99),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z4652,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,Z5406,Z1791,Z1791⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z5846 u127 127),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u84 Z186 84),Z4025,(R Z7272 u99 99),(R u84 Z186 84)⟩,⟨Z1062,Z4805,Z1062,Z1062⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5500,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u57 Z2941 57),(R Z6074 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,Z4318,Z7627,Z387⟩,⟨Z1217,Z5206,Z1217,Z1217⟩,⟨Z2259,(R Z5666 u106 106),Z2259,Z2259⟩,⟨(R (R Z3233 u61 61) u64 64),Z6370,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z574,Z4494,Z7837,Z574⟩,⟨Z1553,Z5308,Z1553,Z1553⟩,⟨(R u46 Z2467 46),(R Z5777 u106 106),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3488,Z6660,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,Z6978,(R u65 Z27 65)⟩,⟨(R u84 Z892 84),Z4686,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1868 u99 99) u116 116),Z5436,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2767,(R Z5862 u127 127),Z2767,Z2767⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4192,(R Z7363 u99 99),(R (R Z271 u14 14) u38 38)⟩,⟨Z1105,Z4842,Z1105,Z1105⟩,⟨(R u121 Z2123 121),Z5596,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2960 121),(R Z6144 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z443,Z4347,Z7666,Z443⟩,⟨(R u57 (R u29 Z1254 29) 57),Z5243,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2288,Z5682,Z2288,Z2288⟩,⟨Z3322,(R (R Z6454 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u29 Z615 29),(R Z4562 u106 106),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5345,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2525 57),Z5793,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3530,Z6752,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3841,Z7078,(R u1 Z43 1)⟩,⟨(R Z938 u20 20),(R Z4707 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1914,(R Z5465 u106 106),Z1914,Z1914⟩,⟨Z2827,Z5972,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z312 7),Z4243,(R (R Z7450 u28 28) u92 92),(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),Z4870,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,Z5622,Z2198,Z2198⟩,⟨(R u57 Z3032 57),Z6220,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z499,Z4434,(R (R Z7737 u28 28) u92 92),Z499⟩,⟨Z1339,(R Z5270 u106 106),Z1339,Z1339⟩,⟨Z2334,Z5699,Z2334,Z2334⟩,⟨Z3372,Z6520,Z3372,Z3372⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4594,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1657 u92 92),(R Z5374 u106 106),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2605,(R Z5810 u127 127),Z2605,Z2605⟩,⟨Z3579,(R (R Z6796 u28 28) u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,Z7198,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4775,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1995 7),Z5483,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2872 u127 127),Z6014,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4284,(R Z7571 u99 99),(R u7 Z335 7)⟩,⟨Z1182,Z4891,Z1182,Z1182⟩,⟨Z2243,Z5640,Z2243,Z2243⟩,⟨(R (R Z3121 u92 92) u116 116),Z6296,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R Z544 u79 79),Z4462,(R (R Z7765 u28 28) u92 92),(R Z544 u79 79)⟩,⟨(R Z1391 u92 92),Z5292,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2415,(R Z5761 u106 106),Z2415,Z2415⟩,⟨Z3424,(R Z6576 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R Z779 u14 14),Z4627,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1735 u38 38),Z5390,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2660 u99 99) u116 116),Z5830,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3642,(R (R Z6829 u28 28) u92 92),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,Z6871,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z4662,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z5410,Z1822,Z1822⟩,⟨Z2735,Z5850,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4030,Z7291,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1074 u93 93),Z4811,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5505 u127 127),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6092,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4324,Z7639,(R u1 Z398 1)⟩,⟨Z1222,(R Z5212 u106 106),Z1222,Z1222⟩,⟨Z2263,(R Z5670 u106 106),Z2263,Z2263⟩,⟨(R u126 Z3301 126),Z6408,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z581,Z4502,Z581,Z581⟩,⟨Z1560,Z5314,Z1560,Z1560⟩,⟨(R u104 Z2489 104),(R Z5781 u106 106),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3501,Z6692,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,Z6988,(R u65 Z31 65)⟩,⟨(R u84 Z901 84),(R Z4691 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1893 u38 38),Z5440,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 Z2800 126),Z5866,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u102 Z289 102),Z4206,Z7387,(R u102 Z289 102)⟩,⟨Z1123,Z4846,Z1123,Z1123⟩,⟨(R Z2131 u106 106),(R Z5610 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2964 121),Z6172,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4358,(R (R Z7688 u28 28) u92 92),(R Z461 u14 14)⟩,⟨(R u121 Z1276 121),(R Z5248 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2292 u106 106),Z5687,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3326,Z6464,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z679 78),(R Z4568 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5349,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z5797,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,Z6758,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R (R Z7129 u28 28) u92 92),(R u65 Z63 65)⟩,⟨(R u84 Z945 84),Z4716,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5469 u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2839,Z5980,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z317 7),Z4248,(R (R Z7502 u28 28) u92 92),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),Z4876,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2213,Z5626,Z2213,Z2213⟩,⟨(R u121 Z3047 121),Z6240,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z514,Z4442,(R (R Z7742 u28 28) u92 92),Z514⟩,⟨(R Z1362 u28 28),(R Z5274 u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2344 u110 110),Z5703,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3378,(R (R Z6536 u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z713 7),Z4599,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R Z5378 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,Z5817,Z2611,Z2611⟩,⟨Z3594,Z6810,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3986,(R (R Z7228 u28 28) u92 92),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z4781,Z1023,Z1023⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5487 u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R Z2876 u127 127),Z6028,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4291,(R (R Z7588 u28 28) u92 92),(R u7 Z340 7)⟩,⟨Z1196,Z4896,Z1196,Z1196⟩,⟨Z2247,Z5644,Z2247,Z2247⟩,⟨(R u126 Z3195 126),(R (R Z6310 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z548,(R Z4468 u127 127),(R Z7778 u99 99),Z548⟩,⟨(R u29 Z1464 29),Z5296,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2428,(R Z5765 u106 106),Z2428,Z2428⟩,⟨Z3430,Z6598,Z3430,Z3430⟩⟩,⟨⟨(R u78 Z797 78),Z4632,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u102 Z1744 102),Z5394,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z5834 u127 127),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3649,(R (R (R Z6841 u28 28) u92 92) u99 99),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3753,Z6940,(R u65 Z19 65)⟩,⟨Z864,(R Z4670 u127 127),Z864,Z864⟩,⟨(R u52 Z1832 52),(R Z5414 u127 127),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5854,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4038,Z7334,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z4829,Z1079,Z1079⟩,⟨Z2083,(R Z5588 u106 106),Z2083,Z2083⟩,⟨(R u121 Z2952 121),Z6116,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4334,(R (R Z7648 u28 28) u92 92),(R u65 Z422 65)⟩,⟨(R u84 Z1226 84),Z5218,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2274,Z5674,Z2274,Z2274⟩,⟨(R u126 Z3305 126),(R Z6422 u99 99),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z590,Z4508,Z590,Z590⟩,⟨Z1584,Z5320,Z1584,Z1584⟩,⟨(R Z2503 u110 110),(R (R Z5785 u106 106) u127 127),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3517,(R (R Z6721 u28 28) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R (R Z6997 u28 28) u92 92),Z35⟩,⟨(R u84 Z905 84),Z4697,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1899 102),Z5446,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 Z2809 126),(R Z5870 u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4224,Z7405,(R u102 (R u78 Z293 78) 102)⟩,⟨Z1127,(R Z4861 u106 106),Z1127,Z1127⟩,⟨(R u46 Z2147 46),(R Z5614 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3018,Z6188,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z472 78),Z4364,(R (R Z7696 u28 28) u92 92),(R u78 Z472 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5252,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2296 46),Z5691,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3339,Z6480,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z684 78),(R Z4577 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1641,Z5355,Z1641,Z1641⟩,⟨(R u121 Z2550 121),(R Z5801 u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3564,Z6767,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R (R Z7134 u28 28) u92 92),(R u65 Z67 65)⟩,⟨(R u84 Z952 84),Z4724,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5473,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2848,(R (R Z5990 u28 28) u92 92),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z322 71),Z4266,(R (R Z7512 u28 28) u92 92),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z4881,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2225,(R Z5631 u127 127),Z2225,Z2225⟩,⟨(R u121 Z3060 121),(R (R Z6256 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z519,Z4450,(R (R (R Z7748 u28 28) u92 92) u99 99),Z519⟩,⟨(R Z1366 u28 28),Z5278,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5707 u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3386,(R (R Z6546 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),Z4604,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z5382,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2617 52),Z5821,(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3615,Z6815,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4001,(R (R Z7248 u28 28) u92 92),(R Z162 u20 20)⟩,⟨(R u29 Z1032 29),Z4792,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u71 Z2023 71),Z5491,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6044,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4303,(R (R Z7593 u28 28) u92 92),(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),(R Z4902 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2251,Z5648,Z2251,Z2251⟩,⟨(R u126 Z3201 126),Z6328,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z555,Z4478,Z7786,Z555⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5300,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5769 u106 106),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3445,Z6616,Z3445,Z3445⟩⟩,⟨⟨Z803,Z4640,Z803,Z803⟩,⟨(R u102 Z1757 102),Z5398,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u52 Z2669 52),Z5838,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3665,(R (R Z6847 u28 28) u92 92),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R (R Z6961 u28 28) u92 92),(R u65 Z23 65)⟩,⟨Z884,Z4681,Z884,Z884⟩,⟨(R u104 Z1855 104),Z5431,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2758,Z5858,Z2758,Z2758⟩⟩,⟨⟨Z247,Z4044,(R (R (R Z7355 u28 28) u92 92) u99 99),Z247⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4837 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),Z5592,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),(R (R Z6130 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4343,(R Z7653 u99 99),(R u65 Z430 65)⟩,⟨Z1235,Z5235,Z1235,Z1235⟩,⟨Z2278,Z5678,Z2278,Z2278⟩,⟨Z3318,Z6440,Z3318,Z3318⟩⟩,⟨⟨(R Z596 u92 92),(R Z4555 u106 106),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5325,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u57 Z2516 57),Z5789,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3524,(R Z6741 u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R (R Z7043 u28 28) u92 92),(R u1 Z39 1)⟩,⟨Z915,Z4702,Z915,Z915⟩,⟨(R u102 Z1905 102),Z5450,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 Z2816 126),Z5956,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4235,(R (R Z7445 u28 28) u92 92),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R Z4865 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2160 u58 58),Z5618,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3022 57),Z6200,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z483 78),Z4424,Z7727,(R u78 Z483 78)⟩,⟨Z1322,Z5256,Z1322,Z1322⟩,⟨(R u46 Z2302 46),Z5695,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3353,(R (R Z6496 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z695 78),(R Z4583 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1653 u92 92),Z5359,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u52 Z2564 52),Z5805,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3570,(R Z6772 u99 99),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R Z7155 u99 99),(R u65 Z71 65)⟩,⟨(R u84 Z1002 84),(R Z4731 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1977,Z5479,Z1977,Z1977⟩,⟨Z2857,Z5998,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z329 71),(R Z4276 u106 106),(R (R Z7525 u28 28) u92 92),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),Z4886,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2239 u99 99),Z5635,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6272,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z535,Z4456,(R (R Z7755 u28 28) u92 92),Z535⟩,⟨Z1386,Z5286,Z1386,Z1386⟩,⟨Z2402,(R Z5756 u106 106),Z2402,Z2402⟩,⟨Z3413,(R (R Z6558 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨Z758,(R Z4618 u127 127),Z758,Z758⟩,⟨(R Z1706 u99 99),Z5386,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2629,Z5826,Z2629,Z2629⟩,⟨Z3632,(R Z6822 u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4011 u106 106),(R (R Z7253 u28 28) u92 92),(R Z166 u20 20)⟩,⟨Z1046,Z4796,Z1046,Z1046⟩,⟨(R u104 Z2061 104),Z5495,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u104 Z2920 104),Z6060,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4308,Z7602,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1210,Z5200,Z1210,Z1210⟩,⟨Z2255,(R Z5652 u127 127),Z2255,Z2255⟩,⟨(R u126 Z3208 126),Z6356,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z564,Z4484,(R Z7799 u99 99),Z564⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5304,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2454,(R (R Z5773 u106 106) u127 127),Z2454,Z2454⟩,⟨Z3469,(R Z6640 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z814 1),(R Z4648 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R Z5402 u127 127),Z1787,Z1787⟩,⟨(R u52 Z2677 52),(R Z5842 u127 127),(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3708,Z6855,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3718,(R Z6866 u99 99),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z4654,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z5407 u127 127),Z1818,Z1818⟩,⟨(R u52 (R Z2690 u20 20) 52),Z5847,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨(R u84 Z187 84),Z4026,(R Z7275 u99 99),(R u84 Z187 84)⟩,⟨(R Z1070 u93 93),Z4807,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5501,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u57 Z2945 57),(R Z6076 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4319,Z7631,(R u1 Z389 1)⟩,⟨(R u84 Z1219 84),(R Z5207 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2260,(R Z5667 u106 106),Z2260,Z2260⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6374 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z576,Z4495,Z7850,Z576⟩,⟨(R u29 Z1554 29),(R Z5309 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u104 Z2485 104),(R (R Z5778 u106 106) u127 127),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3491,Z6664,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3799,Z6981,(R u65 Z28 65)⟩,⟨(R u84 Z894 84),Z4687,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1871,Z5437,Z1871,Z1871⟩,⟨Z2769,Z5863,Z2769,Z2769⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4195,Z7367,(R (R Z272 u14 14) u38 38)⟩,⟨Z1107,Z4843,Z1107,Z1107⟩,⟨(R u121 Z2125 121),(R Z5597 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2961 121),Z6148,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z450,Z4350,(R Z7672 u99 99),Z450⟩,⟨(R u121 Z1265 121),Z5244,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2289 u106 106),Z5684,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3323,(R (R Z6456 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R Z621 u14 14),(R Z4564 u106 106),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5346,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z5794,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,(R (R Z6754 u28 28) u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R (R Z7097 u28 28) u92 92),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R Z4708 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1923,(R Z5466 u106 106),Z1923,Z1923⟩,⟨Z2830,Z5974,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z314 7),Z4244,(R Z7468 u99 99),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),Z4871,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z5623,Z2207,Z2207⟩,⟨(R u57 Z3033 57),Z6224,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z503,Z4436,(R (R Z7738 u28 28) u92 92),Z503⟩,⟨(R Z1340 u92 92),(R Z5271 u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2336,Z5700,Z2336,Z2336⟩,⟨Z3373,Z6524,Z3373,Z3373⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4595,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1658 u92 92),(R Z5375 u106 106),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R Z2607 u116 116),Z5814,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3589,Z6806,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,Z7199,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z4776,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u7 Z1996 7),Z5484,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2873 u127 127),Z6016,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4286,Z7577,(R u7 Z336 7)⟩,⟨Z1184,Z4892,Z1184,Z1184⟩,⟨Z2244,Z5641,Z2244,Z2244⟩,⟨(R (R Z3123 u92 92) u116 116),Z6300,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R Z545 u79 79),Z4463,(R (R Z7767 u28 28) u92 92),(R Z545 u79 79)⟩,⟨(R Z1392 u92 92),Z5293,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2418,(R Z5762 u106 106),Z2418,Z2418⟩,⟨Z3425,Z6580,Z3425,Z3425⟩⟩,⟨⟨(R Z780 u14 14),Z4628,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1736,Z5391,Z1736,Z1736⟩,⟨(R Z2661 u116 116),(R Z5831 u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3644,Z6830,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,Z6878,(R u1 Z16 1)⟩,⟨(R u65 Z854 65),Z4664,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1826 52),(R Z5411 u127 127),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5851 u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4032,(R (R Z7310 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1075 u93 93),(R Z4812 u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u104 Z2073 104),Z5506,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u121 Z2949 121),Z6100,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4330 u106 106),Z7642,(R u65 Z415 65)⟩,⟨Z1223,Z5214,Z1223,Z1223⟩,⟨Z2264,(R (R Z5671 u106 106) u127 127),Z2264,Z2264⟩,⟨(R u126 Z3302 126),(R (R Z6410 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z583,Z4503,Z583,Z583⟩,⟨Z1563,Z5315,Z1563,Z1563⟩,⟨(R u104 Z2497 104),(R (R Z5782 u106 106) u127 127),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3503,Z6700,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R (R Z6992 u28 28) u92 92),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),(R Z4692 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1894 u38 38),Z5441,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 Z2803 126),(R Z5867 u127 127),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u78 Z290 78),Z4207,Z7392,(R u78 Z290 78)⟩,⟨Z1124,Z4847,Z1124,Z1124⟩,⟨(R u46 Z2137 46),(R Z5611 u106 106),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6176,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z462 u14 14),Z4359,(R (R Z7691 u28 28) u92 92),(R Z462 u14 14)⟩,⟨(R u121 Z1277 121),Z5249,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2293,Z5688,Z2293,Z2293⟩,⟨Z3328,(R Z6466 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z680 78),(R Z4570 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1634,Z5350,Z1634,Z1634⟩,⟨(R u121 Z2544 121),Z5798,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3547,Z6760,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R (R (R Z7130 u28 28) u92 92) u99 99),(R u65 Z64 65)⟩,⟨(R u84 Z947 84),(R Z4720 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1957 102),(R Z5470 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2840,Z5982,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z318 71),(R Z4252 u127 127),Z7503,(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),Z4877,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2219,Z5627,Z2219,Z2219⟩,⟨(R u121 Z3048 121),Z6244,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z515,Z4444,(R (R Z7744 u28 28) u92 92),Z515⟩,⟨(R Z1363 u28 28),(R Z5275 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2345 u110 110),(R Z5704 u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3382,(R (R Z6538 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z714 7),Z4601,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R Z5379 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2612 u116 116),Z5818,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3596,(R Z6811 u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3990,Z7229,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u29 Z1025 29),Z4782,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5488,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R Z2877 u127 127),Z6032,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4295,(R (R Z7589 u28 28) u92 92),(R u7 Z342 7)⟩,⟨Z1197,Z4898,Z1197,Z1197⟩,⟨Z2248,Z5645,Z2248,Z2248⟩,⟨(R u126 Z3197 126),(R (R Z6312 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z550,(R Z4474 u106 106),(R Z7779 u99 99),Z550⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5297 u127 127),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2429,(R Z5766 u106 106),Z2429,Z2429⟩,⟨Z3433,Z6600,Z3433,Z3433⟩⟩,⟨⟨(R u78 Z798 78),Z4634,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u102 Z1750 102),Z5395,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2665 u99 99),Z5835,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3651,(R (R Z6842 u28 28) u92 92),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,(R (R Z6949 u28 28) u92 92),(R u65 Z20 65)⟩,⟨Z873,(R Z4672 u127 127),Z873,Z873⟩,⟨Z1833,Z5415,Z1833,Z1833⟩,⟨Z2746,Z5855,Z2746,Z2746⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4039,Z7342,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,Z4832,Z1082,Z1082⟩,⟨(R u57 Z2086 57),Z5589,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2953 121),Z6120,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4336,(R (R Z7649 u28 28) u92 92),(R u65 Z424 65)⟩,⟨(R u84 Z1227 84),Z5219,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2275,Z5675,Z2275,Z2275⟩,⟨(R u126 Z3306 126),(R Z6424 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4510 u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5321,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2507,(R Z5786 u106 106),Z2507,Z2507⟩,⟨Z3519,Z6722,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,Z7003,(R u1 Z36 1)⟩,⟨(R u84 Z906 84),Z4698,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1900 102),Z5447,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z5871 u127 127),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4228,(R (R Z7413 u28 28) u92 92),(R u7 Z302 7)⟩,⟨Z1128,(R Z4862 u106 106),Z1128,Z1128⟩,⟨(R u46 Z2149 46),(R Z5615 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3019 57),Z6192,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4366 u127 127),(R Z7698 u99 99),(R u78 Z477 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5253,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2297 46),(R Z5692 u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3341,Z6484,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z689 78),(R Z4579 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1642,Z5356,Z1642,Z1642⟩,⟨(R u121 Z2551 121),Z5802,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3566,(R (R Z6769 u28 28) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R (R Z7136 u28 28) u92 92),(R u65 Z68 65)⟩,⟨Z969,(R Z4726 u127 127),Z969,Z969⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5474,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2852,(R (R Z5992 u28 28) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z325 71),Z4267,Z7513,(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z4882 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2236 u99 99),Z5632,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3069 u127 127),Z6260,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z522,Z4451,(R (R (R Z7750 u28 28) u92 92) u99 99),Z522⟩,⟨Z1379,Z5280,Z1379,Z1379⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5753 u106 106),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3388,(R (R Z6548 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z722 7),Z4610,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),Z5383,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2619 52),(R Z5822 u127 127),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3616,Z6817,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z163,Z4002,(R (R Z7249 u28 28) u92 92),Z163⟩,⟨(R u29 Z1034 29),Z4793,(R u29 Z1034 29),(R u29 Z1034 29)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5492,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u104 Z2912 104),Z6048,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4304,(R (R Z7594 u28 28) u92 92),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1205 u20 20),(R Z4903 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2252,(R Z5649 u127 127),Z2252,Z2252⟩,⟨(R u126 Z3203 126),Z6340,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z557,Z4479,Z7791,Z557⟩,⟨(R (R u29 Z1473 29) u61 61),Z5301,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5770 u106 106),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3446,Z6628,Z3446,Z3446⟩⟩,⟨⟨Z804,Z4643,Z804,Z804⟩,⟨(R Z1762 u106 106),Z5399,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 Z2671 52),Z5839,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3666,(R Z6849 u99 99),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3778,Z6965,(R u65 Z24 65)⟩,⟨(R Z885 u20 20),Z4682,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 Z1857 104),(R Z5433 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2761,(R Z5859 u127 127),Z2761,Z2761⟩⟩,⟨⟨(R Z268 u14 14),(R Z4046 u127 127),(R (R Z7356 u28 28) u92 92),(R Z268 u14 14)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4839 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2097 57),Z5593,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2957 121),(R (R Z6132 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4344,Z7654,(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R Z5237 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2285,(R Z5679 u127 127),Z2285,Z2285⟩,⟨Z3319,Z6446,Z3319,Z3319⟩⟩,⟨⟨(R Z597 u92 92),(R Z4556 u106 106),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5340,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2518 57),Z5790,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3525,Z6742,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,(R Z7046 u99 99),(R u1 Z40 1)⟩,⟨Z917,Z4703,Z917,Z917⟩,⟨Z1908,Z5451,Z1908,Z1908⟩,⟨(R u126 (R u102 Z2818 102) 126),Z5960,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4236,(R (R (R Z7446 u28 28) u92 92) u99 99),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R Z4866 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,Z5619,Z2189,Z2189⟩,⟨(R u57 Z3029 57),Z6204,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4430 u106 106),(R (R Z7733 u28 28) u92 92),(R Z490 u106 106)⟩,⟨(R Z1336 u92 92),(R Z5257 u127 127),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u46 Z2304 46),Z5696,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3355,Z6500,Z3355,Z3355⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4584 u106 106),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1654 u92 92),Z5360,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u52 Z2576 52),(R Z5806 u127 127),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3572,Z6776,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z87,Z3882,Z7167,Z87⟩,⟨(R u84 Z1008 84),(R Z4732 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1990 7),(R Z5480 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2858,(R Z6002 u99 99),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z332 71),Z4278,(R (R Z7527 u28 28) u92 92),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z4887,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2240 u99 99),Z5636,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z3118 u116 116),Z6280,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z540 u79 79),Z4458,(R (R Z7756 u28 28) u92 92),(R Z540 u79 79)⟩,⟨(R Z1388 u92 92),Z5287,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2404,(R Z5758 u106 106),Z2404,Z2404⟩,⟨Z3415,(R (R Z6560 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨Z764,Z4622,Z764,Z764⟩,⟨Z1712,Z5387,Z1712,Z1712⟩,⟨Z2632,(R Z5827 u127 127),Z2632,Z2632⟩,⟨Z3633,Z6823,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4012 u106 106),(R (R Z7254 u28 28) u92 92),(R u84 Z181 84)⟩,⟨Z1050,Z4797,Z1050,Z1050⟩,⟨(R u104 Z2062 104),Z5496,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 Z2924 104),(R (R Z6062 u28 28) u92 92),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4310 u127 127),(R Z7612 u99 99),(R u71 Z368 71)⟩,⟨Z1212,Z5201,Z1212,Z1212⟩,⟨Z2256,(R Z5663 u106 106),Z2256,Z2256⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6360,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z569 u28 28),Z4486,(R Z7822 u99 99),(R Z569 u28 28)⟩,⟨(R u126 Z1544 126),Z5305,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u46 Z2455 46),(R Z5774 u106 106),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3470,(R Z6644 u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z817 1),Z4649,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z5403,Z1788,Z1788⟩,⟨(R u52 Z2678 52),Z5843,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3712,Z6859,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3719,(R Z6868 u99 99),(R u1 Z11 1)⟩,⟨(R u65 Z845 65),Z4655,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,Z5408,Z1820,Z1820⟩,⟨Z2719,Z5848,Z2719,Z2719⟩⟩,⟨⟨Z189,Z4027,Z7279,Z189⟩,⟨Z1072,Z4808,Z1072,Z1072⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5502 u127 127),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u57 Z2946 57),Z6080,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4320,(R (R Z7633 u28 28) u92 92),(R u1 Z392 1)⟩,⟨(R u84 Z1220 84),Z5209,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2261,(R Z5668 u106 106),Z2261,Z2261⟩,⟨(R (R Z3235 u61 61) u64 64),Z6400,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z577,Z4496,Z577,Z577⟩,⟨(R u29 Z1557 29),Z5310,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2487,(R Z5779 u106 106),Z2487,Z2487⟩,⟨Z3498,Z6670,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3800,(R (R Z6982 u28 28) u92 92),(R u65 Z29 65)⟩,⟨Z897,Z4688,Z897,Z897⟩,⟨Z1885,Z5438,Z1885,Z1885⟩,⟨Z2770,Z5864,Z2770,Z2770⟩⟩,⟨⟨(R u78 Z287 78),Z4204,Z7369,(R u78 Z287 78)⟩,⟨Z1108,Z4844,Z1108,Z1108⟩,⟨(R u121 Z2126 121),(R Z5608 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),Z6166,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z456,Z4352,Z7677,Z456⟩,⟨(R u121 Z1270 121),Z5245,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2290 u106 106),Z5685,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3324,Z6460,Z3324,Z3324⟩⟩,⟨⟨(R u78 Z632 78),(R Z4565 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5347,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2538 121),(R Z5795 u127 127),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3534,Z6755,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,Z7098,(R u1 Z45 1)⟩,⟨(R Z942 u20 20),Z4712,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5467 u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2836,Z5976,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z315 7),Z4245,Z7476,(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),Z4873,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,(R Z5624 u127 127),Z2210,Z2210⟩,⟨(R u57 Z3034 57),Z6232,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z509,Z4438,(R (R Z7740 u28 28) u92 92),Z509⟩,⟨Z1341,(R Z5272 u106 106),Z1341,Z1341⟩,⟨Z2339,(R Z5701 u127 127),Z2339,Z2339⟩,⟨Z3375,Z6532,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z707 7),Z4596,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,(R Z5376 u106 106),Z1659,Z1659⟩,⟨(R Z2608 u116 116),(R Z5815 u127 127),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3591,(R (R Z6808 u28 28) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3983,(R (R Z7205 u28 28) u92 92),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z4778,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u7 Z1997 7),Z5485,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2874,Z6020,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z337 7),Z4287,(R (R Z7578 u28 28) u92 92),(R u7 Z337 7)⟩,⟨Z1186,(R Z4893 u127 127),Z1186,Z1186⟩,⟨Z2245,(R Z5642 u127 127),Z2245,Z2245⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6304,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z546,Z4464,Z7772,Z546⟩,⟨Z1393,Z5294,Z1393,Z1393⟩,⟨Z2420,(R Z5763 u106 106),Z2420,Z2420⟩,⟨Z3427,Z6588,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z795 78),Z4630,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u102 Z1739 102),Z5392,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R Z2662 u99 99) u116 116),Z5832,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3645,(R (R Z6839 u28 28) u92 92),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3732,(R (R Z6891 u28 28) u92 92),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),Z4666,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,Z5412,Z1827,Z1827⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5852 u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4035,(R (R Z7322 u28 28) u92 92),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z4826,Z1076,Z1076⟩,⟨(R u104 Z2074 104),(R Z5507 u127 127),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z2950 121),Z6104,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4331 u106 106),(R (R Z7643 u28 28) u92 92),(R u65 Z418 65)⟩,⟨Z1224,Z5215,Z1224,Z1224⟩,⟨Z2266,Z5672,Z2266,Z2266⟩,⟨(R u126 Z3303 126),(R (R Z6412 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z585,Z4504,Z585,Z585⟩,⟨(R u29 Z1566 29),(R Z5317 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u104 Z2498 104),(R Z5783 u106 106),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3505,Z6708,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R (R (R Z6994 u28 28) u92 92) u99 99),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),Z4695,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1897,(R Z5444 u106 106),Z1897,Z1897⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z5868 u127 127),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4215 u106 106),Z7396,(R u102 (R u78 Z291 78) 102)⟩,⟨Z1125,(R Z4848 u127 127),Z1125,Z1125⟩,⟨Z2140,(R Z5612 u106 106),Z2140,Z2140⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6180,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z467 78),Z4362,(R (R Z7693 u28 28) u92 92),(R u78 Z467 78)⟩,⟨(R Z1282 u93 93),Z5250,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2294 u106 106),Z5689,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3333,(R Z6468 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z681 78),(R Z4571 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1635,(R Z5353 u106 106),Z1635,Z1635⟩,⟨(R u121 Z2547 121),Z5799,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,Z6761,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R (R Z7131 u28 28) u92 92),(R u65 Z65 65)⟩,⟨(R u84 Z948 84),Z4722,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1960 102),(R Z5471 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2842,Z5984,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z319 71),Z4255,Z7508,(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),Z4879,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2221,Z5629,Z2221,Z2221⟩,⟨(R u121 Z3058 121),Z6248,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z517,Z4447,(R (R Z7745 u28 28) u92 92),Z517⟩,⟨(R Z1364 u28 28),(R (R Z5276 u106 106) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2346 u110 110),Z5705,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3384,(R (R (R Z6542 u28 28) u92 92) u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),Z4602,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1677 1),(R Z5380 u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2613,Z5819,Z2613,Z2613⟩,⟨Z3613,Z6812,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3998,Z7235,Z141⟩,⟨(R u29 Z1028 29),Z4787,(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨(R u71 Z2018 71),Z5489,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2878,Z6036,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z361 71),Z4296,(R (R (R Z7590 u28 28) u92 92) u99 99),(R u71 Z361 71)⟩,⟨Z1198,Z4899,Z1198,Z1198⟩,⟨Z2249,(R Z5646 u127 127),Z2249,Z2249⟩,⟨(R u126 Z3199 126),Z6316,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z551,(R Z4476 u106 106),(R Z7781 u99 99),Z551⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5298,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2438,(R (R Z5767 u106 106) u127 127),Z2438,Z2438⟩,⟨Z3437,(R Z6602 u99 99),Z3437,Z3437⟩⟩,⟨⟨(R u78 Z799 78),Z4636,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u102 Z1751 102),(R Z5396 u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u52 Z2667 52),(R Z5836 u127 127),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3661,(R (R Z6844 u28 28) u92 92),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z6950,(R u65 Z21 65)⟩,⟨Z881,Z4674,Z881,Z881⟩,⟨(R u52 Z1834 52),(R Z5416 u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2748,(R Z5856 u127 127),Z2748,Z2748⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4040,Z7344,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,Z4834,Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z5590,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2954 121),Z6124,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4340,(R (R Z7651 u28 28) u92 92),(R u65 Z427 65)⟩,⟨Z1228,Z5220,Z1228,Z1228⟩,⟨Z2276,Z5676,Z2276,Z2276⟩,⟨(R Z3315 u127 127),Z6428,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z594,(R Z4512 u127 127),Z594,Z594⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5323,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2509 57),(R (R Z5787 u106 106) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,Z6725,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R Z7016 u99 99),(R u1 Z37 1)⟩,⟨Z909,Z4699,Z909,Z909⟩,⟨(R u102 Z1902 102),Z5448,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 Z2813 126),(R Z5872 u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z303 7),Z4231,(R (R Z7424 u28 28) u92 92),(R u7 Z303 7)⟩,⟨Z1129,(R Z4863 u106 106),Z1129,Z1129⟩,⟨Z2151,(R (R Z5616 u106 106) u127 127),Z2151,Z2151⟩,⟨(R u57 Z3020 57),(R (R Z6194 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4368 u127 127),Z7699,(R u78 Z478 78)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5254,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2299 46),Z5693,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3351,Z6492,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z690 78),(R Z4580 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1646,Z5357,Z1646,Z1646⟩,⟨Z2556,Z5803,Z2556,Z2556⟩,⟨Z3568,Z6770,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R Z7138 u99 99),(R u65 Z69 65)⟩,⟨(R u84 Z997 84),(R Z4728 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1969 102),Z5476,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2854,Z5994,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z326 71),(R Z4274 u106 106),Z7518,(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),Z4883,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2237 u99 99),Z5633,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3071,Z6264,Z3071,Z3071⟩⟩,⟨⟨Z523,Z4452,(R (R (R Z7751 u28 28) u92 92) u99 99),Z523⟩,⟨Z1384,Z5283,Z1384,Z1384⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5754 u106 106),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3390,(R (R Z6554 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),Z4614,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z5384,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2620 52),Z5823,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3619,(R (R Z6819 u28 28) u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4003,(R (R (R Z7250 u28 28) u92 92) u99 99),(R Z164 u20 20)⟩,⟨(R u29 Z1038 29),Z4794,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5493 u127 127),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2913,Z6052,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z365 71),Z4306,(R (R Z7596 u28 28) u92 92),(R u71 Z365 71)⟩,⟨(R Z1207 u20 20),Z5196,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2253,Z5650,Z2253,Z2253⟩,⟨(R u126 Z3204 126),Z6348,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z559,Z4480,Z7793,Z559⟩,⟨(R u126 Z1539 126),(R Z5302 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5771 u106 106),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3447,(R Z6632 u99 99),Z3447,Z3447⟩⟩,⟨⟨(R Z809 u79 79),Z4644,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1773,Z5400,Z1773,Z1773⟩,⟨(R u52 Z2672 52),Z5840,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3668,Z6850,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R (R Z6972 u28 28) u92 92),(R u65 Z25 65)⟩,⟨(R Z887 u20 20),Z4683,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1859,Z5434,Z1859,Z1859⟩,⟨Z2764,Z5860,Z2764,Z2764⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4048 u127 127),(R (R Z7358 u28 28) u92 92),(R (R Z269 u14 14) u38 38)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4840,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2099 57),Z5594,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2958 121),Z6136,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z436,Z4345,Z7656,Z436⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5238,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2286,Z5680,Z2286,Z2286⟩,⟨Z3320,Z6448,Z3320,Z3320⟩⟩,⟨⟨(R Z598 u92 92),(R Z4558 u106 106),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1606,(R Z5342 u106 106),Z1606,Z1606⟩,⟨(R u57 Z2521 57),Z5791,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3527,Z6744,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,Z7049,(R u1 Z41 1)⟩,⟨Z928,Z4704,Z928,Z928⟩,⟨Z1909,Z5452,Z1909,Z1909⟩,⟨Z2825,Z5964,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z309 7),Z4240,(R (R Z7447 u28 28) u92 92),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),Z4868,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,Z5620,Z2194,Z2194⟩,⟨(R u57 Z3030 57),(R Z6208 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z493,(R Z4431 u106 106),(R (R (R Z7734 u28 28) u92 92) u99 99),Z493⟩,⟨(R Z1337 u92 92),(R Z5268 u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2308,(R Z5697 u127 127),Z2308,Z2308⟩,⟨Z3357,(R Z6508 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4586 u106 106) u127 127),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1655 u92 92),Z5361,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5808,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3574,(R (R Z6783 u28 28) u92 92),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3883,(R (R Z7192 u28 28) u92 92),Z88⟩,⟨(R (R u84 Z1017 84) u92 92),Z4772,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1992 7),Z5481,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,(R Z6004 u99 99),Z2863,Z2863⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4280,(R (R Z7530 u28 28) u92 92),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1175 71),(R Z4888 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2241 u99 99),(R Z5637 u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6284,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R Z541 u79 79),Z4460,(R (R Z7758 u28 28) u92 92),(R Z541 u79 79)⟩,⟨(R Z1389 u92 92),Z5290,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2407,(R Z5759 u106 106),Z2407,Z2407⟩,⟨Z3417,(R (R Z6566 u28 28) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z775,Z4624,Z775,Z775⟩,⟨Z1726,Z5388,Z1726,Z1726⟩,⟨Z2652,Z5828,Z2652,Z2652⟩,⟨Z3635,Z6826,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4014,Z7261,(R u84 Z183 84)⟩,⟨Z1053,Z4800,Z1053,Z1053⟩,⟨(R u104 Z2064 104),Z5497,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2926 u116 116),(R (R Z6064 u28 28) u92 92),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4311 u127 127),(R Z7615 u99 99),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u84 Z1213 84),Z5202,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2257,(R Z5664 u106 106),Z2257,Z2257⟩,⟨Z3231,(R (R Z6364 u28 28) u92 92),Z3231,Z3231⟩⟩,⟨⟨(R Z570 u28 28),Z4490,(R Z7827 u99 99),(R Z570 u28 28)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5306 u127 127),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u46 Z2458 46),(R Z5775 u106 106),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3471,(R Z6650 u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z823 1),Z4650,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1789,Z5404,Z1789,Z1789⟩,⟨(R u52 Z2680 52),Z5844,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3713,Z6860,Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41653 ok41653)
