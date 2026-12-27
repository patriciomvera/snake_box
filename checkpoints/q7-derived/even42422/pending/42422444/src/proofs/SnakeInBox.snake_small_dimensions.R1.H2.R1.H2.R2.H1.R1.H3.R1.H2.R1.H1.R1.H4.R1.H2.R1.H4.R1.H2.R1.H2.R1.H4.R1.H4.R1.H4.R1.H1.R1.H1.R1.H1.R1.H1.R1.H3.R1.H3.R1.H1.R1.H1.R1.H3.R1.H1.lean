import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s15739 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 8560172045895129923620) (lf 548869) (lf 548869)) (lf 21475369022) (lf 109412288176133265261609034) (lf 8634031095177303195712)) (node (lf 14161191059) (lf 57730333745161) (lf 893021) (lf 134702523547656)) (node (lf 1008911880453079184) (lf 14698569875) (lf 3342673) (lf 138003608961118)) (node (lf 1958063) (lf 140202833862875) (lf 136352327729216) (lf 891787498379329544))) (node (node (node (lf 11074084997) (lf 118758396592208) (lf 11074084997) (lf 11074084997)) (lf 13624713411) (lf 16040943823) (lf 128656283091016)) (node (lf 1294487) (lf 1486237360290619458) (lf 1148555360443678910) (lf 134701315686420)) (node (lf 6778363941) (lf 9003002017000365523092) (lf 3457383) (lf 138004682096720)) (node (lf 2523172) (lf 53332690018337) (lf 1867876) (lf 828750302298767380))) (node (node (node (lf 1206988890464952324) (lf 7969885260326791331908) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 13490495621) (lf 2056403) (lf 9150593983432754987092)) (node (lf 120409073901723) (lf 13557596300) (lf 3260687) (lf 1130514567479771162)) (node (lf 1400875) (lf 136904298930377) (lf 3539321) (lf 8559964864919107715080)) (node (lf 105015911276715) (lf 15369789635) (lf 136355146301546) (lf 999880487445594132))) (node (node (lf 1140957193) (lf 40136939708425) (lf 136905775325369) (lf 9371954915616207143002)) (node (lf 12819112095) (lf 16040714443) (lf 3408183) (lf 138001998200902)) (node (lf 11611234469) (lf 9224371956933029675162) (lf 116559775957036) (lf 972868788104658952)) (node (lf 8523341883) (lf 8121032805) (lf 9150638997438796218412) (lf 7231862355198526914592)))) (node (node (node (node (lf 1335429) (lf 108864000540742) (lf 1335429) (lf 1335429)) (lf 12953575609) (lf 131407411962059) (lf 136352327729216)) (node (lf 14161240211) (lf 119310502125705) (lf 2007261) (lf 1130512367248523272)) (node (lf 11476967587) (lf 51132995624981) (lf 3359067) (lf 138001460625470)) (node (lf 12819226791) (lf 140202699612367) (lf 123158724870216) (lf 8560199052099731406856))) (node (node (node (lf 13221601413) (lf 909834889216999492) (lf 13221601413) (lf 13221601413)) (lf 14161600707) (lf 140203773485263) (lf 119860995244116)) (node (lf 2214780937) (lf 13893198019) (lf 3252619) (lf 137998642053140)) (node (lf 125355869642914) (lf 66526963769429) (lf 3457387) (lf 747678911130927112)) (node (lf 2539582) (lf 12986944728738600517664) (lf 123159932829786) (lf 747687708029386772))) (node (node (node (lf 11611021453) (lf 972885277557784644) (lf 11611021453) (lf 11611021453)) (lf 8412670170696942895236) (lf 9224480056518695862450) (lf 9371999948313946046548)) (node (lf 119859250970779) (lf 5436465227) (lf 3326235) (lf 137999850668064)) (node (lf 102816082665643) (lf 136354476007624) (lf 3391869) (lf 8559982879317617229832)) (node (lf 9224227824150620029082) (lf 1053967672365564066) (lf 109962706092076) (lf 828750302432985110))) (node (node (lf 5436088337) (lf 57730333745223) (lf 1121531563521802424) (lf 9371999951612480929882)) (node (lf 14966579355) (lf 1071978770998051014) (lf 3350935) (lf 138004682555502)) (node (lf 12684992677) (lf 6510321755) (lf 125355869110316) (lf 891813890416492552)) (node (lf 140200686117051) (lf 991337) (lf 8633941019886220738618) (lf 7969876233336327274528)))) (node (node (node (node (lf 1597603) (lf 122058140074078) (lf 1597603) (lf 1597603)) (lf 106115557171361) (lf 1126030764498567338) (lf 8412724209487914467392)) (node (lf 116558232961156) (lf 128106595131529) (lf 69826438225983) (lf 1130534357481406472)) (node (lf 12013854883) (lf 12544200349672429731860) (lf 3440993) (lf 1130514570432561222)) (node (lf 1581231) (lf 1144037465621479582) (lf 119860995244116) (lf 8560262102494514708488))) (node (node (node (lf 1122313) (lf 1044942878038360132) (lf 1122313) (lf 1122313)) (lf 8338874188302428700867) (lf 203417839222866) (lf 136353669906516)) (node (lf 5972959253) (lf 15772377291) (lf 3383707) (lf 137998776270870)) (node (lf 11678310562) (lf 8120901717) (lf 3424627) (lf 666607517010395144)) (node (lf 16644571321) (lf 123709890961569) (lf 139652607492186) (lf 891813891221798932))) (node (node (node (lf 1302673) (lf 8560262135479863541828) (lf 1302673) (lf 1302673)) (lf 113263121064130) (lf 17114800375) (lf 128657893703776)) (node (lf 2214846491) (lf 5302214727) (lf 3375405) (lf 137999447359520)) (node (lf 129205167022243) (lf 104576584825608357357961242) (lf 3506557) (lf 7969714090555602108424)) (node (lf 12953559227) (lf 13134568224772871192612) (lf 9371900847131911159852) (lf 8560262110191096102934))) (node (node (lf 10805715081) (lf 57729796874309) (lf 1007723) (lf 9372063005305799114848)) (node (lf 1318945) (lf 12396644407632502259728) (lf 3522881) (lf 1130514568553513002)) (node (lf 846771849111306380) (lf 14832853205) (lf 119859250413626) (lf 999900281473581064)) (node (lf 140200551866527) (lf 7047258185) (lf 139650460008506) (lf 91270471614500)))) (node (node (node (node (lf 1409392645) (lf 972885282792341572) (lf 1409392645) (lf 1409392645)) (lf 4765294659) (lf 7315693613) (lf 9371900862525073948744)) (node (lf 14228299908) (lf 1044953874296258696) (lf 140204310388959) (lf 1130507969470382092)) (node (lf 1351717) (lf 119311307415701) (lf 3391845) (lf 138002265931850)) (node (lf 105564794618000) (lf 1843297) (lf 136353669906516) (lf 6051207677487115059220))) (node (node (node (lf 109960827576452) (lf 122058139484240) (lf 109960827576452) (lf 109960827576452)) (lf 15369543875) (lf 2023651) (lf 9150566961834990714964)) (node (lf 50031738740763) (lf 13624713357) (lf 3326221) (lf 1130496975293464602)) (node (lf 11678310562) (lf 8120901705) (lf 3424633) (lf 747680010642571272)) (node (lf 1414197357163397146) (lf 827491) (lf 139653010145376) (lf 882786896194338836))) (node (node (node (lf 1695903) (lf 8560262136579375169606) (lf 1695903) (lf 1695903)) (lf 1646665) (lf 25233924184) (lf 136355146301546)) (node (lf 4228112407) (lf 7449731143) (lf 3424565) (lf 16443179174)) (node (lf 1053944578930204834) (lf 122610245066955) (lf 3408255) (lf 101166210940936)) (node (lf 1564735) (lf 1099004218327990436) (lf 8634058105779951190060) (lf 882790194729222170))) (node (node (lf 1812111379) (lf 57729259970569) (lf 2056427) (lf 1130480481410842632)) (node (lf 105563922088080) (lf 14698586323) (lf 3195211) (lf 138001461477438)) (node (lf 7449600047) (lf 1810645) (lf 116561118134336) (lf 882780299124572168)) (node (lf 9371810785588751483038) (lf 16712016073) (lf 9371954898024021098554) (lf 101166076264484))))) (node (node (node (node (node (lf 548883) (lf 8560181053094384680996) (lf 548883) (lf 548883)) (lf 21475368992) (lf 109412288176133265261609002) (lf 9150539929242110165056)) (node (lf 10403111059) (lf 119310502125765) (lf 208915397443676) (lf 138001058430984)) (node (lf 123158188531856) (lf 981901281160872082) (lf 3375445) (lf 138004682702958)) (node (lf 11745452199) (lf 123710025195679) (lf 139650862661696) (lf 7969885227341442498568))) (node (node (node (lf 13221568645) (lf 127554489745488) (lf 13221568645) (lf 13221568645)) (lf 14161584323) (lf 16040943791) (lf 136352864600136)) (node (lf 2214780949) (lf 1486246156383641666) (lf 1148555360443547838) (lf 134702523645972)) (node (lf 125905692565667) (lf 9003002018649834291348) (lf 3359083) (lf 1130534363252768862)) (node (lf 2523156) (lf 53332689952801) (lf 1917034) (lf 720657309608706068))) (node (node (node (lf 147335631970308) (lf 8560181070686570725444) (lf 147335631970308) (lf 147335631970308)) (lf 125908377215173) (lf 1859795) (lf 9371954912317672259668)) (node (lf 120409073868947) (lf 14765605004) (lf 3326223) (lf 137999044706330)) (node (lf 58827831877675) (lf 1117015867454554312) (lf 3187075) (lf 828747002958528520)) (node (lf 105015911211163) (lf 15369789603) (lf 139653681234026) (lf 1044916484390387732))) (node (node (lf 5435957261) (lf 48933703852103) (lf 136904835801273) (lf 8634103167064992415834)) (node (lf 14966595743) (lf 14966972615) (lf 3522871) (lf 138002266636362)) (node (lf 12684992683) (lf 9224371956933029609626) (lf 1409068) (lf 999890385868931080)) (node (lf 8523341871) (lf 7047258185) (lf 9371999926323713490988) (lf 101166211137568)))) (node (node (node (node (lf 1597573) (lf 111063023796298) (lf 1597573) (lf 1597573)) (lf 106115691389089) (lf 131407411962027) (lf 8412697187890150195264)) (node (lf 1220629) (lf 128106595147913) (lf 2007229) (lf 1130514566271811592)) (node (lf 12013838499) (lf 48933972254741) (lf 3391835) (lf 1130525565012131902)) (node (lf 16040452263) (lf 140202699612319) (lf 125357748158536) (lf 972852292208951304))) (node (node (node (lf 11074183301) (lf 107764488208452) (lf 11074183301) (lf 11074183301)) (lf 15235342531) (lf 1144045712696787118) (lf 123159530176596)) (node (lf 5972959255) (lf 14698537163) (lf 3416479) (lf 137999850586134)) (node (lf 125355399856260) (lf 6510288981) (lf 3285391) (lf 828743704423596040)) (node (lf 1573049) (lf 123710025212121) (lf 125358956118106) (lf 7969732111551181389844))) (node (node (node (lf 11610988677) (lf 999906875724660804) (lf 11610988677) (lf 11610988677)) (lf 1630279) (lf 2040053) (lf 9372062998708729348180)) (node (lf 119859250946194) (lf 5436465223) (lf 3457321) (lf 134702523744288)) (node (lf 102815948431523) (lf 1794139) (lf 3416479) (lf 747685508200792072)) (node (lf 9224227824150619963546) (lf 13134568226422340206660) (lf 116559775957036) (lf 7969714098252183502870))) (node (node (lf 9731940489) (lf 48933166964745) (lf 1121530463204868280) (lf 9150612004428334268512)) (node (lf 12819095703) (lf 53331750363153) (lf 3375425) (lf 138001058709546)) (node (lf 11611185293) (lf 6241869909) (lf 128654404042796) (lf 909828288926007304)) (node (lf 140200686117039) (lf 860233) (lf 119859250413626) (lf 8191237162221244547104)))) (node (node (node (node (lf 106663500726404) (lf 127555698212968) (lf 106663500726404) (lf 106663500726404)) (lf 12953559201) (lf 1126029114627145898) (lf 9371999937318829768768)) (node (lf 14228299922) (lf 128107668906121) (lf 1720444884832075870) (lf 1130488178260787212)) (node (lf 15235080355) (lf 119311307530437) (lf 3490145) (lf 138001997496390)) (node (lf 1581229) (lf 9371954918371161129118) (lf 123159530176596) (lf 8560289124092278980616))) (node (node (node (lf 139273) (lf 108863999836230) (lf 139273) (lf 139273)) (lf 1613893) (lf 2023669) (lf 8265123246295321624660)) (node (lf 5972860937) (lf 129207314768067) (lf 3178765) (lf 1130525562327777302)) (node (lf 11678310562) (lf 66526963769417) (lf 3252619) (lf 7969660047360073564168)) (node (lf 34638576050203) (lf 123709958095064) (lf 125359358771296) (lf 101165002522644))) (node (node (node (lf 1433745) (lf 8560289157077627813956) (lf 1433745) (lf 1433745)) (lf 13423403202) (lf 2039929) (lf 136354475212896)) (node (lf 4228128799) (lf 6375989323) (lf 3522861) (lf 1130534359092019232)) (node (lf 837765199746654370) (lf 104576584825608357357895706) (lf 3539325) (lf 747687707224080392)) (node (lf 12685107373) (lf 128108474179749) (lf 136350985551916) (lf 101166211088410))) (node (node (lf 1187977) (lf 44535120437257) (lf 1007707) (lf 9150639028225121796196)) (node (lf 6510092321) (lf 1728595) (lf 3547567) (lf 138000118448170)) (node (lf 1433647) (lf 1810651) (lf 125356808634426) (lf 1044936277747367944)) (node (lf 864796144299262110) (lf 16712016101) (lf 8265123232001670463546) (lf 999890387747979300)))) (node (node (node (node (lf 4630618117) (lf 108862791876678) (lf 4630618117) (lf 4630618117)) (lf 5033730115) (lf 1957999) (lf 119860189937736)) (node (lf 10604437650) (lf 1044953874296242312) (lf 140204310388927) (lf 1130514566540247052)) (node (lf 368677) (lf 9003002018649834406084) (lf 3424613) (lf 1130525565817438282)) (node (lf 12550824099) (lf 53332690051161) (lf 139652204838996) (lf 828744804740546580))) (node (node (node (lf 13422952585) (lf 127555697705040) (lf 13422952585) (lf 13422952585)) (lf 125908377182403) (lf 2023635) (lf 9371927890719907987540)) (node (lf 1270046982769172498) (lf 14832722061) (lf 3162383) (lf 138001058578458)) (node (lf 7046733833) (lf 123709622493385) (lf 3449251) (lf 828744803935240200)) (node (lf 105016045559963) (lf 7181475939) (lf 128658162139236) (lf 8560172037099036901396))) (node (node (node (lf 1695919) (lf 1044946171204337738) (lf 1695919) (lf 1695919)) (lf 44535120453701) (lf 206716307046488) (lf 8412724223781565628506)) (node (lf 6375858207) (lf 7449862223) (lf 3473717) (lf 16845832358)) (node (lf 1053944579064422562) (lf 122610245066907) (lf 3539327) (lf 882796795557085192)) (node (lf 4362592315) (lf 1099005867796758692) (lf 8412724198492798189612) (lf 8560172040397571784730))) (node (node (lf 10134659219) (lf 57730333810761) (lf 2056411) (lf 1130484879457419272)) (node (lf 123156108132496) (lf 14295916739) (lf 3342667) (lf 138001998348358)) (node (lf 1433771) (lf 1826911) (lf 119859653066816) (lf 7969876220142187741192)) (node (lf 1144019871287591070) (lf 136355080077512) (lf 9371999934020294885434) (lf 999900283352629284))))) (node (node (node (node (node (lf 548899) (lf 1044925280483409956) (lf 548899) (lf 548899)) (lf 12953575613) (lf 109412288167125515646877738) (lf 9371900858127027437632)) (node (lf 14161207443) (lf 110514274869385) (lf 2056413) (lf 1130507969201946632)) (node (lf 1335331) (lf 1744981) (lf 3391829) (lf 1130512370872401982)) (node (lf 12819226795) (lf 140202833862863) (lf 116561655005256) (lf 8560181037701221892104))) (node (node (node (lf 10000375941) (lf 1044957170481561694) (lf 10000375941) (lf 10000375941)) (lf 15235326147) (lf 17114718415) (lf 139651399532616)) (node (lf 1543675913) (lf 1486246157188972619) (lf 1148555359906676926) (lf 138001058529300)) (node (lf 125905692565637) (lf 1777753) (lf 3391851) (lf 5534689829625983565832)) (node (lf 20669825044) (lf 53332287299617) (lf 2031736) (lf 7969714097152671875092))) (node (node (node (lf 1206988890464952324) (lf 909834882237677636) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 15369674949) (lf 1859763) (lf 9150611997831264501844)) (node (lf 102265185853586) (lf 14765555852) (lf 3195163) (lf 1130525562596212762)) (node (lf 10994520702001000833058) (lf 123159866671304) (lf 3219847) (lf 7231817306008113594376)) (node (lf 102816351084699) (lf 15772442819) (lf 139654620758136) (lf 8560262109091584475156))) (node (node (lf 2214731785) (lf 57729796874311) (lf 1121531563521933528) (lf 9150612001129799385178)) (node (lf 10671579287) (lf 16040714439) (lf 3359035) (lf 16845684816)) (node (lf 11611234445) (lf 9224362949183415074970) (lf 119858310889516) (lf 1044926382142717960)) (node (lf 8523341855) (lf 860261) (lf 105565599039546) (lf 1044926383753330720)))) (node (node (node (node (lf 1335443) (lf 12349390928) (lf 1335443) (lf 1335443)) (lf 12953575585) (lf 1126030764498763978) (lf 9150566950839874437184)) (node (lf 696341) (lf 128107668906181) (lf 1810621) (lf 137997836746760)) (node (lf 15235063971) (lf 51132995510293) (lf 3440987) (lf 1130534361105285182)) (node (lf 16040583343) (lf 1144037465621479630) (lf 128656283091016) (lf 999873890375827464))) (node (node (node (lf 13221666949) (lf 972885284000301124) (lf 13221666949) (lf 13221666949)) (lf 14161633475) (lf 1958121) (lf 125358553464916)) (node (lf 5972877321) (lf 15772278987) (lf 3449251) (lf 134702523662358)) (node (lf 1026915284114751620) (lf 66526426865737) (lf 3482023) (lf 7231790284410349322248)) (node (lf 16644571321) (lf 123710025212065) (lf 128657491050586) (lf 101166211039252))) (node (node (node (lf 94567664820356) (lf 1044942872669454404) (lf 94567664820356) (lf 94567664820356)) (lf 1468216364308684866) (lf 2007269) (lf 136354072559706)) (node (lf 981886983952621714) (lf 6376005711) (lf 3195179) (lf 1130507970812559392)) (node (lf 129205167038635) (lf 52232909840411) (lf 3441021) (lf 828750301493461000)) (node (lf 9224218816401005428890) (lf 13134568226422340206628) (lf 8412670155297269645356) (lf 101166211055638))) (node (node (lf 10805715085) (lf 57729259986953) (lf 2056315) (lf 9150639026026098540640)) (node (lf 14966579351) (lf 12396644407632502259728) (lf 3408193) (lf 1130507971483648042)) (node (lf 12684992653) (lf 6510321749) (lf 136350985551916) (lf 101164197216264)) (node (lf 140200686117023) (lf 66527500738633) (lf 123157785346106) (lf 891800692518862880)))) (node (node (node (node (lf 872488965) (lf 130854233096302) (lf 872488965) (lf 872488965)) (lf 12953526433) (lf 7315742821) (lf 116561655005256)) (node (lf 116558232961156) (lf 1044953874296258756) (lf 1720444884832075838) (lf 1130493675819008012)) (node (lf 12013887651) (lf 121510599237829) (lf 3514795) (lf 1130525565549002822)) (node (lf 1417361) (lf 1144037465621381278) (lf 125358553464916) (lf 101166210973708))) (node (node (node (lf 598025) (lf 972886383511928902) (lf 598025) (lf 598025)) (lf 55531042054213) (lf 2007251) (lf 8412697198885266473044)) (node (lf 5972959241) (lf 1053962173398212802) (lf 3195149) (lf 1130493676758532122)) (node (lf 1368226) (lf 6510288969) (lf 3375481) (lf 8559955857719852957704)) (node (lf 1414197357364863018) (lf 123709958095008) (lf 128657893703776) (lf 999900282278887444))) (node (node (node (lf 1695889) (lf 972886377069412422) (lf 1695889) (lf 1695889)) (lf 13826064583) (lf 206716307046488) (lf 128658162139236)) (node (lf 4228112411) (lf 7449731147) (lf 3375413) (lf 134702523777060)) (node (lf 1053937981860438178) (lf 104576584816600607743361050) (lf 3359103) (lf 828752500516749320)) (node (lf 12953559213) (lf 1099005867797004484) (lf 8265123224305089069100) (lf 882806692369694746))) (node (node (lf 1319057) (lf 57730333745221) (lf 1007675) (lf 9371999957110039068772)) (node (lf 123708011454623) (lf 6107603027) (lf 3342661) (lf 1130525563669954602)) (node (lf 4228243499) (lf 15101305045) (lf 128655343566906) (lf 7305793433487435923464)) (node (lf 1144019871287689390) (lf 15638241481) (lf 8634058113476532584506) (lf 1044926384021766180)))) (node (node (node (node (lf 9463472261) (lf 972886382303969350) (lf 9463472261) (lf 9463472261)) (lf 5033746499) (lf 8523735147) (lf 123158724870216)) (node (lf 10604437650) (lf 1663051) (lf 140203773386943) (lf 137998105182220)) (node (lf 6778363941) (lf 9003002018649834406036) (lf 3457381) (lf 1130534361910591562)) (node (lf 12550824083) (lf 53332690051105) (lf 1785946) (lf 7969669061156398088212))) (node (node (node (lf 109960827576452) (lf 1044953873154637912) (lf 109960827576452) (lf 109960827576452)) (lf 14295834821) (lf 2023603) (lf 8412724220483030745172)) (node (lf 1270064574955216914) (lf 14832672909) (lf 3211535) (lf 1130507970409906202)) (node (lf 19865075748) (lf 136904298930389) (lf 3473785) (lf 675614716265152520)) (node (lf 103916399648939) (lf 876643) (lf 136354743648356) (lf 891794095449096212))) (node (node (node (lf 113261375897744) (lf 1044953867785797712) (lf 113261375897744) (lf 113261375897744)) (lf 48933166964805) (lf 136905775456473) (lf 8634085152666482901082)) (node (lf 10805829787) (lf 13893198023) (lf 3522869) (lf 138001461329982)) (node (lf 1417261) (lf 122610245001371) (lf 105564659515436) (lf 891803994811842568)) (node (lf 69823350956091) (lf 196819964199010) (lf 9150593961442522431532) (lf 1044919782925271066))) (node (node (lf 10403094675) (lf 48933703852041) (lf 2056379) (lf 137999850471432)) (node (lf 123158188531870) (lf 14295916691) (lf 3178833) (lf 138002266783818)) (node (lf 1433767) (lf 69825498701915) (lf 125357211287616) (lf 8191237149027105013768)) (node (lf 1144019321196232862) (lf 61030211084363) (lf 109964048269376) (lf 882795692287361060))))) (node (node (node (node (node (lf 1204357) (lf 107764488912964) (lf 1204357) (lf 1204357)) (lf 106115691421857) (lf 109412288176132714901618730) (lf 123158187999296)) (node (lf 12013756563) (lf 128107668906183) (lf 2056381) (lf 1130511267736879112)) (node (lf 11208532131) (lf 48933972369429) (lf 3539285) (lf 1130514569895690302)) (node (lf 16040452267) (lf 140202833862815) (lf 1638472) (lf 909801896888844296))) (node (node (node (lf 11074117765) (lf 891820490707484740) (lf 11074117765) (lf 11074117765)) (lf 13624729795) (lf 17114718383) (lf 9150611991234194735176)) (node (lf 5972877333) (lf 12175328519692063694914) (lf 3187075) (lf 1130507970007253012)) (node (lf 94569074278532) (lf 53332287332425) (lf 3441003) (lf 5903624711100845686792)) (node (lf 20669825044) (lf 12986944728738600517712) (lf 2080894) (lf 8191075026037589147668))) (node (node (node (lf 9731940485) (lf 8560199085085080240196) (lf 9731940485) (lf 9731940485)) (lf 15369543813) (lf 1728691) (lf 9371972926716181774420)) (node (lf 119857371898002) (lf 1695823) (lf 3277083) (lf 1130534358689366042)) (node (lf 10994736881380318601250) (lf 136354006204616) (lf 3375485) (lf 693629114774667272)) (node (lf 9224227824150620029098) (lf 15772442787) (lf 7822284272944942678060) (lf 747685509140316182))) (node (node (lf 5435957257) (lf 44535120453641) (lf 1121531563521933496) (lf 9150639022727563657306)) (node (lf 12819095707) (lf 16040845519) (lf 3391803) (lf 138003608813662)) (node (lf 95119232770189) (lf 1810525) (lf 123156845821996) (lf 882806691161735176)) (node (lf 106115691405487) (lf 8121032777) (lf 8043645209526441345082) (lf 882793493264105504)))) (node (node (node (node (lf 1597587) (lf 118759605190744) (lf 1597587) (lf 1597587)) (lf 12953559225) (lf 1126030764498763946) (lf 9371927879724791709760)) (node (lf 10000416900) (lf 119310502109321) (lf 137455329837244) (lf 1130531058946473992)) (node (lf 11476983971) (lf 12544200349672429731908) (lf 3490139) (lf 1130512371275055172)) (node (lf 1433773) (lf 1008928926708908190) (lf 1736788) (lf 1044909887320621064))) (node (node (node (lf 13221798021) (lf 999906881764573252) (lf 13221798021) (lf 13221798021)) (lf 15235375299) (lf 1949928) (lf 128657088397396)) (node (lf 2214764553) (lf 14698504387) (lf 3547567) (lf 1130507970141470742)) (node (lf 125355869642884) (lf 5973385289) (lf 3359091) (lf 7305577260705321746440)) (node (lf 2031801) (lf 123710025179297) (lf 136354072559706) (lf 855785094202769428))) (node (node (node (lf 1216014783430770704) (lf 8191327254005001420868) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 113263121064130) (lf 2007253) (lf 125359358771296)) (node (lf 1302559) (lf 7449747535) (lf 3244331) (lf 1130514567882424352)) (node (lf 102816082649251) (lf 104576584825608357357961290) (lf 3473789) (lf 720650712538939400)) (node (lf 9224227823600260169882) (lf 13134550210374361710628) (lf 9150539918246993887276) (lf 882787995705966614))) (node (node (lf 1187981) (lf 48933703852101) (lf 1040507) (lf 9371999954911015813216)) (node (lf 14966841503) (lf 1513254010252492816) (lf 3440961) (lf 1130512369530224682)) (node (lf 103915460010125) (lf 15101305051) (lf 139649520484396) (lf 972878683709308936)) (node (lf 140200551866543) (lf 8121032805) (lf 136351925076026) (lf 101166211170340)))) (node (node (node (node (lf 2483101701) (lf 891820489499525188) (lf 2483101701) (lf 2483101701)) (lf 1597507) (lf 7315742765) (lf 8265096218100487585864)) (node (lf 116558232961156) (lf 1044945627757707400) (lf 1720444884831944766) (lf 137999850504204)) (node (lf 15235113123) (lf 121510599237781) (lf 3375461) (lf 1130534361642156102)) (node (lf 1581201) (lf 1144036915530023070) (lf 128657088397396) (lf 5903633724897170210836))) (node (node (node (lf 9664798852) (lf 111063023091786) (lf 9664798852) (lf 9664798852)) (lf 11953868501719538221060) (lf 2007219) (lf 8634058127770183745620)) (node (lf 1269787) (lf 14832722117) (lf 3260685) (lf 137999850618906)) (node (lf 1425575) (lf 8120967257) (lf 3408249) (lf 5903633718300100444168)) (node (lf 1414197357364863002) (lf 123709823844512) (lf 136354475212896) (lf 1071957876316946452))) (node (node (node (lf 1433759) (lf 1044943972181082182) (lf 1433759) (lf 1433759)) (lf 13826056386) (lf 25233924200) (lf 136354743648356)) (node (lf 6375596059) (lf 6375989319) (lf 3391797) (lf 138000119152682)) (node (lf 1053944579064430763) (lf 121510733439131) (lf 3383707) (lf 8560027915313891016712)) (node (lf 105565801365676) (lf 1099005867797004452) (lf 8412697176895033917484) (lf 101165405175834))) (node (node (lf 1204243) (lf 48933166948361) (lf 2089211) (lf 9372063010803357253738)) (node (lf 123708011454609) (lf 6107586627) (lf 3227975) (lf 1130534359763107882)) (node (lf 7449468971) (lf 1843421) (lf 109964048269376) (lf 7453367386077380771848)) (node (lf 1144019871287689374) (lf 136904835899593) (lf 9371927876426256826426) (lf 891813892295540772)))) (node (node (node (node (lf 10000343173) (lf 1044943976342028358) (lf 10000343173) (lf 10000343173)) (lf 13356277955) (lf 17114718443) (lf 125357748158536)) (node (lf 1237138) (lf 58829979607107) (lf 1148555360443678942) (lf 738671711003901972)) (node (lf 827429) (lf 9002984002601856041108) (lf 3359079) (lf 138003608223824)) (node (lf 102266595197074) (lf 53332690018385) (lf 1835104) (lf 6051252713483388846100))) (node (node (node (lf 1155085) (lf 891820483728162884) (lf 1155085) (lf 1155085)) (lf 15369576645) (lf 2056419) (lf 8634085149367948017748)) (node (lf 10404369013426501148690) (lf 14765605060) (lf 3244303) (lf 1130512368456482842)) (node (lf 162734700527624) (lf 136903762026697) (lf 3506553) (lf 7969669054559328321544)) (node (lf 103916399583387) (lf 15772459235) (lf 139653278580836) (lf 8560181044298291658772))) (node (node (node (lf 1187857) (lf 1044957166320730192) (lf 1187857) (lf 1187857)) (lf 57729259987013) (lf 136905775456441) (lf 9150593986731289870426)) (node (lf 10805829783) (lf 14966972619) (lf 3359031) (lf 138001863983172)) (node (lf 1351139264859242508) (lf 9224371956933029675210) (lf 109962706092076) (lf 91268592566280)) (node (lf 8523358271) (lf 1908841) (lf 9150611975841031946284) (lf 747687708834693152))) (node (node (lf 12013707411) (lf 57729796874249) (lf 1007725) (lf 1130496974085505032)) (node (lf 1008911880453079184) (lf 14698569923) (lf 3211601) (lf 134704671424600)) (node (lf 1564847) (lf 123710025195727) (lf 128655746220096) (lf 8560172030501967134728)) (node (lf 1581121) (lf 61030076604459) (lf 8412670166292385923136) (lf 8191237164420267802660))))))
set_option maxRecDepth 524288 in
private def p15739 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b1a153c3ff054d0e660ba892e85e30e64178429f87fe0a8a002c1750366000c00280bf053e051a168c8e70e2e0b4438e40cb80b2015c23b84790856032a2f2c1b30be5032e2f280eb01961a6e37481790db9032e37488ed01961b9a2d8c8e10e35032e06586b705b61aac067804f126224cc25d854309661794075805708f211f449a84910b620d343788157123a057400a869a926b015c23c847d0dda055c48e815d002a1a622d8c47b08ee16c234ac0150d2924ce02c805708f611e423e82b50022056c36b49318d56179406f86c911da179406f8485076a11e423d80eb05b6033c02784bd0a8a13e449888950976150c27e847708fa24cc24881b30bf20e8c37249338e121c141d1826705d924c616d89290e0e0d34152c3ff054924a623d847708fa12440d985f7069a1b8a488c3ff0be91aae2f280df125117962f286aa91ff11dc21548ed8bca03b4355412f832604ba2f2c0a90196016402b847b08ee11e423e86b70d9223b407186dd0dce1794307834d0dc60ad4008815b0dae06cc0ef85f08c1f11ec23b847d03b6077c2fb45e581521b2407186e700ae23b436e80cb0d6e016423d847908fa179436b815b02ae004415a86e3069a064c2f3c47b08ee11f430781e10bcd179605486c900ae23b436e80cb0d6e11f40d985e501521b2410a86da8dbf010434b4015802a0102065c05708f611e423e80e901961b7c37340cb80ae11ec23e80cb11e3003409946df8dbe244436b46df91e2039c36e88ff016e06dc067805900ae11dc23c8175009e12fc29984f70dbe1b8c1ff842b0dd11b7e478805908f611e444a82b50dc2085c110824d04c21b7a478c47b08f223c2497c1790ded24b602c8057125711dc23c842a91870b6c461492980ca019c36849119222056a357c47708fa1aba493c07b124524960c0842a82b304240ac492381da0272490c07b123d026e03d809a923f037c04e491d88f211f40b28156923723ac02749198a8a12f40274917842a06c248ac181085d23fe03288ff0d91060e0c18202922701bc0cc415988f211f40b0815892230034065490f88ae04f4265853c921b11e423e810e8a03140427484b8919f00ac047416b80de05ac46741838a7213ba087c10f0306056a285c08d0b2d06de23b8479036e142c0f085c287330e641c6490b82fa04c2484c457120f120c29b854b0a91241626d84cb8a5a132a481c037000e032a480c07b013d041e0be8106836f06dc285c47908fa15d2236c54b0a1506de23681b68d5f039c0bf81fc8a7314ec29c46138d7a231c35745058a9614122fdc1ff0c26077c2fd461388ee11e40ed81e10c2521ce439848291ff037446448fd87c221aa463c0e5118d23ee03688c48d831ae41ff86c091e30b5c16988f091d301ac474409b81d6026a47cc059085523de23d84790de2225437748f581d60282479c3ff0dc523c637188ef912a1b82476c47d08ee03840fe44b58a8a12d2436c431090621b429744b18962125a466c431119a145a472c2e311c923ae25d8543096523a600e804c91cf0b5416c871091cb11ec23b839691c700340ad48e1912a1c5246fc01f006d14ae0c48130898f14ac26348dd823e193a46dc47d08ee08240fa48bf88fa11dc45f48d985be0e5a46bc2cb01ae013c25f84a9895213dc12648d581c211f423b817f041a07e2469c051033123460358036919f009c02648cd8aae14ba097c47d08f204ba465c5590a4b152c29248c788fa11ec463412f830a055a094c129001204ba464c47d08f60322147c28f0721231e04180cc918b009402648c388f611e416b82d311831c5c44a871c917f07d41048702820f041c0994887843e094a2aac00b0022049a2a3c4950963155425884e78a8e120a271c47d08f603320fbc2e3072d07d60fb805703e9138623e847908ee0634215805903f112be227823d06f20c6a255c4af09c506de0db84e7095613840d444e5910e139245ec1110226112245dc3e708a922be45784e489af152c26b44ad8a7212b42778200894f129c27e82ee9173043400944df8aae137a45bc3f9085d125e2378496910f155c26a44d98346120c44384d8916b0dcc24745318a6210c2459c47708a21282281c5030a13155c28448b18a1222be2ab8534915b01d40cc48ab88960fe423248a98862143429d8530914f11f40e481cb03360552452c53b09b106460cb819100b9228e006800f0791228608b818702a9227e1bc8245057d22761b982b1057d14461d385390a7614421eac44d07a9226e0858109112122660f481c8912f01cc01b489585ba089c15a489380f6023a3c1c8930f1609943c1489391161e3c1348780839b11f40e981cc912311f40e6488f80a201541c7488d83aa123a445c27b04c61e12444c4830a36221e29d854c821b042c0868448910b0b74127488385be0ad2440c451071921fe06f80f890fb10bc0c0887b85ce017243cc3770585024603d809082070ddc16240fd8206014407e446b889611aa43bc44b08a211a22fdc47708f211f42fd439180e600e2148c29100710e361c88059071921d624182010a92152c27648738a9212ac438c53708b121be241850910db155c2a3486b88ae0f34434c5370a33152c28c4441888210d4433c377091d219629a88638aae1552430c089018d181e17d82fd002504e60878183027117f62fe83330c0d) (ReplayFast.packedGroup 6 0x1a6c386804f097612f42a18545096613e41508001028e0a94376414788f211f438c8157028e1a62030c16b05850016163805f002a11ec23b847908fa03540bb869b009e12f42a284f90dc22254002821700c206cc15385f7049b124438d4061890a0a8403088f6842f017c0bb82c701aa1a6c02786e10952096410b8252800b12f42a284cd098a035446082d9000a0932254c4bb0a8613f416382ee849b12f42a284f9058e005415088c0843b085407c417785ca1b820a3c15d0089017e36e805f0e1e1a6c16580d50bd9041624283b5002a11ec23e87230da60b641d185e480bf1b7416580d500be1a6c02784bf0a6613dc25e8545098a035413382cb002a0934001c0030179017e17080d50596121402f804f02ea02fe36b80618e320b0a02fc2e104ce0b2c25e84bf0a8a14cc26284f7049a035400a8003043a02fc0d98932802b017c368801508f611dc0658061072d02e623d847905690186065847700b611f402f801505c61bec065847700b611f402f806100be005416f80b90e0e236c37e40b981721a7402f801505ce1c3436f817704ce0b1c02d821d07fe04cc08281470952133a05cc2c700be0054173870d0dbe05dc05c804f0976150c27e82f08d3b017c02d869c8dbf017c36f890d125e1bb236fc01505be1b7c34bc6970e321b5a36fc485007e0b0a0a2c2e30e25017e0a2806700be032c36f86e50def05f402e46df828a019c02d81370dc90a7e26284cd09f20a7a0a2c47b002a11dc06588d902891a5613982ec83ef01bc0814145802a032c23d8477028a0b1c1cb4145828a05d406a8015019611ec23b804f097a151426284cd09f21a5436f829f03ed1b7e34a8015019611ec23b83970d9f0b8c17387168d2b0054065847b08ee0e5c34a805b026d1a5634a814502ea035402784bd0a8a13e426684c50dc60a7e06a829e8d2b05140ba80d5009e12ec2a184fd002a0bc4065847b08ee0e5c173872085e311ec23b82f0828b00540a2847b08ee032c46c4145802a032c0a286cf0dee05e406a8015019611ec23b804f0976150c27e8695121a1c7c486847b08ee1bcc178c26705e11a5637b817901aa1a5436b41f783ee1c4234ac47908fa05ec0ac871902ae057402784bb0a8612cc34a80170dbd1a5625d854309661a5238fc1f70ddd1bde00a814505b11b3e47282d085b31bdc48686e885ab061c215414588f611dc06582e7072d00560a2801505aa235c16c86cf0e150b6645f80d508f211ec44a88c30e461c5416c8177009e12ec2a184fd05de1c7a46bc0151279230e23c847b112a1c54133871e85ab005416a88bf80ce1c7a38cc17b12390b5600a871b05aa1c2c00a86cf819611dc23e817f11fe07e216ac145002a1c8c16a80d502f2013c25e8545098a133427c86cf121a0a7c37a46cf8dce00560b980148bdb013c25d854309fa099c177417382fa04da00ac6cf002a11ec23c805b056a088410b889502e617b437246d180ca019c38488d50da1005600a869c8df71c140fc82090df51a76065847708fa1c6436e406183fa1c2200ac145002a06cc03086e88be3088403782c480c312442f84015819611dc23e869d002a2434376818903f9005636b817b0dae0514065847708fa018400a869b0e3307e410486da802b11e423e815702ba230c06b804f0976150c25980148e1b22fc38646f188fa07f234ec69d02f61b3c23d84790d3a016c15a821702e6238446b86f28d3b051403086f1121a238448686f304ce230c06b8399094d018603080670de6247434e46f1828a076434d84791186035c23e804f0976150c25986d702ae057400ac91d002a1a5a367c145069a1b3c0bd86f10e3205fc383471982fa0d34494871c8d9f0d340a280cb08ee11f448d89310de224ac38e81b30922017403a85f98e32121423b847d076a1b3c1d185f8925724e4383491b869a0514065847708fa0ba4125891b0de224ac473893983f2082437e492b869a1c7409b892892370d344984145828a0b84387c181125505160c0892b028a1c6c38f870f0e1611f4065847703f2051447fc2090e011c3e0a282e50e2a099c164806701aa24e437a8175094f013c25384ba828b06040a245ed81ae019c16688d7009e1c3c25d8273094d051623b8479085623fc0a2834d090a11f417087070be20df42f688d50769051623b8479126e246c0ba834d01ae23fc23b84790e32019c166804f097a15142668145085524de170842a828b015449d8937028924ee08281330dc524de242815d126a00a60268029057d24d624282c292370d34499893b126a23da47fc8ff1236063449f870a9237032c23b847d127e07f438540419236010247fc93708f611e44a082e1056a085c47f8173031a1c2446b88e691ff11e447f8941926e0d34065847708fa1c1c0c681fc927f06cc49ec6f51273243437348ff85c223fa49bc34d036624dc4708187127224ee23e8479030e056c008847b05c20ad249cc47708f21c44172842a926f06cc49ac34d0196121423d847908fa24cc17082b50022085c11082c5126a235c379818702b5235e033826711ad24d60b9806f00b924ce3788931921a1b8a497c8db0dd523b615088f68987130c027429f800a0a7a460c47b08f22302473c47b08f21c143858895069a1c1a470c8f7069a1bd2065c0cb00ae04da2f8c47708fa17c2355c1b70d82)) (q (ReplayFast.packedGroup 6 0x4be23b812e894f14ec29844a58a76146a1edc54b07b5128e27984f0894313cc26e449f89e6134a241c5150a2511a628a850e88cf14b429444658a5a1482218c52d0a3903462ab80d08827155c29144118aae147a207c4e909e910362a9848287ff154424143db8a92120a1ecc54f09050f5e2a6848281a314bc218407981a201e21e2c44d07ad0e6623c840e86cb11dc252436388ee12820e4c47d03910d8623b849e86bf11dc25143238896119218ec44f06390c8623d8360863f11e4209431b88f60d8a18bc47b06c90bc623d835e85d311341ed42d9889a0f62168c44f06450b2e227831e858f113c18d42a7889e0c82152c47908210a7e23c840c8517112c23341cf889611a20e5c47d039d071e23e81ca81ab11f40e34045853a0112019c0d5006509461138884849b00841c8400380061a42125c0030d190876001868a842f000c34441fd80061a1a0fac0030cf506de00186788367000c34240bb80061a3a03cc079017505f61e2801282f3037c050414581c603e20a1c317013104be20f84a4808b005c357801708ee11f40fa812f028606dc00b817f11b611ec23c85ad002e11dc23e81fd01de01120a1c01711b61aec00b814511b611dc23e81f508f61bac0c98571028615920a2c01702fe11dc23e81fd01de236c02240cd89d213ea00bc017028a242c00684e3016e06dc06680090267014401b40cd828a243400b80030d1619fc06683ff0d2103360be847b08ee11e423e842b0266016400680cc82ef000c3414145802e051406d4159823e21aa0a2c07308f611f4481410580a201541cb401782e6005a06cc0210071033e03680f8817f015c47c404f8982013a02fc01d11a1005e35b801700be02fc001868500b2121415f821f050a0942065c021112d017e371847d002e015c23c80cf02b6032c02f80be819f032c23c847d0dae06cc06786e880bf017c06d40cf87fe15d2065c92d002d02fe36e86e3002e0164387869b05a2033c05f80e3126a00fc37480d90d2d02fe2428177017d017e217807300120a2c01c4017802e1c6449a401780be005c35580d50db9005e06586bd002e00ca065c0170209017e001847b08ee056435586d700be051434287070e1a0ffc37c817901960e5c125847b08f2239c2d640cb85c6032a0bcc0730439051637181b308f611e423e8179028a17d41ff86e8828b11ec23b8397028905e612582e30196051410b82a5054e0854381405f8dba1b8c36b81590d56017c0d9817908f211f437483ff0bf61b6c10a85e882f30b4437480d98dca03643644177836605140bb41598d6e056436b417580e601720acc6dd002e06cc0bb86e3028b0d3437340db800619f2065c2e90496032c383871b0e3a06cc24885f8819712141da80cb0dcd03660348919053d032e23d8479069a051406586cd0e1a0e8c1ff865c819711ec23e81b3054e17cc1d186d2807b008c01e405f8dae05d436e4045869a1c0200bc2e70e1d000e02f8003019611ec23e80170d7a184c066807d014a1a9a00bc0db0196121423d8479002e036448688c9008a0ad42f886f681b3032c46482ca808b000c3554017802e011406c847b08fa032c16c40d980061b0a022c6e5002f016c06d8003019611ec23e817901b200cc022890d0732129c00b4045800605e406c803301b61a6c02240d980b6000c0db80cb0d9e239416f80d907fe1c42022c05b019611ec23c847d002e0334006815b11de093200bc067058e016c00181b708f611e423e86bf0d8e225436081590e32055c35a869302ba013c00b88eb008905e602d80db019611ec23e8179019a0034099847d00b611e423d80cb019a00340ad82f105be093600181b7049a1b5a178c47d00b611e423d80cb019a00340ad839904ce019c163800305e105e61338067058e000c0db86c702f20b2c48686c105be0bc2253c8f101990b2e00186b681b7000c06580db11921af206dc2cb01b61c3a178c033094d0b2e00180cb00ce232436140db80060b9c01982e5058e036c0ba80cb08f611f416582f10bda1b0c46380cd0d6201f405286a885e3000c065847b08fa1afc16cc0cd001a242a165c0db02ea0b9437086e500060b9c01982c70bd9036e00180cb01b6243446486b881b7060406d40d98006032c23d847908fa1afc06c86ee81b7000c065847b08f211f435b86d701b3238c066403381b2036c35988c70d89000e0198002854b183c2f3424d91e61ba20a2c145049a1bcc1528709042e0a9e23d847708fa06cc24885f6854b1c84126c2e50e25085e23d847908fa1c5437a8723112a06cc488871a82ef11ec23e85ea820b035406b870a800705cc001805f819611dc0bf86f080071b9400186dc800b151427c400380060b1c16582cf05921c3c46040038006032c23d8477000a0e5a00ac17b00b9001606a800305c60b9c34d804f0976150c27e82f10dc1000e02f800500061b72002c47b08f20b3416485b08007001402f801501961c3c34d821701aa013c23c847b112a12f42a284f9002a11dc23e800302ee06cc2fb8105054e0932082c0cb020a0a943814177897a151427c8015019605dc4764003897a151426280d5002a000a152c0750439085e23d847708fa1c5438b84910bee06cc377817782f611e423e8157028f065402e400580be005423d847900b60b1c002870b0e0a035c44a82e50e0e) (ReplayFast.packedGroup 6 0xb640a088bf073e22fc007800b012e050445083a10b66231c16a842e8ab70df42ad48c786160f7c2d585bd06aa22c422a415987de0562450c14106ca04e421681ad074222842de48bf8b2e1cee2e085bb07de22fa22ec2b5001e002c04b822f045a112c35b844905aa10bc1fc845d08be00e438a46018c020e842ff44bb869212ec39d48c386fa16b2460c00b025522fe2d685c106aa1ede45884568f6b0d7c272c433091d06e60dc84e5034118863508406886b0fcc1e24407877a107420340c5818a0dcc190843506e611ec3d14327864e18822abc55709dd1ebe1fa823f052d12463d787b709221ed23d3c0c101f11a862538526880b037402e43a5874216ca062c16506e611ec1d287a706e611ec14e82c504660314311810f0282058c24786a10a161b9420a83bb080a149c25287c1823e1a9a1cfc471073e18b238ac7150e750316004800702b6015c06247a7889a1e8e0b1848e8d6f11441af462380fa025a307c3270652188a1d2c2ab032a0524060805c874311c41cfc4150776183a185c32507420e7c1d286b706161e9a1d0c7a310960e843f347a386161f041d087a2915701c401d48a187d2204a442c44511091c4e136871286230dac18846c780c6010a35ac17f0d690d4e1b4835285930dd4363421b8592086a432c0e910c91a9e20a86a6844b03bc11244a983a212a21adc0e906b5102e20588a09133088415348978642111c448421f85c6087a449c43d01a9222e0068007025522160e481cb03a6228243dc57108b11cee37a876e8e2b1bd439d86f501561d32265c2670e4512f626584bc8967132c3c784b30f21132e38a84ca90d30be4190404180c60b3c020421b84360a82067c0df019d219616f835d0725213e08d811f0ad1209e45e81348fd7223407c47e980e60a4a3e4c03b07220154005824e8f670dac17a830e8f63227c1a3479b824e0b623c1c30308911da61bb83b68e471c8c139827910ad1c8e41f827f10851c861b982c28e3f0ddc07d471d87aa1c6e22182a68e27099438947198e561ec413387b28e2f1c5c3b48277104d1c5e135825d0ecd1c56135826704da2172347c68f08ad08762288322808b011410e44cb899609f413f8858899721541408856827f136c265813e8e27097c3bc43cb87720f2a2a6c3d30a991c46130884c8e1f135c0d3470d84c220aa385c2b1053d1c2624e842e8e0f105c4834705823e0682381c6fd0ed11c06228828a8dfb099c13988268df710b445946f98d8a068237bc0a30e751bd637a80a9015e1e6a37ac7a1014a1f222adc1df092e0804251855a85270a4c01d406b83a6072200ec01d00d50a3e011828e8de70b9412746f180da0132377c22f089101ae03580388ddb03dc1da46eb87b21ba623384008dcf153c43c46e5811a1652371c47d03a2123a370c33f095d1b7e1dd83ca8d2b038434a46dd86d20df41a746d78a2e104c20046d38eb2201c13088088da30e3c1b246cf847e0f52366c1a30942150422c46c988360d8a363c33b058d1b1621884da8d870dbc24746c1824221aa35fc44d091d1af629b86bb89ae0682195c3bb07990c4619582f50621141e0d184a10a0d12ae25585408a8f11bc20b841d0a8d1ae608a811708911ade35b839f074a1faa35bc84f07461fa235ac07501c20172359c07501c60172358c2e504a91abe0bd81610d5704240a946a990d2115a353c3bb07a1073e0d581ce8d3b00ac04a469982fe07ca34bc17f03311a560c2805c8d270394041809c8d23039c0e1818503e507860f084590d1f219424b468d87720f32208c4110a2d02661f784548127026400380928d17110c1ea468985f20b1a343c4a50a4d1a16191843907890ea61be836907511a0e1b882f9063919fe17c82a68cfb11e4247467b87ea0f5233cc2f9048a0a9a309c24305a1183e1ec84670809134620984d08c13091416c45fd877e0a7a2fdc37305620bc22fcc3c3002517de20d842e86a70df41a945f587860f040094147831e051a2f9c1d3091d0d561b583548be3109c02e41bb8376123a2f6c14d073117ae1df83c48bd3241c22a45e7829a03522f2c41f06c516c619f88aa8ae314e429345578a7211621aac2f506a9154e00381268aa30dcc18b421f843e0a0c127454f856a0884081454d805604aa1adc35b10c10a4603980230521152e224810d00260f040964089818a032404482f082fb0f1c0be4549804a02641bc844f0a85151603a80f8845308ac11484488a87084c247453b884a0d82299c17f00ea08340cc4531804a224a297c06f118914b6006808e8a53083c2474523800e00da290c3bf07a9147e20f82a48a3b0da41eb451b8302066228ac05701f1144e0b688668a1f03bc0f944f781de13da27ec42100b913ee111824889f30b8c12b44f7831a21ea27ac2e304a913ce10f82e3049d13c6008812a89d3068426b84ed0401138e225848e899b13340f944dd843e095a269c379091d133e172821f049d13360c6836082df009c036816f0099089624e818d03f5088e11282230891131616782ee898301ec04e44bf80ce1a52258c46f096112f61ef8782897717f430444b384fa222a254c47d1131101e2388406880b11c4202440388e2100a200c47108010d4e2398352869f11cc1a7449388de124a0dac47503690d56239835486a311cc1a841b988ea06e224ac46f0929))) (q (q (ReplayFast.packedGroup 6 0x183e1b9812b061a01061d983b5064a03c40204575877610541ef845b0a6e1464307430d8aea0c34194859e861b1054238887306da159c09084590a6e146426b86a7061a069a2bac4710b6615a41b685748c1f213c1e644d18776105435383cd04660f7c162842f007e106c20084d102bd12860d384a1081a024c34f45f381ea064226cc41509b1163622586e28aeb105c203455b88a20d8215dc471079e0f5c20d88a506c2114415d85ce8a1b0f8448444bb88361b5a258c6e909b512a61eb84a507a30ee41e844698b720ca422a43ff880e16e215dc12103410aa611686ee849b0f64233818e845f0fcc21741fb83a2138a0eec3290c9d052e008800b029506d602d80550331063e1de841d0801052e11782210f3504ae2c7819300060db41b381d3032a167c1da84410f4e0c82092c41d079d039618080c30641037621e84a881070f8422b400383a6000c28681930256063c1bb82bb056e05c408c812501ca0764041805901ba03ac15a800f045e025c1ea83f307ea06b412681b48107000c0e9850d032604ac0c78377056e0aec0b8812501ca048c08c8195028e052c07f82a9085e004c1f983f5033a09340e68623010607640d681b589d212ea072c0d5038e11140ce81dd0c460f5406383f307ea03940d68343049a1c520c7c55b0255052e17081468257000c286819303a6052c15d8171031e222c1ff812b03f6016407382b511362302095c0d5038e066c0da812a87ff074c1aa81f1028e031c29d843d11210d56449835e8297000c286819303a6052c1da823501ba10dc0e681b701f1037606e80e1038d052e0a581d300060d5407383fe86ab074c1aa80d48297074c001814b07ff22441aac4370469052e23e81d309c6000c2868193016e031c007819d056a03541cf81d906aa165c315814b082a16520a5c59b029612c21aac29d0e7611c41ff88750402105427685ab08da0d521ffc4710afa10541ff846906aa15ea2adc44d0469155e23883bb082a22241e6450d8006074c1558373112e140e0608146879f11c41dd84150dd506de02881b687430de4227823588fa17ca0fcc013011e22620f9c05903f5059e0b382c483bb037407f81b7818e015400782b4836b001c00580c700b20ad20d9c2a700fa023a0adc379047a056c03e82a6830711ec0aec379089e17ca0adc379047a023c15340c58116068a035c08d034501060c184588067003c0058094800703140358141053a000c01983a10b2a000c0208033053a05041d085ab05ea16fc23883bd0c4100ce2cb8003008216b40a080330b7617042e1857507c2064c2bf81dd08ae22bc0da403385ea11cc01983df07f216342dd811f046a0ee446683ce806700cc217404180660d940c2815b00220ad402c819303e500ce17081870a05000e0bd850d07ea155c226810f02ba056c004800d0022045c0848097056a0b6402a805905c20adc15c803902c6064c24781f903ea092c001869b036606dc019801900811436286815b00b60ad4117822107a9155e2ab815b030a061c1b2455788ee113408b810905b20adc3d1450d822e04241e2450382b6004415a445d86521172275c0e50106031a203c32910e50e9635e845a864f19dc333846f061721bc25e42d58a4e22940d3424189aa06820a5c37d0c5101ae0628141053a064c16a805905c2052c1bb82b7085e05841ef8241064e0e9416c83f5088a01ac20385b90ca60c2c22b44078b4e101c248c60f0c620ccc30a44078b4a1154185c5370a4a101a035c30b03b201ac063807d0362142c24885c2874b0e941d08595074216cc2df85ab096616f21d2c597074a16d2272c70f0a6d0e962e185ad05ea1b741d2850c897b0bd436e44b385ea1edc36e4327828214ec1b2843903b20b64193857f040213bc1d2c53908ae1702120c29d07f20fcc09c824102820c9e1d085a08483165c1a285b5064e20642c682350ca9052e17082a900b201540c9814b01f20ed20a5c165058a11f40e984e30326050414e814b0b461afc120430f897a12ca120c233061e0e842ca85b3033a090403581d90b7a0ca42ab8200848302dc12083290cad09062d582f504820d52187c57d0b02056620a83bb02b10906281830e82970594162814b0026091c120847d03a6138c1fd842e873f139429d430b8b8619442e088c30d1d0b56062819302820a7415a800f001608bc110809705aa05940ca8161028e153c16c88a909120e7c31a81d903e21a5427583a50742156c2df85b30b560c2c2de44eb8afe170c10084ef09d614e44318495092e106c21783df08ae1ed4336463582820a74035843d035a0d7c31a8649074918d62bf85c30b6a18fc08f85ad06fa1fea1cfc2b5044208bc0b082d9032a08b445082b50016088444a88b1073e18da2adc63d0c6a156c323439f82820a741cf8649874216cc31fc5ab0ab616fa31bc57f0fc218fc324855b0c6d1f862da87e101e2080c27788a50342047c2dd47e18b1a1f84331855b0ce91f8611a811f0ffe1f841d187fc91630fe401b82969143114445048a9856a08840b282c4914311f422481c106bd1ed61be86668c0311f40f887b486170c2c22ec2f508b222c436e43a5874a1804238857b0b0615f417a83bb11521b721cfc3a10af90b5606282b5001e0884117819308fa0a7405b81c50386031c02880e501ba05940b0854f08ba) (ReplayFast.packedGroup 6 0x105c2e7439b88ba077401f8895053a127c240839b06d2063c293853908ae11641ef83e7064a101c30b439b890218cc0ff818f073621ea24fc47103ba0a74001849f0b95117623881dd007e225431d864306d2000c2e8841707b614dc25e8457047e0f9c30c409983ba0a7426c845d0a1a1814301837707660c9404c450d83ba166426c8377008113660ee803f08ba18c42c884d90a130da42c944d9882a11c428644bd87ae14e44398457064a0ccc1ef82950c3112ce20a86a90dbd11760ee862c873f13641844099882a02640c741ff831e232c0ff41dd83ba168a196c41907b507760ee832d061700fc193830a865b00fc19681dd06ee0c9c2bf432d83ba00fc196839f079b0c9c184439f889a1b8c1b3803f00060c2a196c03f03ba0c9c18581b5053a06dc20d858d079e0cb20dbc2b5044200441b2836103de07c421e815500ba06dc448806f091a0b12193c47d03a60f341cf8601028d0c2e0e881e906ca0d5417084270ae20ad20eec03f09660c9c0ee803f06161174001846888bb00fc0ee829d08ba170c237830b0b6a16b42b585bb097a10644374327864e00fc259c51b08bb00fc0ee85ad06d6000a193c1dd007e0a742c4832702960ad4170842f0b6a16b42e185c107be12ca203c23f05290c9e185829d0a12101c22e85e10ce619b420c832688bb1174328440788de0c2c2ec86630cce101c32e45098cea0c2c33485e30cee19bc23984078832101a193c45d064d0c2e1b5836d0cb907760ee803f0a1211a4185851b841a152a234c14b056a0b84117430b853a0c2c23485650a3610ba2b2c84f0c4511a62c2846907be17dc1e7430b88e216cc2df85ab0ad20db4185450983ba13be2258235079b0d9c00141dd807e07741e6844d09b2052c15a81b506ee1b8a26cc44d094f0ddc11a43cd807e07741e68377076a0ecc268832505c210bc253836b0b5e0f7c07884550a82128c101820d0af5129e1ef84a70ada15d42de44a787be03c422a85410946080c106855d0aea15f2234c5bf0aea15ba1e6c1dd007e0a741bb83b5076603c419283cd0836000c240836b0b5616bc1dd84010133026429343cd864a00fc0c9842f07be000c240836b08d2199430683bb023e080c1e684a509dd11a622a85370a82146425182030c160c1e1dd811f0799077601f829d03ba11342c4814b056a0b8418486e3085e0d9c1ef830708d20ffc2b6446988d211741ff856688d30ffc2b2430788e215bc2e2870708d107fe20e849283bb162401f829d0b520c1c1b5847103ba15e420a84e70a1212f42db41dd85ea0dac238845d03ba10541dd886c83bb176c20b81dd03fd0c1e183848106da197c2ea865b02420eec47e43078b5e11c42dc8415077613641eb81ff060e129a2dcc5d70cb6105c19481fe8b5317142c284710b7e1054286458d86d60db42d44589807e1624001836b0b5116261b680028b0b0dac1b686608b070234366457180220552106c1d106ee15c437183b500b6016421b820d114e0354063800d02a915fe1da81b509a30ad4268854e8af311c433585df0cca0c2e20b830a8a9706d42a545758242155a26cc47109b115c615a800b06ee153c376804c8a970ddc15a854f09a20ed228dc915126d145e170842e89a3002c37844b186ee0eca184c14b025706d415a403f82560dcc01f80e508360c243178561082e0a741de84010a4e2294250c11b0341119e2ca841707760484200868709a10f662e685cf082a0eec041857108010c2601f812b0b460dcc072841b053a158c20b83bd08e20c22196c4710ad2105c1de83098802149c23388a5094e0f6418481a282bf12c40d140e588fa0d941b0843b086606ec190403f86e60394095803f0a2e11340af86e30b0a166c2b085970af2105c1968599094201042c9432d85560cb2250c29d0666128228bc03f06e604ac14e859b0ac2165c2ca84a9882e048425483bb0c1d12ee17483c5048e17e2092c1250b9912a61dd84d1097610ba186c6c5034d07fe2378872807f04ac01f837301ca057c22686e303fe0c321ffc46f093d0c3601f82ab061a0cb6492822e861b04ac01f837301ca057c14e830d07fe12041b685890b6e16d419684a188b214dc292818e87ff12841ff832d06521622250c46f053a17042b6849f882e09321ffc46f10e6158c20b85a2861b15bc2dc85c50b860db4238841707fd07fe1d983b500ea07fa0afc37308fa057a0ffc3470a3608ba0fdc32d0c39057e11f83f507aa1114226823f07ea0b141ea82e9088610e4013854a807f0dcc155812b08fa0c3401f83b503fe057c2068121093e17040fd857e893f106414e84d10a2e104c2f9818f0b0507fe0ff83b5086301d428a8198881b11f42b681fb0ab9057e2be858d0b7900fe1b9812b086216ec2da85c30ad60db42378121083212a42068233093e0b1401f815e886304ac2508373053a15d4090808d034e10c426d462387761054307c3df079a145c209818e8aeb15bc2b3836d024912862d9856906da105c42781290dca1282186c37302560c342ba83b3064a15ac31185ba8aeb16ec2da85c30ad60db4194846f083221ca186c373055604ac307830d07660ed419286290776105414e86350242134428b84130802106c2ba842e8c6b17cc2ae4629876a17cc2be430d82560c32311c1210c431af422c40998a720262218c43109a1)) (q (ReplayFast.packedGroup 6 0xe0419044e5831604da270c02f0259055e1bc82c482a7055c0a98117053d1366103848e89a30efc1cc44bd883e0e62256c37110d112a614682a6893f107c2fe449783a6179a24ac71b05b10e6e1bb839a862710541894491882a1b7a240c3710d11008601088b888170dbc205446b86ee0ed20c6c45106c2063435b4469870e0ed2233c0f703d911761bb842b88ee123a213c4250be11066213836488270e1429d440d83021aca0f6c1ed03d60172205c3810769101e1be849684770f0411d83d488070f0c09183c488031bd43a686f70e550bee11d82fb054d0ffe07781c8820301d408043ed82f606041cc439180460e421f3c02f07a90f8602b88d287b7052c15a43d980361b1a093c4450216049a1ebc00d0aa50f3e1e787a50e6602a43ce43cf879a1cfc05787ca879b028c0528750817302e400b419b888e11140cd43338666193209ec11b02790eee2708016810300b404a407f80fe0204224439d81d20e52118c39d10f1066e118819a873f06ac145439d85be153a002c00509fd0e6e1a083b683df07bc213836286670bd4318432b883210542f042ed8a020bb210ec34504390c9e0d5870086270eec2014311823e0c42090c12106231be4195430d91660b9c35b430b85be0e3a184c0cb052d0bce0128094824f0f54017812682b311f40ac418780b6061c36842d5810a027a126c34508d5083604685070621063e0f4818e8407109421741ff8212069a0fdc3310b0507e621e836283cf144422c41df833603520ddc4910c5607ec32941b785be0b842ad41b38392066e0cd819d0025063e0e4843d031d037606e812a834f05ec0aa418f83d2229c0e3818706c5057e02d838e82b303542058448825707a41af410d88760c4c1914099821a049a001c0030b45020e362868c808316ec20c856a8007000c020844f06f2026415a8011001e002c11681f880830104001844f05f20dc4190808308a206da04cc6e3046a06d2041c00306e2010417c8321089e08d404181dd01310496492842e8133000c02082f906e20c8422780830b4208d4229829d0b4e08340ef84a90819020e1b882f907e609141748099036501060018041024a0564041412580060494020815f074205640c782fb0255063e0c1841508e20f5c252818f04661f020c7c379054e14bc162418580de01320afc0030742057a0c1c5b706d216ba0afc00302b2049402083090cad056e44881c9030a0552092c003024a056622783790dc504960ac80030082020c1bc8471089e08d418481dd0b5616cc1b483bd10da21cc1798325095e079a041c379089e08d404140e584f609d4134883e81070de42bf40418006113c1b886e300060be41b883210556056c020850301060dc4238829d0ada105c1de84e70826063c20081bb0b89020e17c837106420aac281858105f20dc412282a701160a7404183bd09020494072841b02bd049624085c5034e07fc276839d0405020e1b8824505f20a9c041848101160a742ee811b05aa0ef420081bb0249056e020800305f20dc4190829d03060aac2818371048a0be4153808b058e0c942408321089e056c0db8871034f135c29281a7031e046c2b741bb883603920c1c04108e2060c00182f906e20914163832510e5060e20b81830ac506de23e81bb06bd056e21c860908b204642724083876a23ec081404180060be41b88183008216f42b6812101060dc417c832101820c2c17c83710642056c1a44083858e1a0c119808b061901060c1800305f20dc4190824d0902056c020857d0aba15dc1dd812107da21aa020c183049a120400182f906e20c840ad8041036e14dc04141b786e20be428c84d7036e04842af83ed064e1b7a020c371066601042d9433385f20dc4190815b0b160ccc45d8537109e1aea0dbc37105f206da193c233018a0a9a186c30d0d4d06de28c84d70d4e06dc0d3430b8a8a0ed2126c1830006077417c83710642056c23883d70a72020c0f3c58b10e60c9419983b30b65077620a84170ad1056e11e815b054e009416241b78466022c15341838306000a092c18f0ce102661b882f9005e00fe01582a6800707742cb803f00060c9c23483270006077401f81b70616074423e84e306ce0a740f3842f07be02641268417024906de193800303ba00fc2a5839f053a06dc20d839b0d6e076423883cf0bfe173420b887487370f3c32385ff0b9a077c2a341b7836a06dc2cd829d0a960e7c1ff8124864f13bc001424d88e2093404c420d883a063c46584948133191c2ba85d08007077401f829d00060c2c106844d0dc6064c1bb814b056a0b8421783df064e243c31c864b0b9e026432043278236172a183c3d7114a068204cc4170131083600181dd0c6200fc185820d03cf0b8415a800f0856074402b81e7030e031c0e3420d807e064c10681dd085e0f7c1cf847108ae14dc28c8307082e0f6a183c5cd05771054183409986fa07fa001c1dd007e000c04c8603079a07741de85ff082a0f8419386c10b8d0266001803f079a000c0ee803f064e0aec1bb83b509a20b841b281d9013213a432281210b9d0aee14e839b0c721914320841506d20aea1cdc29d0132106c1ec839b08cd0e7e284859087370d9c1e7859481330d940db81d905c210bc1ef84ad08ad000e01f8099073e00fc0ee8099053a0e6c31c864b0c820da41be800303fe) (ReplayFast.packedGroup 6 0x107c2f2812f087a10e421581c882bb11dc0ae4385870a13da204c05500b203e2185c19f09f905661ad80c7033a056206ec38101b9053620f85ed029a111421c851f039a0c2c1b04321883e0e042198409025e10ec25e869106410906044831a81a3047c1dc80d1048113de1c3814680db0ddc25883b7046201b437880290016220a1e1c853108e0d343ed40bd889a0f0c21d80bc87870ac41df831f02a2139c27b889d037e091c11c83c289ef139c06185fb0562070c0be82a509ee011c39042ff86e608d205ec3bf116a02f444e41bd883e1c2a05ec0bd048e05440de82fe88130dbc1c0844308720bc420484328b070dc433c4581877e12f2219c38106c110ae185829e81bb04ac21981d101ba030c060842a8aff0dc433f44cb87d60f9431341eb83d61e3c388885683d7132c0f587848ab30e9c47a86b6895709141bc871c83b7076c0d484ab0ab10c0e1b78375060515ee14288868abb097c2ae457990a2216412d885c8aef074c06a43018c0e0a9a17fc47b08920c0417f801281031a7404082d889a7113c269457583d2074406a457186c610341af456d86ee159e161856580de00a22b0c14d09a100a601482c286570cac2ef84170ce5020e08f870507ca020a17ec2fd011d140e28184430c1103ce2c080f30b6d157e20f83608927123424940c981d203222acc3e908ad154e07084cc84d302ac39241eb84ca09a20c3c057030d048620b8120830f07ac0c343cd814e0f320c7c1d1031d0c2e1ae830a897f00ac45c42d385a60e8c10d8005097d153e1ae88828a431c0c4194189831204da1c4c6e1087616c214dc3890a750a6614d84dd0531146e1dc83dc8a2b00bc2a941a5847e19ea019c319006500b601681a485bb0c6404942378fc61f3405487588037006c11b82dd0085141e05e844309cd05f60be831e8a0308fc174422185be0882019c02d0066092227ec229049d13b6029851489d30b141b982b505811336266835e899311441fd44b78562147a1e3c3c7017910ae276842a82770de4271410d896e04343ef87f307461fc2086c10d02761d8c1d1875e896f208c3f283a31049108e21184fc89270b14161822184420ad2210c00f0016023a185c0e906150ece11e84e8854303bc1ca40bd85620c7a03ec07d018d00061668063069a02f426484c7019a12dc150800100850eae45e81308047008c01b4397877e0b62116c2df04590dae05680b3016a1e5a18bc1d3062d0bce046856085cb017c1624095812a0bcc0c983b306d502561728193072e113c04a844b03620eac28d86fe8767122402f828f05890e5e179819306d50bce225819303620e5c172844f03260ecc17983ab123e029435643b3872e0b94227819305e61b2c05783aa872f122c225819303620e5c36c42e585ca113c04942e585ca064c22581b10756065405280af0d5a21fc36543ab889606c43514145876e05141d942e5800e06540c983aa84af0b9412b43ab806e0daa1cec50105dd0e5e09c810702e10dae22581b10d010cb640987ef02761d6218bc1cd01ce0352093c1270251043609d874a807300e4191847908960434247837706e62202086c42f0842245401c83230d6610ec1ac848d076e22041ca80e909cd00e601c842f08360dec23c810d0a420c5c19e83ab09c60e5c23784930ab2185430f836b065a17240b6810286d70dac44e861a872f0d643124317821a0d6444e838c821b10bc210891506b20434074805d00de0c5c432855e862f0434074842f08420d641ce8396821b10bc119803908360dec086833d073a0d6431283250c2a124c2ac85050f66186a086c359071a141c08640398aca0e442178421122a13d418b80390aca1acc2b3857104da09943a7854f0632028c398454f89ea0c5c2b8826d04ca24542b2854f0ebd159e2b384f5062e15b413682650e7915b62b384f5062e15b413387408acf10bc210891506b203b42b3805c8ae313d418b856d04ce245409b87648adb245409b88228acf04141ce83948acb13d418b85510e2609a442682610f1d09a6133825b0efd00e618780730072008c2b2826904be099442445658aca213412e885c8acb096c13188508abf1c841c94317862e245409b881e862f154418b455d84e221522a8c07300750c5e48a8359061e15443c082710eea0c5c1c6833d0a9e1d7218bc317073b0e0c43e806f056221e218bc359085e10842ae839d021b0ac418b810d068915761d58373071915462178421122a1acc13f87ed0e46154418c80af0f79154648a85508aa7092400884e08aa3206c2a7c1070bd604c400480110491090e121868b0591152e13f82790f71151e1ef826d0e45069618c8248827f04fc0d2450982c612f20cfc011001e067a24ac379048a1252188c41506210fbe1f785088787004c06181b282470f0c091860889e300bc27882488a37113c28d85258662163a28dc44b089e144604685988a1b10342174359883e10ba09ec905027907160e2835b02b108b611683590569142608f890e8a0f0c541a2450386f20914163440d85ce10321ffc0e907fd13be1be849289db0dbc06344c38172088400b40d381a601a426144e986f20b4225cc7c304ce1efa207c34b018d0e9e07680a085bb103c25c4085904e04dc04280570139025600f8094844f0b74113825685b70b6c16783a689cf0ac42a8432186de)))) (q (q (q (ReplayFast.packedGroup 6 0x96000801b0fc600143d688fb004a1d6400c82b9006e037c067809103ba03ea01bc0010eb202b4143816b065900c60128143057d00163ac8019100e09cc033801b0fc602943e6891f0d26003c3e984f9044e095c408880b102a0d3410d800509890066000801b0fc60ae436c86db00321eb4059880f0506221a00cc8fb057a1fac06f82dd0159000600c80010f9a01944038759015a029416e87ac8033019440382b900450006018800108ae006c3f189210f5a00643ca403180361f8c06f809d000e00da00cc0310032010a000c01b0fc624843d687950d261f4c06f809d00ee0194403800105060a14031880e800313cc12888110002202a031c0b30eb1010e031839d0085019615c806504b209cc01d875880cb1e5400d87e30062018c17784ff096a0f62018c2cf059a2054206881080370ae400d875900621f3405188df0f5900de15c80368063006c3ac82b900621eb4058880f0a460a3c40389231022019412c8289101a0b5c03483a305da017c3ca4065857200ea018c01b0eb20ae446f401b81e200c405782370f5a01ec1b688110036027434980590fa61374113880710160d34169880c803700c407880b5101e02bc3d6823700f601944048093060a0c6440386d30432023c012801b0f290bb617683d886db1f8c1b68758857301cc3ac80750fc6014415c436d846e02bc49387ac857308dc05784c10f590ab6228855b0a1e0d8a0b3c58f06da167a087c48d0462164424940db855a0b0a022c43f01b6070c1ea823f072211ec23c80450a2e0ad206dc4850572036c1e9816681b711f423c82b9021e10fc16c829101b50ae621f8487079e05c416c82b9052201121e7c48507a605ac162417d818605f2140c6e507de144213ac28104e90e36004852c86970d2c1c64207891a081c1da402f805e0b021e6c11f0236177a1c9c72110f20e4a09ec13d0941049e0eb812703950c2e3b58771069a1d0a14bc589052d093e185824e8267113443340a1813e0284003813286d7038407186b684d30f3c1b58269079a02c439b426986d609a439342298452166213ec27d014e02cc3a044cb800e132a25cc17f116512be0c484e5116512a627a86b106c10c76254831c85af202416b881080430fd4226823f078206940e183d7088610fc21c85f500421612096c3bf0e1500fe09684e1007d09061bf82ab048111061bc82be82a70ab40a9401d803a0b1217ec4af05fa0eca194c07508090b2619486508553004446041dd83aa1104164402983ba0ddc0cb8029055606420dfc3e50a35068e1bb81a281af06fc06b40bd88f202f20cfc3ff072902060cf82a880ff01fc04043b7851a0eda20ec1d103d210ca1b3c0f506cd0e0e08d890e83d707ac14b858685cb0a3c1724337911e0d82172c48d05c90c5e18b80c685670cdc2cf41238b06048a089c1350272044c25e418b87ea0e0a098c1310a56062a137c0e106bd098e111878282fb004c159817c84bb12e439a423d82b6039c03e4157847a055a073c05702aa0354073889083e7016c0f940e584de039412e884d04c6210a137c5790aba2124132884084bb09bc12e8856861f11ec3614281899e0c3a13ec7c509d21e4213dc34d0f1109d613e841d050209d413d877889fb094437985fc84fb107413e827704de1e3a13ec77f04fa2132265c00f0491107620e84cb04e209cc3c844cb8f1609e442e445788ae1d621bac375111902b640780ad0f990aee38b82ba89671d7412e875a8923207440c825b1041115e404826710191076428884904fe1dea1b3c0f7084d0cc63fb82670ff10c963b0881904c22072180c05300ae03ea0f5c54703d5090e121830104fe09c43b343018ee609cc41842d18a420b44386876c85f713d4358855a85770aec41642d18dfa096c3b342bb8ede098441a424390761db413c882a8247048c24a41a3870a0ed2091c24506f20bec16280270602048c0268055056a227a0c5c18b06c506861de841d07b9031627e887c80d7168c0358525034201ac19c8325018a068c2c340c587d20dd422b853709ae16842598233018a0b420d1c3f50485068603583370662164c03583e908ae14dc26b81a106f20cdc19c861d064a031430941a1866e115c29b84d70a3211c4192864f0346022c1b3406b80d60fa422a853709ae06840d18119023e022c28584950b7501ae15d83e900d508e6441800280d7115429b84d7047201ac2c7423989ae068411c81a287830fd428042bb8576168204ac095091d0aee1f484550a6e146415d42398232022c24a41dd86de07720e2c3e90995070e1e0823881af070c0e2400181ae00021b3c41509222424119836705a113a605287d081db154c1af40eb81da03ac1af4329865218ba18dc00306350e0e1018501047e13a40d241dd81ea0e0a020c1dd008111be23784710b85056607481588a8f151c389877504e21e020afc05702bd166e12282e88b33095c27c8360847308e41ea44e9878205ac2744597848a0f522c8c409076916361df81a48b170dbc1c145138a860ed21c1c383076909b613682650e610eee226842f06ee0eec17081250bd605a433e43bb832621e41dd85128b13095c21745858f5e009c11382c089770ba411c84ba82a7054c152439380a201541c9451f82da124a27ec06f0461079e1b4837d03cd04ee107813a89ef107c1c2855a8867) (ReplayFast.packedGroup 6 0x1a8c352848e806b042c08483171135007e01a806300a600e410a803500b6007c1d98193109e02842c7808d0075007e049801f05f9016e01c803500e2085403a838900b501d61cd83a70b3e0fe4086407189ca22da031c3f7011e0c8a02dc039012608541344053832604a201dc79f0f5602ac3cc40358b0e0fac01a807500b60e4401d87c90142014c0388137092202c405387c680b7022c01c844b00c6021409a8137001a004402d809f017209a413e82110602117c413830309c502163b080b1014e1d2c0bc873880eb161c01a83eb007201d42a880850842094c1c68135071a024c2c380bd0eca1d842a683350ea6140c46e4085806a0fac22581f50e6a117c3948137010a0c0413440758b0e00d41f5813f0232047c08d85a10ac6154403a8503012501d639981f5065e01d42c740bd864a12cc13b826b102d02d635a8570816707542768409065202cc35984ac816707540b6810f01f900961fa8024815b02b4057c3ef0b4102b600282b2814b06bc01c40a386b20a340fb409d870e09bc234409b884e01740bf8362812f060425c4095885a22cc0bf82ac8123070c154408f88721b3a03dc3bf0b2d01de1f9859b0956064c1eb88ce80eb113c1ba403787ee00da034c1590191005600a85ea80c7082c0c4874b0ec202c4055872901361ce201bc0370a0101861988754808b1f0c13987ba806f0fcc11f8024805b102c01b8381005a11441b58003099900b601b8321005900de1c08037081603d423380f70832017201bc05901ba0dbc1204029867e1692011c0030471005e0df84110795001e1f383c4800b005c003846b0ed200140d1840b00460fcc1fa87b1004f052c4414023802e0014205837708d211ac00380c4800b005c235800700460fcc002822e8047005c2358377000e11340118027061e123c21f804505b208842b34027802e008c014802700de0f044628495006d00a60b6802780460f040818245002e00da011c01708d60ddc003802302d60b0c11882df0b16000c030819103ad008e00b846b000e1134187816b0461005e2268023002e0f4c1bb810302de123c0228026802f00a4217891507620ebc011844d00c222b4289816b002e0b12030c169008a1afa014c50d0961005e46a801705c2130a011c023086a10fc1f98685076210e41d7844d0a260e7a011c917004601d4014842f07ea102427680f9086210140718063091a01840a284ad068d018e226802900ea10bc1fa803b02ee219a030c0070a3d00a62168029078a008c21c8181000e11344568545046a038c07680be8047018403a8023042605dc099406184260b6421f8132800f11341bb867d077e001c2848062800f001c1bb8479089a150c1df83ed1159001e1df844d06ee19f4003816d02d601bc16c82470099001e1df83ed089a0ddc23c80db00c201742348063033214a40034063889a0ddc33e83bf0776058c2168398800f11ac1df8103048a06943b48007068d01861bb82c3056211ac3b48103048a0efc0d28105083e08bc1a34037868e1da2014c3b1075a12c200ac6af09a1000e01b8373002a04a405e80290006159a014c373002a0184014837308f6005401b81290d7e113437180bd0aaa0aac2a7806307e6019e0838065835a0002031c1ff024e1c241504029806e005409480bd0aaa15b4014854f000500a601b801506e604a405e831b07020dfc092802787a60b140138184802b005405e8373002a11343718029018612ec1f98043835a00e60b98000805300541b9831b005a0dcc22686e3086a00a4117402d80d61692014c2251109005623d8015005a00e415780030a9e010c001822d0052209c21e81890395010e01b884f0085011e0fc81ca80870054016803906e6000c157854f00521b8c0d587ee805b0dcc1588507078e12dc18f82a502fa0304221842305e2011c1c94029891610dc448401580520744245803905620dcc0318003045a010c01b82af055611ec032806702f6069c359801507c2244c00686b9058a01cc26483950ed200b419e809d03621002033c37302ae14bc18e40658052074401b83e100720ac40318003008600dc15782ab02f60554004800d012e01741b986b302ea01bc1628249051a0274134402980720ac41b9806308f600dc271848f0052063c0d6884f0da900a623d84d306e600e4158803700c6123c21b815b029e000c1558043055e0194014843702b6002403381850589019e12488ad076d019621b819e80c70d740014043806e00e415881a7022e0454001822d008611ec217849d093207242458448808700e415882ab024900e6390803706e6159201bc1d306e611ec04a403184e21cb2012c0cb0cf60c241158296802b06d41f0801480370b2432c401988720e7a003c3f3045e00e4380800585ce0492000c80d0002001402f8758800b001c00d87e305721c7c000801b0fc61b6c06f80050f9a03f405285490f59001e15c801b0fc60064002800701f10016000805f000a006c3f180df0f9a1d6422b80ad014a1eb4049833b0b0d001e00c800100361f8c15c86d90db603d40128759006223ec37887ad000e029404e87cc80631b6c36c82b900361f8c00c80f50fd500963f588e88033000402f801b0fc60ae407d80df0f9a03f40008759014a1eb40c988fa800b000402f80010eb2006400287ad004a14c405682510061)) (q (ReplayFast.packedGroup 6 0x1da016c085005a01ac01381c506220002016c0ad014e0ef420b84a10106136c26a800108ca137c01081a907be076436483dc800b01c401880a708ee02641bb802f005a00140568413013a124c037809a800b00bc0188085000a0004035858707c60482034c06906c501c601784770132068c1c280d700e200d6056835e805f00d420f800500d610bc2648031005d00d601880ad005f104c04f4013874201d2003c1d3000e000c44582a9006a008c009804b005d01d6058819300e9035e07080d7032602c408040d781c2064c34c4001800216f205fc001017d01d6000807480b7000402d4029800200a2069c0010799034600083328193000419540af8002060a053c0010ba5021600085c0804b0be42ce4001815e009400040818afe1672036c2f10b3901862c386f301c9014e12c8463064e1144254846308ee083c2a8807b062a07aa024c209061900de4178829069a1f52018c019006201b423180370682161c19e8049010213d4094809300c2014c38c4031803201b419e8093006e0d042c3804902520204018821f014e1b9402983f1010900c6094809300621b9402983f1100a1d5c139880081030b94064403780da156c22883410b0e0cf40248081051e034428a803301a60e7c0d586b1006e014c03040d386ee0ed41b3855a81a311441af847701a2081c09940d188a2156c216839e810301b42ad83410b0e020423186b105a222ac235408188a20d7c3808209073d01b604088b3009200b420f806c810301242998768808b1d141a68776806301142a580310e6101160228734807700ec04040cf807608a2066c03b049d032e01d826280d300ec03440c980761172062c03b01ad030e01d84d8818300ec27d40bd807614a205cc03b1179026601d8866812300ec111407b8076123a03cc03b089101ae1c480a4809f002400583c8803b090c2c34001815e114c2c38005003a013c04883e90672116c29e84650a6e135c0b383e9000211bc2f4806b094215aa035c417034215ba027c0af08a60244057806b009e0e5c08c858706720f7c1d2404f815e00742c38005067201ac1ef84550a7e120c11980790a6e14142ce87b30b2614e404c846d0a6a218c1c180010ba2013c3664079815e01ac1df842d0e1501ae0578587067217ac08c8620803b02bc035807b00f20efc304855509fa0f4c229800506f200742c381af06920aea03dc03b015e08ec03c859b07ae01ec05c8443087e10e425f81228173165c0574079815e114c048404f86fa07841b4837d080e13bc0f383a903ca078c16d82eb01a6013c06684c700f20d4c1a883fd05ee0a8a05bc2d10b0d02d601d82348163129c01dc44b035e1224226848b0896113c04982810075029e12e826d014d00de23186b10e3100060358015006e0fbc22981ad0afa076c1f4813d000215cc2b48189026a044424b40a38852054a04fc377083e10bc04e809b016a1da4051809e815b02c40fd80ac8163006c00280b0815b006c002801b005a114405b8333015a191205bc3ef0b29006e05b83ef003602e4316401b816e0fbc01b806b0036059c21c80bd05ea02e422c85370a8211b4251841f053e0a741a7837b025e076410682010c2102e605b80b900d502f603580bd017302e405040bd80d602f42d540bf87720ef433940bd887210ec38584990bf5005620f80a10ac2028402180148173114404840b788a21692058c4510b7a1144056833308a20f9421c8311037a1962056c0d108fe020a00dc0ad08a210e421d80b9003612f40898141000206b4058841d0cae17bc08f84750372034405b84e7066502e622881bb01720fd40488020817311c422881670cae047c20a83068163064c050403783260fa401b408b86be0b9c1b1408188ee020415a407786c6019e0cb81ec806f02b422a853709ae12842b14019806e019c03b801880cf0064033801e80330fcc045801907a9022e1f98005047e091404540a78f7a1cbc13f87be8123010c20181350155001e0588043078a029c04881d30086001c1e2816103bd02c622280a70aee052421c844308fa010c0c9844d07560e7c05540a78056064c0f9802b00860492015c043016200ac22284390406029c05c835e814f074c00280a68057010c058802b040602e60f881468057010c1e28193017200ac1af40b983a6010c00383c5000a223c0598091036502ce074887c8163113417f40ab83260192053c3ff071d010e1f98193008501260168048813311cc28e408b83560932033c0050689018e19381ac804300842c38027000a096410e81bb068606bc1f5883c807b036401e82d8804f009c0508477048a134c220806303ad00ae2288066804f091400280270902022c01583f3069100ae22680270afe0be42cb82e9087200ac04c40278142009c21283db113d009e23b802706ca081426940278142009c220409988ee0262050c41f0b020efc00280a1083a029c16c86ab025a061a053c49f0142160409c8477089a0adc29480008143107c11781ad0b0204e4000407f889a01fa04fc00507f5017624682c28093114420981a3070a13dc024836b031a0172047c33d003d005620f8014811716340c540858eae201413388028093012437340758362016a038c0b308d5016e04980fd01e6016a012c3c1047e0092031c14b0045016e28887a080a71b9408e82f28077) (ReplayFast.packedGroup 5 0x21da010c00700120f7c0028001810a02bc000401181160042006c013000e001423b80e900460084006802f0032009c02d400d8046008400580e9018e0674006807d06b613ac00980070012001400d815f111e055407f80d50802123414882a68047001420f85e5087210aa010c02301d211dc01784990041008e00980190359008600988b30359004e002800b083a001c0c781e903a211dc00184d3015a01a40954001805a0002003c007000a05340054007800e1144009800a800f002c05a81d30012010c00284770006134c011836306c207c4009802f07f2001c0f8847709520e3c0db8021039a059416084cb0182013c065402183a6070401081710096066a011c42d0011008624682bd09e205c2008c005071d00260058009016a10bc212814703e200441b8838b00690046004842f084a051c0f8819508360d6401581d3032600440568053035602cc14581c7010a0504020401182ba0026002800900361144008802906910046008842f084a0122008c915085e10940ba801103a20f82008c0090936106c0108359000a006c013845101920004042843d01ce035400881410626149c25280230466034c1e84023852a0182010c0050012006c21e843b06b215ec01984810596123411e842f0022095a004c1ef0406008c1f081750012111c01880230042018c026402386b2063c09581970165002623b80cf03de0d6400481a70aea06640398913004211dc0f5809100460f2403c805d0075014e1b0835f03e2109a004c1ef026e0084004812b0a760d7c0f8817503560136094832c80131c241b1804d0022002406a80c5036501360f783590022008c24681d112260b0a024c29904ea161a01dc47700f600ec4488357005d01062ce8473000202fc06886a1062500ee0f88057114e03a41aa403388760b1c00d402f818e2184043806a805b034c2ab40178b0e00642318293005e0b42005c02d08a2005c145800b012a00b200bc1ab001700b4228801f001616c42c3801700a60a2a00bc02d0016156400b80670df500be01982910801005e00f846308a216c417d8587003211dc02a830d05260b4418a803301861002005c02d00160fe400f80050689002e016801f08a20a2c1ac802f009200ec02f842f083612bc00c800508ee064c0cb80bd068a005c15e804d00160a5a00bc093058208cc03780410dca0f9400b406f8252213c3d4405f80be0a3c160406b914601e2018c477017204c2017c02d08a20a6c04b802f085a01dc156402f805a0dcc2288477051602f40d5402d82e602ac002802d014204a4069802f003601ac0e283fb0fe900be20f855f0bca03bc0bf86990146))) (q (q (ReplayFast.packedGroup 4 0x8c269400992020b54153400780460334002c009000a004c4264005804a00140038780801300440058009002a1dd2008c0110efe005c3c2401390ae004c3c740258ef21f3c05487e6804702ec0fe80090495006e00d80ba801b00340118025005600140148746805721141a687d8804b002c00480448047008c00580090ef9008e3c680051095003601183c3001a00aa008c00d0022210a001c0250005009e094884f004d00860108037001a0c2a015c7dd10be0d3442d40298f0e0d343c64021804220da013c7f70eaa00443fc40238f2609ec3a4402190720d343eb401b842e00541254003800601b200bc25b0b0d00561328586802709842c3401184ce161a006c2730b0d002e13f8586801309c42c3400784be161a002c2790b0d000e1b8859c8003002c0018009001a11440008013000e001421683370d2d0036000801303120192000c00700120f7c002800d025e0d7c35b8001003500360068013001200442288463039d004600981ac801b00340058007000a004400a841f0bca044c2198047116610ec00d848d02a200fc06987ee8023001c00483df000a004400d84510003009c0004011801a002c004847706c62214008805101d6038c011801700420fd403f803d0801005e00b80088047002400380270042005e1fc82fb002e) (ReplayFast.packedGroup 2 0x29400f80030fd2029400280810006007c231833f011e00041a580b704a209541298059001e103c0104005814a007c19f80030842094c23180b68007029400f833f0aa2029400f833f0006118400e4003814a007c19f828b0016084424681d10012001c002805904a20b8c00180890019002e052801f067e)) (q (ReplayFast.packedGroup 1 0xc0528001012600640c9808d00dd000e2c78001814a007c19f8001110e000c1c88463003604ea001c193014a000400f833f0722221c00c80268003) (ReplayFast.packedGroup 0 0x1c81ab02e6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15739 : (runProg 6 (evenMask 217) (s15739,get4 s15739 0) p15739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4085 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h43 h64 h76 h78 h84 h88 h90 h91 h102 h104 h107 h115 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4085 u14 14) u43 43) u78 78) u107 107)
  have u67 := (R (R (R (R Z4086 u14 14) u43 43) u78 78) u107 107)
  have u5 := (R (R (R (R Z4087 u14 14) u43 43) u78 78) u107 107)
  have u69 := (R (R (R (R Z4088 u14 14) u43 43) u78 78) u107 107)
  have u12 := (R (R (R (R (R Z4742 u14 14) u43 43) u76 76) u78 78) u107 107)
  have u20 := (R (R (R (R (R Z4912 u14 14) u43 43) u78 78) u84 84) u107 107)
  have u26 := (R (R (R (R (R Z4943 u14 14) u43 43) u78 78) u90 90) u107 107)
  have u27 := (R (R (R (R (R Z4957 u14 14) u43 43) u78 78) u91 91) u107 107)
  have u51 := (R (R (R (R (R Z5024 u14 14) u43 43) u78 78) u107 107) u115 115)
  have u19 := (R u51 (R u27 (R u20 Z926 20) 27) 51)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u57 (R u51 (R u27 Z3033 27) 51) 57)
  have good : Claims4 f s15739 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z7544,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z2740,Z5613⟩,⟨(R u65 Z422 65),Z1838,(R u62 Z3191 62),(R Z5990 u28 28)⟩,⟨(R Z809 u76 76),(R u121 Z2128 121),Z3696,(R Z6560 u28 28)⟩,⟨(R u88 (R u71 Z1165 71) 88),Z2430,(R (R Z4989 u14 14) u78 78),(R Z6864 u104 104)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7623 u19 19) u104 104),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z1692 65),(R u120 Z2854 120),(R (R Z5676 u43 43) u107 107)⟩,⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R Z1893 u5 5) u38 38),(R Z3259 u128 128),(R Z6118 u19 19)⟩,⟨(R u26 Z882 26),Z2187,Z3789,(R Z6688 u104 104)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2461,(R (R (R (R Z5023 u14 14) u43 43) u78 78) u107 107),(R Z7072 u28 28)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),Z7799,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,(R u102 Z1751 102),(R u121 Z2959 121),Z5772⟩,⟨Z641,(R (R (R u102 Z1973 102) u104 104) u118 118),Z3386,Z6272⟩,⟨Z1023,Z2285,Z3864,Z6762⟩,⟨Z1484,(R u121 Z2541 121),(R (R Z5052 u14 14) u78 78),(R Z7164 u104 104)⟩⟩,⟨⟨(R u7 Z335 7),Z1822,Z3107,Z5822⟩,⟨(R u71 Z739 71),(R u71 Z2019 71),Z3574,(R Z6424 u19 19)⟩,⟨(R u88 Z1103 88),Z2344,(R (R Z4927 u14 14) u78 78),(R Z6814 u19 19)⟩,⟨(R u27 Z1566 27),(R u51 Z2668 51),Z5308,Z7403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7590 u19 19) u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u88 Z1637 88),Z2757,(R (R Z5623 u43 43) u107 107)⟩,⟨(R u65 Z431 65),Z1853,(R u126 Z3205 126),Z6004⟩,⟨(R u65 Z843 65),Z2143,Z3733,(R Z6584 u104 104)⟩,⟨(R u71 Z1172 71),Z2441,(R (R Z4995 u14 14) u78 78),Z6872⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7742 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z1700 65),Z2865,(R (R Z5753 u43 43) u107 107)⟩,⟨(R u12 Z551 12),(R u102 Z1898 102),Z3322,(R Z6152 u104 104)⟩,⟨(R (R Z912 u84 84) u90 90),Z2254,Z3806,(R Z6735 u19 19)⟩,⟨(R (R (R u27 (R (R Z1363 u19 19) u25 25) 27) u28 28) u59 59),(R Z2477 u64 64),(R (R Z5029 u14 14) u78 78),(R Z7082 u19 19)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z7808 u104 104),(R u102 Z289 102),(R u102 Z289 102)⟩,Z1762,(R u121 Z2964 121),Z5785⟩,⟨(R (R Z649 u69 69) u78 78),(R u7 Z1981 7),Z3449,(R Z6300 u19 19)⟩,⟨Z1051,(R (R Z2293 u76 76) u107 107),Z3874,Z6777⟩,⟨Z1496,(R Z2556 u115 115),(R (R Z5249 u43 43) u107 107),(R Z7192 u28 28)⟩⟩,⟨⟨(R u7 Z343 7),Z1826,(R Z3120 u128 128),Z5834⟩,⟨(R u71 Z746 71),(R Z2024 u104 104),Z3613,(R Z6448 u19 19)⟩,⟨(R u88 Z1113 88),(R u62 Z2351 62),(R (R Z4931 u14 14) u78 78),(R Z6841 u28 28)⟩,⟨Z1583,(R u51 (R u20 Z2675 20) 51),Z5517,Z7464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z7594 u19 19) u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1644,(R Z2769 u118 118),Z5632⟩,⟨(R (R Z488 u76 76) u78 78),Z1860,Z3231,Z6028⟩,⟨(R u65 Z851 65),(R Z2159 u58 58),Z3760,Z6632⟩,⟨(R u120 (R u88 Z1217 88) 120),(R Z2450 u107 107),(R (R Z5013 u14 14) u78 78),Z6879⟩⟩,⟨⟨⟨Z141,(R Z7746 u28 28),Z141,Z141⟩,Z1706,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59),(R (R Z5759 u43 43) u107 107)⟩,⟨(R u12 Z559 12),(R u102 Z1905 102),Z3341,(R Z6216 u104 104)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R u12 Z2258 12),Z3837,(R Z6743 u104 104)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z2493,(R (R Z5035 u14 14) u78 78),(R Z7130 u28 28)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7813,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1814 u67 67) u115 115),(R u121 Z3045 121),(R (R Z5798 u43 43) u107 107)⟩,⟨(R u7 Z707 7),(R u7 Z1990 7),Z3527,(R Z6332 u104 104)⟩,⟨Z1067,Z2318,Z3878,Z6789⟩,⟨(R u126 Z1530 126),(R Z2585 u58 58),Z5276,Z7288⟩⟩,⟨⟨(R u71 Z365 71),Z1830,(R u62 (R u57 Z3129 57) 62),Z5852⟩,⟨Z758,(R Z2055 u56 56),Z3619,Z6472⟩,⟨(R Z1127 u118 118),(R u126 Z2380 126),(R (R Z4971 u14 14) u78 78),(R Z6845 u28 28)⟩,⟨Z1595,(R u20 Z2682 20),(R (R Z5558 u43 43) u107 107),(R (R Z7496 u19 19) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7608 u19 19),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u1 Z1663 1),(R u62 Z2790 62),Z5671⟩,⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z1869 u104 104),Z3254,Z6068⟩,⟨Z864,Z2177,Z3776,(R Z6656 u104 104)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z2454,(R (R Z5019 u14 14) u78 78),Z7039⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z7760 u28 28) u104 104),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R u102 Z1744 102),(R u121 Z2955 121),Z5766⟩,⟨Z615,(R u102 Z1957 102),Z3380,Z6248⟩,⟨(R (R (R Z969 u67 67) u91 91) u115 115),(R u12 Z2262 12),Z3860,(R Z6751 u19 19)⟩,⟨(R (R Z1472 u25 25) u30 30),(R u57 (R u51 Z2509 51) 57),(R (R Z5041 u14 14) u78 78),(R Z7147 u104 104)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7828,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1818,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R Z5812 u43 43) u107 107)⟩,⟨(R u7 Z722 7),(R u7 Z1996 7),Z3566,(R (R Z6410 u19 19) u28 28)⟩,⟨(R Z1074 u69 69),Z2332,Z3882,(R (R Z6808 u19 19) u28 28)⟩,⟨Z1553,(R Z2611 u118 118),Z5288,(R Z7372 u104 104)⟩⟩,⟨⟨(R u1 Z392 1),Z1834,(R u126 (R u121 Z3155 121) 126),Z5956⟩,⟨(R (R Z805 u76 76) u78 78),(R u121 Z2115 121),Z3663,(R Z6536 u28 28)⟩,⟨(R u7 Z1149 7),(R u126 (R u102 Z2391 102) 126),(R (R Z4981 u14 14) u78 78),(R Z6858 u104 104)⟩,⟨Z1603,(R u120 Z2709 120),Z5571,(R (R Z7526 u28 28) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z7550,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z2741,Z5615⟩,⟨(R u65 Z424 65),Z1846,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z5992 u28 28)⟩,⟨(R (R Z810 u76 76) u78 78),(R Z2131 u107 107),Z3707,(R Z6568 u28 28)⟩,⟨(R u71 Z1167 71),Z2431,(R (R Z4990 u14 14) u78 78),Z6865⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7625 u19 19) u104 104),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z1694 65),(R u120 Z2855 120),(R (R Z5678 u43 43) u107 107)⟩,⟨(R u12 Z547 12),(R (R Z1894 u5 5) u38 38),(R Z3260 u128 128),(R Z6130 u28 28)⟩,⟨Z897,Z2188,Z3801,Z6708⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2463,(R (R (R (R Z5025 u14 14) u43 43) u78 78) u107 107),(R Z7077 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u14 14) u38 38),Z7801,(R (R (R Z269 u5 5) u14 14) u38 38),(R (R (R Z269 u5 5) u14 14) u38 38)⟩,Z1752,(R u121 Z2961 121),Z5773⟩,⟨Z644,(R (R (R u102 Z1974 102) u104 104) u118 118),Z3390,(R Z6276 u104 104)⟩,⟨Z1032,(R Z2289 u107 107),Z3866,(R Z6769 u28 28)⟩,⟨Z1487,(R u121 Z2542 121),(R (R Z5053 u14 14) u78 78),(R Z7165 u104 104)⟩⟩,⟨⟨(R u7 Z338 7),Z1823,Z3117,Z5824⟩,⟨(R u71 Z740 71),(R u71 Z2021 71),Z3579,(R Z6428 u19 19)⟩,⟨(R u88 Z1104 88),Z2345,(R (R (R (R Z4928 u14 14) u43 43) u78 78) u107 107),(R Z6815 u19 19)⟩,⟨(R u27 Z1571 27),(R u51 Z2669 51),Z5309,(R (R Z7413 u19 19) u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7591 u19 19) u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1638,Z2758,Z5626⟩,⟨Z440,Z1854,(R u126 Z3206 126),Z6008⟩,⟨(R u65 Z845 65),Z2151,Z3735,Z6592⟩,⟨(R u71 Z1174 71),Z2443,(R (R Z4996 u14 14) u78 78),(R Z6874 u104 104)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7743 u28 28) u104 104),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z1701 65),(R Z2877 u115 115),(R (R Z5754 u43 43) u107 107)⟩,⟨(R u12 Z553 12),(R u102 Z1899 102),Z3331,(R Z6184 u19 19)⟩,⟨(R (R Z914 u84 84) u90 90),(R u12 Z2255 12),Z3823,(R Z6738 u28 28)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z2481,(R (R Z5030 u14 14) u78 78),Z7091⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z7809 u104 104),(R u102 Z292 102),(R u102 Z292 102)⟩,Z1765,(R u126 (R u121 Z2992 121) 126),Z5788⟩,⟨(R (R Z650 u69 69) u78 78),(R u7 Z1984 7),Z3512,(R Z6310 u28 28)⟩,⟨Z1054,Z2295,Z3875,(R Z6780 u19 19)⟩,⟨Z1497,(R Z2581 u58 58),(R (R Z5268 u43 43) u107 107),Z7198⟩⟩,⟨⟨(R u71 Z361 71),Z1827,(R Z3123 u128 128),Z5841⟩,⟨(R u71 Z748 71),Z2048,Z3614,(R Z6456 u28 28)⟩,⟨(R u88 Z1114 88),(R u62 Z2354 62),(R (R Z4933 u14 14) u78 78),(R Z6842 u28 28)⟩,⟨Z1588,(R u51 (R u20 Z2676 20) 51),(R (R Z5551 u43 43) u107 107),Z7465⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z7595 u19 19) u28 28),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u88 Z1646 88),(R Z2770 u118 118),Z5649⟩,⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z1864,(R (R Z3232 u59 59) u64 64),Z6040⟩,⟨(R u65 Z853 65),Z2164,Z3762,(R Z6636 u104 104)⟩,⟨(R u120 (R u88 Z1223 88) 120),Z2451,(R (R Z5014 u14 14) u78 78),Z6881⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z7749 u28 28) u104 104),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,Z1712,(R u121 Z2949 121),Z5761⟩,⟨(R u12 Z561 12),Z1914,Z3372,Z6224⟩,⟨(R (R (R Z966 u67 67) u84 84) u115 115),Z2259,Z3854,Z6744⟩,⟨Z1461,(R (R Z2501 u104 104) u128 128),(R (R Z5036 u14 14) u78 78),(R (R Z7132 u28 28) u104 104)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7815,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1815 u67 67) u107 107) u115 115),Z3071,(R (R Z5800 u43 43) u107 107)⟩,⟨(R u7 Z713 7),(R u7 Z1992 7),Z3534,Z6348⟩,⟨(R Z1070 u69 69),Z2319,Z3879,(R Z6793 u19 19)⟩,⟨(R u126 Z1535 126),Z2602,(R (R Z5283 u43 43) u107 107),(R (R Z7322 u19 19) u28 28)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z1831,(R u62 (R u57 Z3130 57) 62),Z5858⟩,⟨(R u12 Z777 12),Z2083,Z3620,(R Z6476 u104 104)⟩,⟨Z1129,(R u126 (R u102 Z2382 102) 126),(R (R Z4973 u14 14) u78 78),(R Z6846 u28 28)⟩,⟨(R Z1600 u91 91),(R u120 Z2703 120),Z5559,(R Z7498 u19 19)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7613 u19 19) u104 104),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z1666 1),Z2825,(R (R Z5672 u43 43) u107 107)⟩,⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R Z1870 u104 104),Z3255,Z6080⟩,⟨(R u26 (R u20 Z875 20) 26),Z2183,Z3778,Z6664⟩,⟨(R u121 Z1279 121),Z2455,(R (R Z5020 u14 14) u78 78),(R Z7043 u28 28)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z7761 u28 28) u104 104),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,Z1746,(R u121 Z2956 121),Z5767⟩,⟨(R (R Z620 u5 5) u14 14),(R u102 Z1959 102),Z3382,(R Z6256 u28 28)⟩,⟨(R u20 Z986 20),Z2279,Z3861,(R Z6754 u28 28)⟩,⟨Z1476,(R u57 Z2512 57),(R (R Z5043 u14 14) u78 78),Z7150⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7835 u104 104),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1819,(R (R (R Z3097 u28 28) u58 58) u64 64),Z5817⟩,⟨(R u7 Z725 7),(R u7 Z1997 7),Z3568,(R (R Z6412 u19 19) u28 28)⟩,⟨(R Z1075 u69 69),Z2334,Z3886,(R Z6810 u19 19)⟩,⟨(R u27 Z1554 27),(R Z2612 u118 118),Z5292,Z7375⟩⟩,⟨⟨(R u65 Z415 65),Z1835,(R u126 (R u121 Z3156 121) 126),Z5960⟩,⟨(R (R Z806 u76 76) u78 78),(R u121 Z2117 121),Z3670,(R Z6544 u28 28)⟩,⟨(R u88 (R u71 Z1158 71) 88),Z2401,(R (R Z4983 u14 14) u78 78),Z6859⟩,⟨(R Z1604 u91 91),(R (R Z2716 u84 84) u115 115),Z5583,(R Z7528 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z7559 u104 104),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u88 Z1634 88),Z2744,Z5616⟩,⟨(R u65 Z428 65),Z1848,(R u126 Z3198 126),Z5996⟩,⟨Z811,Z2136,Z3708,Z6576⟩,⟨(R u71 Z1169 71),Z2435,(R (R Z4992 u14 14) u78 78),Z6867⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7630 u19 19),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z1695 65),(R u120 Z2859 120),(R (R Z5679 u43 43) u107 107)⟩,⟨(R u12 Z548 12),(R (R Z1895 u5 5) u38 38),(R Z3261 u128 128),(R Z6132 u28 28)⟩,⟨Z909,Z2242,Z3803,Z6731⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2472,(R (R (R (R Z5027 u14 14) u43 43) u78 78) u107 107),Z7078⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R Z7803 u104 104),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,(R u102 Z1755 102),(R u121 Z2962 121),Z5777⟩,⟨(R (R Z646 u69 69) u78 78),(R (R (R u102 Z1976 102) u104 104) u118 118),Z3443,Z6284⟩,⟨(R Z1044 u5 5),(R (R Z2290 u76 76) u107 107),Z3868,Z6771⟩,⟨Z1490,(R u121 Z2550 121),(R (R Z5056 u14 14) u78 78),Z7168⟩⟩,⟨⟨(R u7 Z339 7),Z1824,(R Z3118 u128 128),Z5826⟩,⟨(R u71 Z742 71),(R u71 Z2022 71),Z3589,(R (R Z6432 u19 19) u104 104)⟩,⟨(R u88 Z1105 88),Z2346,(R (R Z4929 u14 14) u78 78),(R Z6816 u19 19)⟩,⟨(R u27 Z1572 27),(R u51 (R u20 Z2670 20) 51),(R (R Z5512 u43 43) u107 107),(R Z7421 u19 19)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z7592 u19 19) u28 28) u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u88 Z1640 88),(R Z2766 u118 118),Z5630⟩,⟨(R u26 (R u12 Z456 12) 26),Z1858,(R u126 Z3209 126),(R Z6012 u104 104)⟩,⟨(R u65 Z847 65),Z2154,Z3737,Z6600⟩,⟨(R u71 Z1175 71),(R Z2448 u107 107),(R (R Z4998 u14 14) u78 78),(R Z6875 u104 104)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7744 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z1703 65),(R u120 (R u88 Z2911 88) 120),(R (R Z5755 u43 43) u107 107)⟩,⟨(R u12 Z555 12),(R u102 Z1900 102),Z3333,(R Z6194 u28 28)⟩,⟨(R Z915 u90 90),Z2256,Z3830,Z6740⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z2484,(R (R Z5032 u14 14) u78 78),(R (R Z7097 u19 19) u28 28)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),(R Z7810 u104 104),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R (R Z1787 u3 3) u43 43),(R u126 (R u121 Z2996 121) 126),(R (R Z5794 u43 43) u107 107)⟩,⟨(R Z651 u69 69),(R u7 Z1986 7),Z3519,Z6316⟩,⟨Z1058,Z2310,Z3876,(R Z6783 u28 28)⟩,⟨Z1498,(R Z2582 u58 58),Z5271,(R (R Z7217 u19 19) u28 28)⟩⟩,⟨⟨(R u71 Z362 71),Z1828,Z3124,Z5848⟩,⟨(R u71 Z749 71),(R Z2052 u38 38),Z3615,Z6460⟩,⟨(R u88 Z1116 88),(R u62 Z2360 62),(R (R Z4935 u14 14) u78 78),(R (R Z6843 u28 28) u104 104)⟩,⟨Z1589,Z2680,(R (R Z5552 u43 43) u107 107),(R Z7469 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7596 u19 19) u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u88 Z1649 88),(R u62 Z2777 62),(R (R Z5663 u43 43) u107 107)⟩,⟨(R (R Z490 u76 76) u90 90),(R Z1865 u104 104),(R (R Z3233 u59 59) u64 64),Z6048⟩,⟨(R u65 Z854 65),Z2173,Z3763,Z6644⟩,⟨(R u120 (R u88 Z1224 88) 120),(R Z2452 u107 107),(R (R Z5015 u14 14) u78 78),(R (R Z6961 u19 19) u28 28)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z7750 u28 28),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,Z1726,(R u121 Z2952 121),Z5762⟩,⟨(R u12 Z564 12),(R Z1923 u69 69),Z3373,Z6240⟩,⟨(R (R (R (R Z967 u67 67) u84 84) u91 91) u115 115),(R u12 Z2260 12),Z3858,Z6746⟩,⟨(R (R Z1469 u25 25) u30 30),(R (R Z2504 u104 104) u128 128),(R (R Z5038 u14 14) u78 78),(R Z7134 u28 28)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7823 u104 104),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1816 u67 67) u107 107) u115 115),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R Z5803 u43 43) u107 107)⟩,⟨(R u7 Z719 7),(R u7 Z1993 7),Z3563,(R Z6362 u28 28)⟩,⟨(R Z1072 u69 69),Z2320,Z3880,(R Z6796 u28 28)⟩,⟨(R u126 Z1541 126),(R Z2607 u118 118),Z5285,(R Z7354 u28 28)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z1832,(R u62 (R u57 Z3131 57) 62),Z5859⟩,⟨Z794,(R u57 Z2089 57),Z3641,Z6484⟩,⟨(R u7 Z1143 7),(R u126 Z2386 126),(R (R Z4975 u14 14) u78 78),Z6856⟩,⟨(R Z1601 u91 91),(R u120 Z2704 120),Z5562,(R Z7499 u19 19)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7614 u19 19),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z1672 1),(R u51 Z2836 51),(R (R Z5673 u43 43) u107 107)⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z1871,Z3257,(R Z6084 u104 104)⟩,⟨(R u20 Z877 20),Z2185,Z3780,Z6672⟩,⟨(R u121 Z1280 121),Z2458,(R (R (R (R Z5021 u14 14) u43 43) u78 78) u107 107),Z7049⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z7764 u28 28),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,(R u102 Z1749 102),(R u121 Z2957 121),Z5768⟩,⟨(R (R Z621 u5 5) u14 14),(R u102 Z1968 102),Z3384,Z6260⟩,⟨(R (R (R u20 (R Z992 u19 19) 20) u24 24) u28 28),Z2280,Z3862,(R Z6759 u104 104)⟩,⟨Z1478,(R u57 (R u51 Z2518 51) 57),(R (R Z5045 u14 14) u78 78),(R Z7153 u104 104)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7844 u104 104),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1820,Z3105,Z5819⟩,⟨(R u71 Z733 71),(R u71 Z2016 71),Z3570,(R Z6416 u19 19)⟩,⟨Z1076,Z2336,(R (R Z4924 u14 14) u78 78),(R Z6811 u19 19)⟩,⟨Z1557,(R (R u51 (R Z2635 u19 19) 51) u59 59),Z5296,(R Z7390 u104 104)⟩⟩,⟨⟨(R u65 Z418 65),Z1836,(R u126 (R u121 Z3157 121) 126),(R Z5980 u19 19)⟩,⟨(R (R Z807 u76 76) u78 78),(R u121 Z2119 121),Z3689,(R Z6548 u28 28)⟩,⟨(R u88 (R u71 Z1161 71) 88),Z2404,(R (R Z4985 u14 14) u78 78),Z6860⟩,⟨(R Z1605 u91 91),Z2722,(R (R Z5589 u43 43) u107 107),(R Z7541 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7589 u19 19) u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1635,Z2745,(R (R Z5618 u43 43) u107 107)⟩,⟨(R u65 Z430 65),Z1852,(R u126 Z3199 126),Z6000⟩,⟨(R u65 Z840 65),Z2140,Z3715,Z6580⟩,⟨(R u71 Z1171 71),Z2437,(R (R (R (R Z4993 u14 14) u43 43) u78 78) u107 107),(R Z6869 u104 104)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7741 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z1698 65),(R u120 Z2860 120),Z5696⟩,⟨(R u12 Z550 12),(R Z1897 u5 5),Z3318,Z6136⟩,⟨(R (R Z911 u84 84) u90 90),Z2253,Z3805,Z6733⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z2475 u64 64),(R (R (R (R Z5028 u14 14) u43 43) u78 78) u107 107),Z7079⟩⟩,⟨⟨⟨(R u102 Z286 102),Z7806,(R u102 Z286 102),(R u102 Z286 102)⟩,(R u102 Z1757 102),(R u121 Z2963 121),Z5778⟩,⟨(R (R Z647 u69 69) u78 78),Z1977,Z3446,Z6292⟩,⟨(R Z1049 u5 5),(R (R Z2292 u76 76) u107 107),Z3873,(R Z6774 u104 104)⟩,⟨Z1495,(R u121 Z2551 121),Z5237,(R Z7189 u19 19)⟩⟩,⟨⟨(R u7 Z341 7),Z1825,(R Z3119 u128 128),Z5833⟩,⟨(R u71 Z745 71),(R u71 Z2023 71),Z3591,(R Z6440 u19 19)⟩,⟨Z1108,Z2348,(R (R Z4930 u14 14) u78 78),(R Z6840 u28 28)⟩,⟨Z1581,(R u51 Z2674 51),Z5513,(R Z7463 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7593 u19 19) u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u88 Z1643 88),(R Z2767 u118 118),Z5631⟩,⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z1859,(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6024⟩,⟨(R u65 Z849 65),(R Z2157 u58 58),Z3739,Z6604⟩,⟨(R u120 (R u88 Z1212 88) 120),(R Z2449 u107 107),(R (R (R (R Z5012 u14 14) u43 43) u78 78) u107 107),(R Z6876 u104 104)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7745 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z1704 65),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R Z5757 u43 43) u107 107)⟩,⟨(R u12 Z557 12),(R u102 Z1902 102),Z3339,Z6200⟩,⟨(R (R Z916 u84 84) u90 90),(R u12 Z2257 12),Z3833,Z6741⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z2487,(R (R Z5034 u14 14) u78 78),(R Z7128 u28 28)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z7812,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R Z1813 u67 67) u107 107),(R u126 (R u121 Z2997 121) 126),(R (R Z5796 u43 43) u107 107)⟩,⟨Z705,(R u7 Z1987 7),Z3521,Z6328⟩,⟨Z1060,Z2316,Z3877,(R Z6788 u104 104)⟩,⟨Z1499,(R Z2584 u58 58),Z5275,(R Z7267 u104 104)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z1829,(R u62 (R u57 Z3125 57) 62),Z5849⟩,⟨(R u71 Z751 71),(R (R Z2053 u38 38) u56 56),Z3616,Z6468⟩,⟨Z1119,(R u126 Z2377 126),(R (R Z4936 u14 14) u78 78),(R Z6844 u28 28)⟩,⟨Z1594,(R u20 Z2681 20),(R (R Z5557 u43 43) u107 107),(R (R Z7491 u19 19) u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7605 u19 19),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1659,(R u62 Z2781 62),Z5665⟩,⟨(R (R Z491 u78 78) u90 90),(R Z1867 u104 104),(R (R Z3234 u59 59) u64 64),(R Z6052 u19 19)⟩,⟨(R u65 Z856 65),Z2175,Z3775,Z6652⟩,⟨(R u120 (R u88 Z1228 88) 120),(R Z2453 u107 107),(R (R Z5017 u14 14) u78 78),Z7038⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z7754 u28 28) u104 104),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,(R Z1734 u38 38),(R u121 Z2953 121),Z5764⟩,⟨Z599,(R u102 Z1955 102),Z3376,(R Z6244 u19 19)⟩,⟨(R (R (R (R Z968 u67 67) u84 84) u91 91) u115 115),(R u12 Z2261 12),Z3859,Z6749⟩,⟨(R (R Z1470 u25 25) u30 30),(R (R Z2506 u104 104) u128 128),(R (R Z5040 u14 14) u78 78),(R Z7136 u28 28)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7825 u104 104),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1817 u67 67) u107 107) u115 115),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R Z5805 u43 43) u107 107)⟩,⟨(R u7 Z720 7),(R u7 Z1995 7),Z3564,(R Z6404 u19 19)⟩,⟨(R Z1073 u69 69),Z2328,Z3881,Z6804⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z2608 u118 118),Z5286,(R (R Z7357 u28 28) u104 104)⟩⟩,⟨⟨Z387,Z1833,(R u126 (R u121 Z3151 121) 126),Z5871⟩,⟨Z804,(R u57 Z2100 57),Z3645,Z6492⟩,⟨(R u7 Z1145 7),(R u126 (R u102 Z2388 102) 126),(R (R Z4979 u14 14) u78 78),Z6857⟩,⟨(R Z1602 u91 91),Z2706,Z5565,(R Z7524 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z7616 u19 19),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z1689 65),(R u120 Z2853 120),(R (R Z5674 u43 43) u107 107)⟩,⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),Z1888,(R Z3258 u128 128),Z6115⟩,⟨(R u26 (R u20 Z879 20) 26),Z2186,Z3784,(R Z6680 u104 104)⟩,⟨(R (R Z1282 u90 90) u91 91),Z2459,(R (R (R (R Z5022 u14 14) u43 43) u78 78) u107 107),Z7068⟩⟩,⟨⟨⟨Z247,(R Z7798 u104 104),Z247,Z247⟩,(R u102 Z1750 102),(R u121 Z2958 121),Z5770⟩,⟨(R Z625 u5 5),(R (R (R u102 Z1971 102) u104 104) u118 118),Z3385,Z6268⟩,⟨(R (R u20 (R Z994 u19 19) 20) u28 28),Z2282,Z3863,Z6760⟩,⟨Z1481,(R u121 Z2538 121),(R (R Z5046 u14 14) u78 78),Z7156⟩⟩,⟨⟨⟨Z334,(R Z7846 u104 104),Z334,Z334⟩,Z1821,Z3106,Z5821⟩,⟨(R u71 Z736 71),(R u71 Z2018 71),Z3572,(R Z6420 u19 19)⟩,⟨(R (R Z1102 u24 24) u30 30),Z2342,(R (R Z4925 u14 14) u78 78),(R (R Z6813 u19 19) u104 104)⟩,⟨(R u27 Z1560 27),Z2666,Z5301,(R Z7398 u19 19)⟩⟩,⟨⟨(R u65 Z421 65),Z1837,(R u62 Z3181 62),Z5984⟩,⟨(R Z808 u78 78),(R u121 Z2126 121),Z3690,(R Z6554 u28 28)⟩,⟨(R u88 (R u71 Z1163 71) 88),Z2429,(R (R Z4987 u14 14) u78 78),Z6861⟩,⟨Z1606,Z2735,Z5611,Z7543⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15739 ok15739)
