import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s18659 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7453205256490795139080) (lf 155653) (lf 155653)) (lf 129205167055019) (lf 101553310987325458780586000) (lf 3162407)) (node (node (lf 1695903) (lf 7453376399873705295892) (lf 1695903) (lf 1695903)) (lf 12550824083) (lf 1843357) (lf 1523770)) (node (node (lf 50031738740763) (lf 7453277329477995986980) (lf 50031738740763) (lf 50031738740763)) (lf 14161584323) (lf 135255434215590) (lf 105563585773596)) (node (node (lf 1008911880453079184) (lf 8191264200311683235902) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 5436416009) (lf 8523800679) (lf 136354475212896))) (node (node (node (lf 2483101701) (lf 8191264170624869285896) (lf 2483101701) (lf 2483101701)) (lf 97318390243469) (lf 8855446076609906966728) (lf 3277119)) (node (node (lf 11879456909) (lf 7453367393773962166294) (lf 11879456909) (lf 11879456909)) (lf 136352328261812) (lf 1144037465621479630) (lf 116561118134336)) (node (node (lf 18143888236565) (lf 7453367402570055188518) (lf 18143888236565) (lf 18143888236565)) (lf 97926681115941660810297348) (lf 60480320978986) (lf 9150666019036560490540)) (node (node (lf 10773348927598900822020) (lf 114356592115792) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 12175328519692063694914) (lf 69826908110910) (lf 8265123239698251857992))) (node (node (node (lf 13221798021) (lf 7674512144379207122956) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 5704933445) (lf 3211625)) (node (node (lf 14161191059) (lf 7453376403172240179226) (lf 14161191059) (lf 14161191059)) (lf 106115691405487) (lf 7181475939) (lf 139651667968076)) (node (node (lf 4228128799) (lf 7453367404769078444074) (lf 4228128799) (lf 4228128799)) (lf 56630151028807) (lf 110620845065368920025317422) (lf 8265123228703135580212)) (node (lf 1324114368627269666) (lf 114912724082885) (lf 3293449) (lf 8265123246295321624660))) (node (node (node (lf 95117487743109) (lf 7453376395475658784780) (lf 95117487743109) (lf 95117487743109)) (lf 16174686383) (lf 1794139) (lf 131951865233436)) (node (node (lf 117110136283269) (lf 7674701306558673305632) (lf 117110136283269) (lf 117110136283269)) (lf 4362469408) (lf 57181383442468) (lf 136354475212896)) (node (node (lf 14966579351) (lf 909831590682116158) (lf 14966579351) (lf 14966579351)) (lf 1646665) (lf 974931) (lf 123158993305676)) (node (lf 828759099600830600) (lf 14027448523) (lf 3227927) (lf 9371999954911015813216)))) (node (node (node (node (lf 548899) (lf 7453277314084833198088) (lf 548899) (lf 548899)) (lf 1053944579064430763) (lf 101553901350691461164236816) (lf 3309863)) (node (node (lf 1140957193) (lf 7453178242589612261398) (lf 1140957193) (lf 1140957193)) (lf 3557064724) (lf 1826911) (lf 1736788)) (node (node (lf 10404369013426501148690) (lf 7453367401470543560740) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 15235342531) (lf 62129454243941) (lf 123155772080156)) (node (node (lf 2885984291) (lf 7453376426261984362564) (lf 2885984291) (lf 2885984291)) (lf 110514274869385) (lf 17114783975) (lf 131956697071716))) (node (node (node (lf 4630618117) (lf 5534689831825006821388) (lf 4630618117) (lf 4630618117)) (lf 3288719403) (lf 8855446076609772716176) (lf 3162439)) (node (node (lf 14026940553) (lf 7674755344256643710998) (lf 14026940553) (lf 14026940553)) (lf 105015911276699) (lf 1144036915530023070) (lf 131954281152576)) (node (node (lf 17594132414484) (lf 8191264187117543702566) (lf 17594132414484) (lf 17594132414484)) (lf 125908377215173) (lf 15772434602) (lf 139650057355316)) (node (lf 125906229436579) (lf 981897982156300482) (lf 17114579134) (lf 8634112164368642523208))) (node (node (node (lf 1188989885118226436) (lf 7453160222693544607756) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 1450033) (lf 778311) (lf 3162479)) (node (node (lf 14161240211) (lf 909811794506760218) (lf 14161240211) (lf 14161240211)) (lf 140200686117023) (lf 15772459235) (lf 126458065109076)) (node (node (lf 6375596059) (lf 909820590197129258) (lf 6375596059) (lf 6375596059)) (lf 6912794691) (lf 62129856913489) (lf 9371999930721760002100)) (node (lf 15503581351) (lf 114912724033677) (lf 3244301) (lf 9150593983432754987092))) (node (node (node (lf 918828891648401540) (lf 999876090070286348) (lf 918828891648401540) (lf 918828891648401540)) (lf 132504104607917) (lf 51683154018330) (lf 1409068)) (node (node (lf 954862087049461892) (lf 7674755349754201849888) (lf 954862087049461892) (lf 954862087049461892)) (lf 106115288670369) (lf 15369781412) (lf 139653278580836)) (node (node (lf 10625612834976808796176) (lf 936859785516154954) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 57729796874311) (lf 64877763379250) (lf 136353133035596)) (node (lf 101166882275464) (lf 14966972619) (lf 3162395) (lf 9372063007504822370404)))) (node (node (node (node (lf 1597573) (lf 7305793433487435923464) (lf 1597573) (lf 1597573)) (lf 26941055131661) (lf 123709085556937) (lf 3244331)) (node (node (lf 2214731785) (lf 7453232285785140805654) (lf 2214731785) (lf 2214731785)) (lf 101167217918116) (lf 6510338127) (lf 1884262)) (node (node (lf 120409073901723) (lf 909817291662245924) (lf 120409073901723) (lf 120409073901723)) (lf 1613893) (lf 66528037642341) (lf 9150620974244193681436)) (node (node (lf 11476983971) (lf 107759522349124) (lf 11476983971) (lf 11476983971)) (lf 936859236700815496) (lf 2040054) (lf 139653412798566))) (node (node (node (lf 10000343173) (lf 6124985642184786214924) (lf 10000343173) (lf 10000343173)) (lf 3154468903) (lf 745555) (lf 3195211)) (node (node (lf 7674638256168252833928) (lf 7453205266386399789082) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 104466155389082) (lf 53332689952801) (lf 116561655005256)) (node (node (lf 10537361557) (lf 999890384124100646) (lf 10537361557) (lf 10537361557)) (lf 8412670172896167502018) (lf 62129856929895) (lf 7822338320538517733428)) (node (lf 12148056197) (lf 1679437) (lf 3227907) (lf 8265123241897275113548))) (node (node (node (lf 13490069641) (lf 7453232280287582666764) (lf 13490069641) (lf 13490069641)) (lf 62126769446929) (lf 794709) (lf 3342703)) (node (node (lf 46732801187861) (lf 7453250305681208459296) (lf 46732801187861) (lf 46732801187861)) (lf 1144019871287689390) (lf 15504007363) (lf 123159932829786)) (node (node (lf 10805829787) (lf 909828291610361904) (lf 10805829787) (lf 10805829787)) (lf 127007083520195) (lf 62129789796400) (lf 128655343566906)) (node (lf 11208532105) (lf 5436465223) (lf 3244303) (lf 9150593986731289870426))) (node (node (node (lf 647185) (lf 7453205263087864905748) (lf 647185) (lf 647185)) (lf 8855301943827497320592) (lf 122610245001371) (lf 123156845821996)) (node (node (lf 10604437650) (lf 8191291205416773091360) (lf 10604437650) (lf 10604437650)) (lf 106115221553312) (lf 1892455) (lf 131957099724906)) (node (node (lf 123708011454623) (lf 122058139615326) (lf 123708011454623) (lf 123708011454623)) (lf 57729259986953) (lf 1859795) (lf 123159932829786)) (node (lf 10994520702001000833058) (lf 62127843434573) (lf 3293467) (lf 9150666053121420951658)))) (node (node (node (node (lf 106663500726404) (lf 7453376393276635529224) (lf 106663500726404) (lf 106663500726404)) (lf 26391299309580) (lf 132506252353737) (lf 3211569)) (node (node (lf 5436088337) (lf 7305766419586253045782) (lf 5436088337) (lf 5436088337)) (lf 12953526453) (lf 8523604059) (lf 2080894)) (node (node (lf 981886983952629915) (lf 7453277330577507614758) (lf 981886983952629915) (lf 981886983952629915)) (lf 55530505183301) (lf 13282196226605860044872) (lf 125355869110316)) (node (node (lf 1351717) (lf 999907975907491910) (lf 1351717) (lf 1351717)) (lf 114362699776136) (lf 2039992) (lf 8265096218100487585864))) (node (node (node (lf 11074117765) (lf 7010429357724455305228) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 14698569923) (lf 3293521)) (node (node (lf 1812127763) (lf 7453277323980437848090) (lf 1812127763) (lf 1812127763)) (lf 35738356244511) (lf 15101206689) (lf 136352864600136)) (node (node (lf 10537312397) (lf 909828291207708714) (lf 10537312397) (lf 10537312397)) (lf 8412670172896167501956) (lf 62129856897103) (lf 8265096207105371308084)) (node (lf 125905692565637) (lf 44535388872717) (lf 3178761) (lf 9150611993433217990732))) (node (node (node (lf 9887652997286160605188) (lf 909828289194442764) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 11216124835161333678096) (lf 991329) (lf 94568469331996)) (node (node (lf 117108525670547) (lf 792721502327144480) (lf 117108525670547) (lf 117108525670547)) (lf 1581121) (lf 8634112179769926238370) (lf 125359358771296)) (node (node (lf 10671579287) (lf 7674755358550294872112) (lf 10671579287) (lf 10671579287)) (lf 1035941177416278210) (lf 1974448) (lf 125357211287616)) (node (lf 12416589989) (lf 7449731147) (lf 3178773) (lf 9372063002007264231514))) (node (node (node (lf 1302673) (lf 7453250299084138692628) (lf 1302673) (lf 1302673)) (lf 12550840499) (lf 1794253) (lf 116560312827956)) (node (node (lf 1269787) (lf 999887085589217312) (lf 1269787) (lf 1269787)) (lf 5033746499) (lf 61029808136231) (lf 139654083887216)) (node (node (lf 864779649745649808) (lf 7453376422963449479230) (lf 864779649745649808) (lf 864779649745649808)) (lf 7047028805) (lf 2023543) (lf 139652607492186)) (node (lf 129204361732267) (lf 62127843418185) (lf 3277089) (lf 7453115184498247565320))))) (node (node (node (node (node (lf 286725) (lf 7453223270889304653832) (lf 286725) (lf 286725)) (lf 129205167022243) (lf 101553901283135817486237712) (lf 3211559)) (node (node (lf 1695919) (lf 7674755343157132083220) (lf 1695919) (lf 1695919)) (lf 1482805) (lf 1745101) (lf 1572928)) (node (node (lf 10404224882845128286226) (lf 855785095276511268) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 15235326147) (lf 127008761233574) (lf 112160655638556)) (node (node (lf 1008911880453062800) (lf 909831585313407038) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 57729796874249) (lf 1040503) (lf 139653010145376))) (node (node (node (lf 4630585349) (lf 909801898902110216) (lf 4630585349) (lf 4630585349)) (lf 96768634470564) (lf 8855378520966094717072) (lf 3350935)) (node (node (lf 14026940557) (lf 7453376400973216923670) (lf 14026940557) (lf 14026940557)) (lf 1531963) (lf 1008928926708908190) (lf 125357211287616)) (node (node (lf 18143888236557) (lf 7453376409769309945894) (lf 18143888236557) (lf 18143888236557)) (lf 117111478853827) (lf 60480320782378) (lf 9372062976718496792620)) (node (node (lf 12148056227) (lf 122053173510238) (lf 12148056227) (lf 12148056227)) (lf 129206375243971) (lf 69826907979838) (lf 8634085142770878251080))) (node (node (node (lf 1122313) (lf 8191020978444014092300) (lf 1122313) (lf 1122313)) (lf 11745452199) (lf 46734747664404) (lf 3228009)) (node (node (lf 10403111059) (lf 7674755346455666966554) (lf 10403111059) (lf 10403111059)) (lf 106115691405471) (lf 7181492323) (lf 119860995244116)) (node (node (lf 6375612447) (lf 7453376411968333201450) (lf 6375612447) (lf 6375612447)) (lf 6912811079) (lf 110621361578709332567638062) (lf 8486511179185817124916)) (node (lf 161635054764071) (lf 114912724082829) (lf 3326217) (lf 9150566961834990714964))) (node (node (node (lf 112711552835717) (lf 7674755338759085572108) (lf 112711552835717) (lf 112711552835717)) (lf 12953460909) (lf 50033349713947) (lf 136349911810076)) (node (node (lf 810733704834072708) (lf 8191210140623480274976) (lf 810733704834072708) (lf 810733704834072708)) (lf 106115691389105) (lf 55531914428452) (lf 139653010145376)) (node (node (lf 14966841503) (lf 999903583229689918) (lf 14966841503) (lf 14966841503)) (lf 4899528773) (lf 811091) (lf 125358016593996)) (node (lf 101166882275492) (lf 14027448519) (lf 3277079) (lf 9372063005305799114848)))) (node (node (node (node (lf 1161964990027153412) (lf 909828288926007304) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 1053944578930204834) (lf 114912858317001) (lf 3326247)) (node (node (lf 2214731789) (lf 7453205264187376533526) (lf 2214731789) (lf 2214731789)) (lf 101716973740181) (lf 6510338139) (lf 1785946)) (node (node (lf 102814874558611) (lf 7453376408669798318116) (lf 102814874558611) (lf 102814874558611)) (lf 14161633475) (lf 66527500755045) (lf 126454307012636)) (node (node (lf 2886000675) (lf 7674737355146901635140) (lf 2886000675) (lf 2886000675)) (lf 114912455614601) (lf 139654621749478) (lf 136354743648356))) (node (node (node (lf 2483200005) (lf 5682263784414951669772) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 696403) (lf 3227975)) (node (node (lf 11879587985) (lf 8191264178321450680342) (lf 11879587985) (lf 11879587985)) (lf 105015911211163) (lf 1843297) (lf 136352327729216)) (node (node (lf 17594132414476) (lf 909818391173873702) (lf 17594132414476) (lf 17594132414476)) (lf 117111478853765) (lf 15772237994) (lf 8043681235024925491252)) (node (lf 12148121765) (lf 1053955576194228418) (lf 3162371) (lf 9371999941716876279880))) (node (node (node (lf 145140366778372) (lf 7453178237092054122508) (lf 145140366778372) (lf 145140366778372)) (lf 35737416622125) (lf 778263) (lf 3244399)) (node (node (lf 7748434236364146507923) (lf 999883786651680794) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 140200551866543) (lf 15369789635) (lf 128657088397396)) (node (node (lf 4228112407) (lf 909820590599782442) (lf 4228112407) (lf 4228112407)) (lf 6912860231) (lf 62129856913457) (lf 116560715481146)) (node (lf 126455515504802) (lf 14027432077) (lf 3293453) (lf 8486529211176512684116))) (node (node (node (lf 918828892453707908) (lf 76973196771340) (lf 918828892453707908) (lf 918828892453707908)) (lf 12953460881) (lf 50033282596890) (lf 105564659515436)) (node (node (lf 7822230220957683957892) (lf 8191264183819008819232) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115624272048) (lf 125909249589412) (lf 128658296356966)) (node (node (lf 10625756950164884652048) (lf 999910180299456586) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 44535120453641) (lf 2023651) (lf 123159530176596)) (node (lf 101166882259080) (lf 14966972615) (lf 3195163) (lf 9150639029324633423974)))) (node (node (node (node (lf 1335443) (lf 7453367386077380771848) (lf 1335443) (lf 1335443)) (lf 24741897609229) (lf 132505178579145) (lf 3260715)) (node (node (lf 3288473609) (lf 7453250300183650320406) (lf 3288473609) (lf 3288473609)) (lf 101167217918100) (lf 8523620447) (lf 1917034)) (node (node (lf 120409073868947) (lf 909817292064899108) (lf 120409073868947) (lf 120409073868947)) (lf 42336097181763) (lf 13282196226605860044900) (lf 98967589650476)) (node (node (lf 12013887651) (lf 7674755370644922777670) (lf 12013887651) (lf 12013887651)) (lf 936859236700815496) (lf 16712122552) (lf 136355146301546))) (node (node (node (lf 11074084997) (lf 6272559594774731063308) (lf 11074084997) (lf 11074084997)) (lf 4228243499) (lf 6107586627) (lf 3178833)) (node (node (lf 1204243) (lf 7453223280784909303834) (lf 1204243) (lf 1204243)) (lf 102816283967642) (lf 6510223393) (lf 119860189937736)) (node (node (lf 88521223348365) (lf 91266847932454) (lf 88521223348365) (lf 88521223348365)) (lf 7822338331541218279556) (lf 69826572574827) (lf 8265060178308352278580)) (node (lf 15369412773) (lf 44535388921925) (lf 3252619) (lf 9371954907919625748556))) (node (node (node (lf 109960827576452) (lf 7453250294686092181516) (lf 109960827576452) (lf 109960827576452)) (lf 11215908654132681342992) (lf 696393) (lf 3252619)) (node (node (lf 10182836931262867980292) (lf 7453277327278972731424) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1144019871287689374) (lf 15504007331) (lf 125358956118106)) (node (node (lf 10805829783) (lf 7453340386469849055280) (lf 10805829783) (lf 10805829783)) (lf 127007486189767) (lf 62129789599792) (lf 112163071557696)) (node (lf 12416589991) (lf 6376005711) (lf 3260687) (lf 9371954915616207143002))) (node (node (node (lf 647199) (lf 720657311219318804) (lf 647199) (lf 647199)) (lf 1466419) (lf 999919527894007962) (lf 131952938975276)) (node (node (lf 10604437650) (lf 936836690403262496) (lf 10604437650) (lf 10604437650)) (lf 1597507) (lf 61029942616135) (lf 136355146301546)) (node (node (lf 106113677893777) (lf 12348932200) (lf 106113677893777) (lf 106113677893777)) (lf 5436416069) (lf 1859763) (lf 126458467762266)) (node (lf 10994736874783114616866) (lf 53331750412361) (lf 3178785) (lf 9372063010803357253738)))) (node (node (node (node (lf 1089541) (lf 7674737322161552801800) (lf 1089541) (lf 1089541)) (lf 24741830492172) (lf 123709085524113) (lf 3244337)) (node (node (lf 5436219409) (lf 7453340372176197894166) (lf 5436219409) (lf 5436219409)) (lf 136902151184565) (lf 69825364451407) (lf 116560715481146)) (node (node (lf 981886983818403986) (lf 855785095410728998) (lf 981886983818403986) (lf 981886983818403986)) (lf 55531042054213) (lf 1925227) (lf 126455380754476)) (node (node (lf 55528894341157) (lf 999907976310145094) (lf 55528894341157) (lf 55528894341157)) (lf 58829040083011) (lf 2089087) (lf 8486457146985404858440))) (node (node (node (lf 13221601413) (lf 7231790286609372577804) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 14698569875) (lf 3342673)) (node (node (lf 10134659219) (lf 909828290133966874) (lf 10134659219) (lf 10134659219)) (lf 69823350956091) (lf 123709957996704) (lf 116561923440716)) (node (node (lf 1302559) (lf 999900283755282474) (lf 1302559) (lf 1302559)) (lf 43435608825923) (lf 69826438324327) (lf 8486457135990288580660)) (node (lf 125906229436549) (lf 43985633099788) (lf 3211529) (lf 8855473095452583051340))) (node (node (node (lf 9887797112474236461060) (lf 999900281742016524) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11879702701) (lf 991305) (lf 1277980)) (node (node (lf 117110136283283) (lf 792721502729797664) (lf 117110136283283) (lf 117110136283283)) (lf 35738356162593) (lf 1876069) (lf 126458870415456)) (node (node (lf 12819095707) (lf 8191264192615101841456) (lf 12819095707) (lf 12819095707)) (lf 126457260597442) (lf 16174940336) (lf 126456722931776)) (node (lf 11879620745) (lf 6375989319) (lf 3195157) (lf 9150612004428334268512))) (node (node (node (lf 1433745) (lf 7453277320681902964756) (lf 1433745) (lf 1433745)) (lf 12148170915) (lf 1794205) (lf 119858847760436)) (node (node (lf 32437673631771) (lf 87968313049120) (lf 32437673631771) (lf 32437673631771)) (lf 3615931174303144902723) (lf 127008828350631) (lf 139654620758136)) (node (node (lf 1008894837821505680) (lf 8191246185913173721150) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4899512329) (lf 8523817079) (lf 125359358771296)) (node (lf 102815948431523) (lf 62128917192781) (lf 3293473) (lf 7453151213295266594824))))) (node (node (node (node (node (lf 548869) (lf 7453232278088559411208) (lf 548869) (lf 548869)) (lf 837765199746654370) (lf 101553901350691461298487312) (lf 3227943)) (node (node (lf 113261375897744) (lf 909808495569223700) (lf 113261375897744) (lf 113261375897744)) (lf 3557179428) (lf 1745053) (lf 1638472)) (node (node (lf 10404368998033204142098) (lf 909828290805055524) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 13624729795) (lf 1108012517094375590) (lf 116558702215196)) (node (node (lf 1335331) (lf 909831585716060222) (lf 1335331) (lf 1335331)) (lf 7047028745) (lf 17114800375) (lf 126459138850916))) (node (node (node (lf 1409392645) (lf 936823496263729160) (lf 1409392645) (lf 1409392645)) (lf 96768634421388) (lf 8855446076609906966672) (lf 3195205)) (node (node (lf 10805715081) (lf 891795196571336726) (lf 10805715081) (lf 10805715081)) (lf 34638576050203) (lf 1144037465621479582) (lf 126456722931776)) (node (node (lf 15944730714125) (lf 8191246172719034187814) (lf 15944730714125) (lf 15944730714125)) (lf 125907571876035) (lf 58830449360938) (lf 112162266251316)) (node (lf 15369281699) (lf 129207314784459) (lf 17114775774) (lf 9150593976835685220424))) (node (node (node (lf 145136608681988) (lf 666609717644263436) (lf 145136608681988) (lf 145136608681988)) (lf 12819226795) (lf 14295802005) (lf 3309929)) (node (node (lf 12013723795) (lf 8191264180520473935898) (lf 12013723795) (lf 12013723795)) (lf 140200686117051) (lf 6913024067) (lf 123159530176596)) (node (node (lf 2080595991) (lf 7674755355251759988778) (lf 2080595991) (lf 2080595991)) (lf 5302181955) (lf 110621361578709332299202606) (lf 8634085131775761973300)) (node (lf 1324114368627269666) (lf 13758980293) (lf 3178765) (lf 8486511196778003169364))) (node (node (node (lf 774704907479523460) (lf 909804097522712588) (lf 774704907479523460) (lf 774704907479523460)) (lf 11879686289) (lf 51683154083914) (lf 139648446742556)) (node (node (lf 954848892909928580) (lf 7453367399271520305184) (lf 954848892909928580) (lf 954848892909928580)) (lf 106115691389089) (lf 125909316706469) (lf 128658162139236)) (node (node (lf 1318945) (lf 909834889216999492) (lf 1318945) (lf 1318945)) (lf 57729259987013) (lf 811059) (lf 126457528238156)) (node (lf 96768164659336) (lf 14966989007) (lf 3293463) (lf 9150639028225121796196)))) (node (node (node (node (lf 1204357) (lf 7453340364479616499720) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 123709085573321) (lf 3162411)) (node (node (lf 3288473613) (lf 7453223278585886048278) (lf 3288473613) (lf 3288473613)) (lf 99517816152213) (lf 53332690034767) (lf 1835104)) (node (node (lf 120409073885339) (lf 7674755351953225105444) (lf 120409073885339) (lf 120409073885339)) (lf 15235375299) (lf 66528037642343) (lf 128653330300956)) (node (node (lf 11208532131) (lf 891820485338775620) (lf 11208532131) (lf 11208532131)) (lf 114912455598217) (lf 2039929) (lf 139653278580836))) (node (node (node (lf 4630814725) (lf 5903624713299868942348) (lf 4630814725) (lf 4630814725)) (lf 4228259887) (lf 6107603027) (lf 3293511)) (node (node (lf 14027071633) (lf 909809595080851478) (lf 14027071633) (lf 14027071633)) (lf 104466155454634) (lf 6510338129) (lf 139650862661696)) (node (node (lf 88521223397525) (lf 909818391576526886) (lf 88521223397525) (lf 88521223397525)) (lf 125907571875973) (lf 129207784521898) (lf 8633977045384704884788)) (node (lf 11611185285) (lf 1053962173398221003) (lf 3187075) (lf 8265096220299510841420))) (node (node (node (lf 145140366835721) (lf 7453205258689818394636) (lf 145140366835721) (lf 145140366835721)) (lf 35737416605713) (lf 581655) (lf 3285391)) (node (node (lf 1220629) (lf 7453223284083444187168) (lf 1220629) (lf 1220629)) (lf 140200551866527) (lf 15369789603) (lf 131955623329876)) (node (node (lf 6375596055) (lf 93465871188010) (lf 6375596055) (lf 6375596055)) (lf 12027736546106405347394) (lf 62129856716849) (lf 123157785346106)) (node (lf 11879637157) (lf 1695823) (lf 3162383) (lf 9150639019429028773972))) (node (node (node (lf 253969) (lf 7453160227091591118868) (lf 253969) (lf 253969)) (lf 16174817457) (lf 122610245066955) (lf 116559775957036)) (node (node (lf 954862087519248516) (lf 909815092638990368) (lf 954862087519248516) (lf 954862087519248516)) (lf 106115624272032) (lf 125909249589412) (lf 131956831289446)) (node (node (lf 87046201075363972919820304) (lf 111063023288394) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 7047028807) (lf 2023635) (lf 128657088397396)) (node (lf 1400875) (lf 1712209) (lf 3244315) (lf 9150666050922397696102)))) (node (node (node (node (lf 1597587) (lf 7674728314962298044424) (lf 1597587) (lf 1597587)) (lf 26941055082509) (lf 114912724066449) (lf 3309867)) (node (node (lf 5435957257) (lf 7453277321781414592534) (lf 5435957257) (lf 5435957257)) (lf 99517749035156) (lf 6510338079) (lf 1966192)) (node (node (lf 837756402579759250) (lf 90167336304676) (lf 837756402579759250) (lf 837756402579759250)) (lf 46734412128323) (lf 13282160193960349040712) (lf 116559775957036)) (node (node (lf 15235113123) (lf 909835983359918150) (lf 15235113123) (lf 15235113123)) (lf 110514207752328) (lf 16712122552) (lf 7822320312737077985344))) (node (node (node (lf 13221568645) (lf 6493920523659648335884) (lf 13221568645) (lf 13221568645)) (lf 7449468971) (lf 14295916739) (lf 3211601)) (node (node (lf 1543675923) (lf 7453232287984164061210) (lf 1543675923) (lf 1543675923)) (lf 855786745484361882) (lf 53332622835744) (lf 125357748158536)) (node (node (lf 10805813397) (lf 7453277332776530870314) (lf 10805813397) (lf 10805813397)) (lf 8412634141899923931268) (lf 62129856929871) (lf 9371864822732938641460)) (node (lf 15369281669) (lf 44535388921869) (lf 3293443) (lf 8486529206778466173004))) (node (node (node (lf 1155085) (lf 7453277316283856453644) (lf 1155085) (lf 1155085)) (lf 11216124835161333678124) (lf 991317) (lf 3187075)) (node (node (lf 10182981046450943836164) (lf 7674638256163890004000) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1144019871287591070) (lf 15772442819) (lf 136354072559706)) (node (node (lf 12819112095) (lf 7453367408067613327408) (lf 12819112095) (lf 12819112095)) (lf 127007486173379) (lf 62129386946608) (lf 116561118134336)) (node (lf 11879637129) (lf 7449747535) (lf 3293455) (lf 9150612001129799385178))) (node (node (node (lf 647215) (lf 7453223277486374420500) (lf 647215) (lf 647215)) (lf 3959857203) (lf 1843419) (lf 136350985551916)) (node (node (lf 1237138) (lf 936836690805915680) (lf 1237138) (lf 1237138)) (lf 4765294659) (lf 61029942616103) (lf 139653681234026)) (node (node (lf 123705863938193) (lf 7453367415764194721854) (lf 123705863938193) (lf 123705863938193)) (lf 57729796874309) (lf 1728691) (lf 128657491050586)) (node (lf 10994736881380318609451) (lf 62127843434569) (lf 3211553) (lf 9372063014101892137072)))) (node (node (node (node (lf 872488965) (lf 891787499989942280) (lf 872488965) (lf 872488965)) (lf 26391299260428) (lf 132505178546321) (lf 3309873)) (node (node (lf 9731940489) (lf 8191210135125922136086) (lf 9731940489) (lf 9731940489)) (lf 16711622837) (lf 140202833862863) (lf 128655343566906)) (node (node (lf 981886983952621714) (lf 909828290939273254) (lf 981886983952621714) (lf 981886983952621714)) (lf 55531042086981) (lf 61030076604459) (lf 9371954890327439704108)) (node (node (lf 10773132750418740527108) (lf 936859780147445834) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 58829979623499) (lf 69826438225983) (lf 8634031099575349706824))) (node (node (node (lf 11074183301) (lf 7305577262904345001996) (lf 11074183301) (lf 11074183301)) (lf 11879702699) (lf 981901281160872082) (lf 3318163)) (node (node (lf 10403094675) (lf 7453340374375221149722) (lf 10403094675) (lf 10403094675)) (lf 69823350956063) (lf 1859683) (lf 125358016593996)) (node (node (lf 2214846491) (lf 101166479114282) (lf 2214846491) (lf 2214846491)) (lf 56629748359235) (lf 69826438324303) (lf 8634031088580233429044)) (node (lf 8412526040113556504708) (lf 42336164282380) (lf 3227913) (lf 9150621000632472748108))) (node (node (node (lf 9887797121270329483268) (lf 7453340366678639755276) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751783085) (lf 6510256201) (lf 123155772080156)) (node (node (lf 99516339626117) (lf 909828290536620064) (lf 99516339626117) (lf 99516339626117)) (lf 4362584112) (lf 57731139018789) (lf 128657893703776)) (node (node (lf 14966579355) (lf 909823888732012592) (lf 14966579355) (lf 14966579355)) (lf 126457663258823) (lf 16174940336) (lf 123158724870216)) (node (lf 12416491657) (lf 7449731143) (lf 3227925) (lf 8634112177562782056544))) (node (node (node (lf 1695889) (lf 909828289731313684) (lf 1695889) (lf 1695889)) (lf 12148170899) (lf 1843413) (lf 123157382692916)) (node (node (lf 50031738724379) (lf 7453232293481722200100) (lf 50031738724379) (lf 50031738724379)) (lf 13356277955) (lf 135805189808295) (lf 98966515908636)) (node (node (lf 1008911880453079196) (lf 891817186803892286) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 57729259970569) (lf 8121147495) (lf 126458870415456)) (node (lf 129204227498147) (lf 53331750395921) (lf 3195173) (lf 7453160220494521352200))))) (node (node (node (node (node (lf 286739) (lf 7453250292487068925960) (lf 286739) (lf 286739)) (lf 1053937981860438178) (lf 101553901350691461298454544) (lf 3260711)) (node (node (lf 1187857) (lf 909808495971876884) (lf 1187857) (lf 1187857)) (lf 3557179412) (lf 1679517) (lf 1671244)) (node (node (lf 10404369013426501156891) (lf 7453340379872779288612) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 14161600707) (lf 135255433986214) (lf 119857237147676)) (node (node (lf 2617548835) (lf 8191291221909447508030) (lf 2617548835) (lf 2617548835)) (lf 114912455614661) (lf 16712130791) (lf 128658162139236))) (node (node (node (lf 2483134469) (lf 999873891047030792) (lf 2483134469) (lf 2483134469)) (lf 1433647) (lf 8855446076609906933904) (lf 3227973)) (node (node (lf 11879456905) (lf 891795196973989910) (lf 11879456905) (lf 11879456905)) (lf 34088820293674) (lf 1144037465621381278) (lf 128655746220096)) (node (node (lf 18143888187405) (lf 7674755353052736733222) (lf 18143888187405) (lf 18143888187405)) (lf 125907840344261) (lf 15772434634) (lf 123157382692916)) (node (lf 125905692565667) (lf 129206509461699) (lf 17114775742) (lf 9371954905720602493000))) (node (node (node (lf 1188989885118226436) (lf 666609718046916620) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 12819226791) (lf 117112082825364) (lf 3342697)) (node (node (lf 12013756563) (lf 909811794104107034) (lf 12013756563) (lf 12013756563)) (lf 140200686117039) (lf 15504023779) (lf 125358553464916)) (node (node (lf 4228112411) (lf 8191264189316566958122) (lf 4228112411) (lf 4228112411)) (lf 56630151012419) (lf 1974385) (lf 9371954894725486215220)) (node (lf 15503515811) (lf 14027432133) (lf 3195149) (lf 8634085149367948017748))) (node (node (node (lf 918820095555379332) (lf 909804097925365772) (lf 918820095555379332) (lf 918820095555379332)) (lf 16174686381) (lf 51683154083866) (lf 98967589650476)) (node (node (lf 954862087519248530) (lf 7453376406470775062560) (lf 954862087519248530) (lf 954862087519248530)) (lf 106115691323553) (lf 15369781444) (lf 136354743648356)) (node (node (lf 53330676293661) (lf 909835988728627270) (lf 53330676293661) (lf 53330676293661)) (lf 5436416071) (lf 679987) (lf 128656551526476)) (node (lf 101166211170440) (lf 13893198023) (lf 3326231) (lf 9150666049822886068324)))) (node (node (node (node (lf 1335429) (lf 8191210127429340741640) (lf 1335429) (lf 1335429)) (lf 26941055131685) (lf 132505178595529) (lf 3195179)) (node (node (lf 5435957261) (lf 7305658333195195957270) (lf 5435957261) (lf 5435957261)) (lf 101716973625493) (lf 69825498701915) (lf 1867876)) (node (node (lf 102815008776339) (lf 8191264186018032074788) (lf 102815008776339) (lf 102815008776339)) (lf 8338874188302428700867) (lf 62129454243913) (lf 139648446742556)) (node (node (lf 11476967587) (lf 936856481612562500) (lf 11476967587) (lf 11476967587)) (lf 114362699792580) (lf 8121139304) (lf 128658296356966))) (node (node (node (lf 9463472261) (lf 6051198665889813790732) (lf 9463472261) (lf 9463472261)) (lf 7449485359) (lf 5704933443) (lf 3342663)) (node (node (lf 14027202705) (lf 909809595483504662) (lf 14027202705) (lf 14027202705)) (lf 104466155454618) (lf 6510338081) (lf 112163608428616)) (node (node (lf 86322065875085) (lf 999890383721447462) (lf 86322065875085) (lf 86322065875085)) (lf 125908377247941) (lf 129207784521898) (lf 9371846808334429126708)) (node (lf 15369347237) (lf 1053962173398212802) (lf 3219847) (lf 9150539935839179931724))) (node (node (node (lf 13490004101) (lf 7453223273088327909388) (lf 13490004101) (lf 13490004101)) (lf 62126769446957) (lf 6375923735) (lf 3309935)) (node (node (lf 29139004465171) (lf 7453232291282698944544) (lf 29139004465171) (lf 29139004465171)) (lf 864796144299262110) (lf 15772475619) (lf 136353669906516)) (node (node (lf 6375858207) (lf 855785096081817648) (lf 6375858207) (lf 6375858207)) (lf 113812943986883) (lf 62129454063665) (lf 126456320278586)) (node (lf 12416508069) (lf 5436465227) (lf 3211535) (lf 8634085152666482901082))) (node (node (node (lf 385041) (lf 7453178241490100633620) (lf 385041) (lf 385041)) (lf 16174686353) (lf 122610245066907) (lf 119858310889516)) (node (node (lf 152834129715218) (lf 909815093041643552) (lf 152834129715218) (lf 152834129715218)) (lf 106115624206496) (lf 15369535652) (lf 136354877866086)) (node (node (lf 10625756967207516225552) (lf 111063023337546) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 4899528713) (lf 2023603) (lf 139652204838996)) (node (lf 58827831877675) (lf 53331750412365) (lf 3277083) (lf 9372063008604333998182)))) (node (node (node (node (lf 1597603) (lf 882780300735184904) (lf 1597603) (lf 1597603)) (lf 26391299309604) (lf 132506252353741) (lf 3178801)) (node (node (lf 3288604689) (lf 909828289865531414) (lf 3288604689) (lf 3288604689)) (lf 101167217803412) (lf 69825498701855) (lf 2031736)) (node (node (lf 981871590655615122) (lf 7453250308979743342630) (lf 981871590655615122) (lf 981871590655615122)) (lf 55531042021443) (lf 13282196222757368004680) (lf 123156845821996)) (node (node (lf 8338730055520019054755) (lf 936857581124190278) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 114362699792520) (lf 16712122552) (lf 9371954901322555981888))) (node (node (node (lf 10000375941) (lf 828743704692031500) (lf 10000375941) (lf 10000375941)) (lf 4228243495) (lf 14295916691) (lf 3244369)) (node (node (lf 1812111379) (lf 7453250302382673575962) (lf 1812111379) (lf 1812111379)) (lf 1564735) (lf 123710025113761) (lf 128656283091016)) (node (node (lf 10805813389) (lf 855785095679164458) (lf 10805813389) (lf 10805813389)) (lf 8412670172895966150788) (lf 69826572574823) (lf 8043735278220454035508)) (node (lf 125906229502117) (lf 42336231399437) (lf 3318163) (lf 8855464088253328293964))) (node (node (node (lf 42334217805837) (lf 855785093665898508) (lf 42334217805837) (lf 42334217805837)) (lf 11216124826914795126800) (lf 794697) (lf 3219847)) (node (node (lf 99516339626131) (lf 8191147090228696973344) (lf 99516339626131) (lf 99516339626131)) (lf 1144019321196232862) (lf 15772442787) (lf 139652607492186)) (node (node (lf 14966595743) (lf 7453376415266868084784) (lf 14966595743) (lf 14966595743)) (lf 113263121064130) (lf 1974480) (lf 123158187999296)) (node (lf 12416508041) (lf 5302214727) (lf 3326223) (lf 9371999951612480929882))) (node (node (node (lf 1216014783430770704) (lf 7453232284685629177876) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 3557187603) (lf 1794261) (lf 1474612)) (node (node (lf 1294487) (lf 999887085186564128) (lf 1294487) (lf 1294487)) (lf 5033730115) (lf 57731273252903) (lf 136355548954736)) (node (node (lf 123708011454609) (lf 8191237178713918963774) (lf 123708011454609) (lf 123708011454609)) (lf 44535120437257) (lf 135255098540210) (lf 136354072559706)) (node (lf 10994736881380318601250) (lf 62128917192783) (lf 3244321) (lf 5460866824533992112136)))) (node (node (node (node (lf 1409359877) (lf 7674755336560062316552) (lf 1409359877) (lf 1409359877)) (lf 97318390292645) (lf 132506252353681) (lf 3326257)) (node (node (lf 10805715085) (lf 855766399552307222) (lf 10805715085) (lf 10805715085)) (lf 16711688377) (lf 140202699612319) (lf 136351925076026)) (node (node (lf 1286173) (lf 7453340380972290916390) (lf 1286173) (lf 1286173)) (lf 97926681079912863791333380) (lf 60480320979018) (lf 9150620983040286703660)) (node (node (lf 10773348923200854310916) (lf 111058057232458) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 12175328513094859710530) (lf 69826908110942) (lf 9371900862525073948744))) (node (node (node (lf 13221666949) (lf 7453151215494289850380) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 1744981) (lf 3178857)) (node (node (lf 12013707411) (lf 8191210137324945391642) (lf 12013707411) (lf 12013707411)) (lf 11732417495893935505438) (lf 6913040483) (lf 136353133035596)) (node (node (lf 2214846487) (lf 7453340383171314171946) (lf 2214846487) (lf 2214846487)) (lf 5302198343) (lf 110621361578709332567834670) (lf 9371900851529957670964)) (node (lf 161631296610338) (lf 43985633050636) (lf 3260681) (lf 9150666036628746534988))) (node (node (node (lf 9887797121271134814221) (lf 7453367388276404027404) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 12953460911) (lf 8120967253) (lf 126454307012636)) (node (node (lf 117110136348821) (lf 7453340377673756033056) (lf 117110136348821) (lf 117110136348821)) (lf 4362584096) (lf 57181383442500) (lf 131956428636256)) (node (node (lf 12819095703) (lf 909823889134665776) (lf 12819095703) (lf 12819095703)) (lf 126457663250626) (lf 16174940336) (lf 116561923440716)) (node (lf 12416589961) (lf 7449862223) (lf 3162391) (lf 9371981940512506298464))) (node (node (node (lf 1433759) (lf 7453340371076686266388) (lf 1433759) (lf 1433759)) (lf 12550824099) (lf 1843405) (lf 128654940913716)) (node (node (lf 32437673615379) (lf 7453250307880231714852) (lf 32437673615379) (lf 32437673615379)) (lf 13624713411) (lf 135255434215622) (lf 102265050841116)) (node (node (lf 8265006124671624773776) (lf 7674755366246876266558) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7047094345) (lf 991351) (lf 131956428636256)) (node (lf 129205167038635) (lf 101553901350691461298487368) (lf 3227941) (lf 7453178234893030866952))))))
set_option maxRecDepth 524288 in
private def p18659 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8c1b08a7912e912c62de8605009a07041b0836b09e20d744bc440595560f4c25885cd0caa17cc319816f049e101219fc0b9028a04142f685eb0ca6195c2de86050b9e17d4022804d038201dc0b58023067e13c41f98aba867702e40a28093031608ac19d8a2b03e613c4308860f0c2a194c32b863d0b7a173c2f88a3114ee01140268077020a21fc483801b06c20cfc1e6811f139625e400a83588677027c049820d041e282c483887f007228c403285b9023e19542f4810486270c4c48c8917100a22d419d88908bbf07dc0fa8189041a28b447e433b828e024c152822d14be177c32a85b9143618f430a8a9503ed0c4e11b83130ffe22e44448093029629b2189c2371582051c11b833b126907161898a4d0626051c0e28919122e2244428822d054a08440fa86110ca6178452f41c5828e08dc55c8809126a225442a82a5031602e4044801d03ee184430786530cae16c430285cf0016071403b8ac585e60d1c27883cd15870d7c4ab4ab9846e2ae4560c2a503162afe0fb86110ca618144f54ab9846e051c19dcab911250c4e48f8953117a24fc406889b10ba08ac0c58093028a02e400e821103e628ac308860f0c2a13c432986570c7a16c42de85cf0c32172c005804900ee095c02e831306762af61fa8abb92ea25e44dc897e949b22d445c884b116e08dc1088a4c94af295c0fb4ab9900e024c5364a5794ae17ba55bc6550bd12ad632986570bfe181430c8ab3833e070428482569563005419b4aaf82a603c24ffc153010915a64ff81f6871b00d41c6446388c615a2556c215011a27a2555c09b07a601da554c1dd0445174e2e98076954f02bc552c3e301092a8e05783e587ca0212506ca0d00b92a860c381be953f09840424a9d81060b5a54dc24105ad2a662a684028c5318a42dc4a97823e05e252cca5902dd2a5600180449423284403b4a93846227aa318c6570c612a4611e8084951f01dc2e686550b72012400189ec951b0ba40bc4a8b847e0212544c1f7000e040a543c01d00b92a1651a86108b67024c1eb85b2950718cc20145d78bae01da540c0770b9a19542dc8048874314741d04a7b80f229ea2d9c3710b6529fe2e6807693db27b40e04a7d946a186a53dc3c900cd29e617e835694ef00840224a75812208ac5364a73804629c61be804694df0b6c12c4a6d943618f430481bf000e000c4fb4a1b8b82179450d4a119422070a310c64d0c4129ae05c8145054a040c52f8a130bd929a631e861494cf194c3134a6581762912317c6230c5d2836506807694c7173c03b49bf80ee101c4df85cc94c30c940d44a37946e05a252fc0b901dd2976218848b08cd296e03b848d02d9296650985f694af19343094a5580b2294e30a863d0b95294605082211459293e2ea807693b718344ed8252949b062c514ca2913d5292e2c184930b4529261788a0b813e282a523c09d0b6d229e03c88a6948b057c0784a4385ca02940bc4a4184ea0a1251fc1f313ff01dc4ff860e947b19543064a3b85b2096251cc6530c0928de2fb8a358ca616f2519c08105ad285e3078a1704ad274e01889d29463007c02245c78cae171a080c5cd0c1a01dc08081f6945f028c516c03900c928ae0c58a21145307cc3018a278cae183a508ca110c0928362e686550b8916de01780648b5b180430485ad0b6e16e43168a0c8c57174403b45b380ee17342e885ad0b6616e43158a0d941a0122512c6530c55288e3008a218316070250fc15f01ed287637686f90a761bc250dc045000203ba50cc05904a6171c50bc6570c3128561f08084941f283c03b4a138ca61782508c6530ba1283e2e989d101dd18762db861c941b00141a64a0b8266229a504c04513cf01dc4f385b8940f19342f749f393e61802502c14501dd280e32a86009403195c2f546298caa18a24ffc6570b9d27f60b4807713ce17ca2d7c0b900ee17342e785ad0b5e17cc2f5816b091604124fdc0bb01e127e62f1864d0c0d27de077804513eb177c4f9c6550b71176e32b85da93e316dc30449ef8982147a4f6c60900ee16dc2ea49eb831606fa4f4c25300ee185c4f3c6550b99229e01b8064914b01ec16b488f8b021682169c57b0b1d0b46169807f05a104a6453888f09ea229207ec0fd025127962bd85a293c7059c16f49e1815a0bc24efc013002a13624eac245040910a612182068843108403e8428937b0abc159818f0f7f091410347bd88fe05f40bd815505d51eee18289bc8f730f9c18283ae8f6f0a6414847b58f6a1edc28485110f791ede3df850b0f751ed63dc87b70a1a1ed240dc9d5104a0db440d49dd84ae18044edc6550c2d27661f581610945275e03e808102f527561bf83671039274e052805293a319342f149cf84f20a424e6c3e706ad272e14780e2939302944e3c15302f12716060843c93870f944e0c1570945165e2c38596830702940a9817a82fb060c03c817c8b2b16142ca49bf8caa18ca4dec3e7075126ee0d984ee93730f8c1c384a585fa0d62250c4a5010212824d8c3e3136126de1f1838b06b10e36054838d00a526d61f083a893670f8c1c5835693630e2c21341a9837606a400c49af873a11924d6c191040926ae1ce846a8837103420d80848193032408b49a9886a10dc00c4555849e15524d3c1910486072a4d2c48b086211923aec45908b61d7210bc24f042d) (ReplayFast.packedGroup 6 0x183c32b86190b9e18443298605028e1fec438809300ee28845378539110d256e1168805116a233c0498147054a0b6c4ad8877017702ec07a495b8242178c0b445f5812628c2075c09f0bda047c07543478bde01721a2c09f01d7019c23f817a8067017401988b9123224d40a382a5046e062c0fb86150c7a17c4075885502da2abc469808b0246288c109890103ba25420b6c0b30176040c092887a81d724d411b818b054a07dc30786570b9e18443298605028e03ac469802f013a014c510895d09ee255c1c58959013201dc1e9895b02c203da075c153068a03c408f80b30bd900ce02e822d01d617d445b81470bde234404b82db02da214c0918033068e24e2019c01b006623fc10a8a18868f214c1a380bb01e201e40b0805303ba251c47f8a8915590d1e4298879004a234445b8123012e286410a81dd11fd05b646882db116e051c1168939005e0274468809700a607741a380bb01e205844a385b7023e2a2403b85cd0caa17cc257816c95130f4c1ed89450716250a2dbc09d044616da1a3c02f03ba23fc0c38949013a014c4688097116e21e405b802b068e297e1068a5b8b6e27a62438068868f094c4f4861b0ca616c42ff86050016067c0e0834709ba250c1c489409367184455a860e8beb08b40c585ef0bea26cc42588b10422295e0f9860f0cae18644e549b3831608b44d9885911ba023410881231445295605980bb0bda29365268123024220fa526c84d024a21c24d9c18b136608441078a2d83ba213a4d9c22d054a07dc30786570c32184432985ff139621340468a23024a26cc018887094470a940fb86150c7a172c2f6800100b1272e11689ca9367047c426812510e202ec0718283051e2334013819c8beb17d445d818b045a0774459820f136607ca2fac18b045a051c15281f70c1e185432b863d0b9e17d42f88a230bda041c0598a2d045a237404b82db02da03c403b8161091a25aa516c60f0cae17d42e7818b045a26cc078820f03ba0584466890f012e0b6c52d4a23813a062c08f85b7041a26ca4e9c8dd024221f24e5c09705b6094a4d9c60f0cae186430886530c0a00bc04e822d00a607044d9809b012e23a44e1c8ed071613dc47349b3845a094c12b82db11da13dc2a788e7071623a2313c1f30c1e185432b863d0c32172c129805905b22a5a304c211041e213a2f7c15301ed17b60a382a50bd7295c0814345814a27242db8aa905d503ae1168917116a051c15280eb119e0b6c04b82a5045a0d1448e45e38bf217d432686570c2617ac544434583ba23f40c4820f13b607da075c15301e2004c00680b3018a02ec43b80eb10a202341088025024a060e52a81f481d7029402980eb03060cfe23f806681d70d84052811f020617b42f786530c9a189c30981f703ea00240018189041a23f403481dd07620a4c0de84db064e0c7c490405d81d6017448f8953127e226c4b088bd067e237c0a285e1012e0d122f0c20f03ba241a1a2c18b045607cc515860f09e2195c2e7861900ee095c1a583cd12f20d741c589830a9e25fa19fc33f10ba0d142eac90703ba25821a2c22b031608440f9860f0cae186430886530bfe02340138a2b04ae067c2848982867f0294115802f12c2077419f890700a6260c04d820f12fe28ac1c584f712f10cfe01780a5031608ac0ee890700a6260c1078a2b09ee07cc4bc860f0716195c4bf86190a9e095a02ec05d1172246449a8895054a08dc0c5810183ee184432985e10675017611681010bc60cfc45b889310a6051c05c805d11fe077449c405d811a061c10a8027037e1824300863d0caa17542da85cb0c2e01dc005805d04ae0bcc1a283f1128626cc4a2433f831608b419f884b042228a22f4c2a5157d178e1168917116a22444288147054a02e4046821103ea183c30a86570c7a173c30c85f100ee040c08f8123024a233c43b80a513a6094c16c817902ae24a455583db0ba3249c1c58922820304042e888b711260cec2f1864d0c0e08b449c81dd154223fa2e8c22d067e062c4f586050ca618440f9820f1166077445d44b1813a17dc308816903e6047c10685b6867f062c11682a503ee18443298605045a27aa19dc14714bd0406017809d116a2244080809b124e014c1c5844d12450c4e25b89c28203224405c8147122e0a941168101023e040c2f7864d0c2607dc0c481c591fa077448e4101805e0274029822d0b6e019c2ef820d0c1e195c30c825304ae0b6416d88cf02fa24ac208854f124d03ae0e28313123e254c45e893f101a226c4b0833b028a024c0c5822b020221fc075810110fe00dc0a28093031608ac08f813311be0fcc026833f014625fc1c1898287e7051404985bd0ca617dc4d2816a867f024c0268361067e07cc30786570b9e17d430c807702d6095c1e684ab07e6151c213897e867f024c022802312ea0134106806907620f244bf840506d626044bc83eb0bd1040605c8093031608ac00f8a310b7219542d586010202002c0e083cd05e60d1c4e5897886770514049818b04560cec46f833f023e048443f80eb81d628ac0f984f10c22183c32986570b7a173c30c8045009a01dc12b802306822af2075c093031608ac106820f120e00e4032806b00fa028c147897f0962194c2e8807707a225e407589cb8bd20d7c2dc84f10caa288a075c015090603aa2f4c045009a)) (q (ReplayFast.packedGroup 6 0x19430a80a311d20d161ea88ee83eb002c01985dd02aa024c15b81f5120a00e409b834493cf28d402349db812608a410788bc938705541728181090205e2339c18b045219cc1078875016e17d400f89b18b7216ec51e85db03ee204e52080d28ce7024c0c58229117a07cc43a8611146a17d2335c2510c49193e2a7896c8c9b2604029441190c61954486425192da13dc4b341f585be07d2005c03300160234128884d0ff2023442c808705ca27dc2e842518016026c043804904a2200447489e7041e189401789c300a5094601982510136207c04384111015186625c817e8823055417283178972060212ac3e306bd09464ed8033009209440ee818b045207cc5138619005e055404d808700a60c5c12a82d9030225a420c852b0de10c5e0ee89b084a300bc0aa808700a6078c17283170302094411180690ce610442af431785ca088c335400b8092062c01982b7062e002c0a0c84d0422193a005c18b045205043fc82110c4a07cc2788a690b96193407587fd028a02e4527834b079a20641af82f305fa002c01488128c9b1fe429c864d0ff526060c5860913ea08a40f986251302195443289b30a9e00b4431838d10bd050615b814103ba281250bc4190abd281642c82110316193a4fbc15513d712040c04141856e062c16f81f502820844427464d804a016218bc04900660c5c326880113d604e4523464d8316055404f8a0b026608340a082d902f10c5e024864d062e20024fac229142e07ca18bc871016e27ac523811f062e279e4f388cc93d7088c4f3c1dd11b90c5e0c58229041e189418b81f28c9b00cc326880b0bbb0b9404f8155026e05e218bc18b045218442ff85dd14d200ac4d983168c9b19344edc20d026e291a4e6ca9313f217ba326c0330c9a01224d8c9b112d90c5e015800b033e0354262831709bd26c62a5896e930324442a784f7121a0e2c485495b831608a43088653947206fa326c18b02820adc16f405d85460b64167404980ba233c04b80330092201432688510422048c00e86528c9b193448e4657946a0132326c65710ee29944488037012e1934106820f11fa0a3c4a9811f07e6011402680231242256c49380a3079201a24adc38312550fce05c813d0b722adc1f9810492a700dc076848300d51936114813d012e193245ec18900421ef60f98a850089195e04b813d0452048405b801f008a16e42dd85bf156e18542ed85f7020a03540b5842d038b1234232404980ba233c04b8229009221441088123038a195601381890ca3016452981f28093233c017809d012e04f40298049123907d610781890281012611481dd11fa083c0c481f3144e0124531405d8066017448e82b710a2194447e808d0422055411482e503ba201400e865500f602b4493892b059e0a8c1c181f5150a011a32ac01d011a08440bc811f0ca701642e48a3500891946046821102ca0624327c2df0281193650d85ef14d227440f985bf1529060e02289f50bdd017602e8805012600cc0aa818302da21da0c1c155030603dc4484183803e02dc0a289f680bb00cc0aa818310ee017448e46498bfe184202ec22903ba23f4495820f031200ac02e81f30c22289c2ff8619033e095c26e809b12420e344934647824a190a322c9e70be905b601b816c8c8702dc2f64405813610122d7c1490b5d050611481408bdb08cc2f6422d845a29ba31ec4870f7918ee09f8a748c4b08c451545b18ca616c2311c6530c8517fe32985fe8bbb194c2ee46158caa29fa2d5c6550b55183e32a86488c1b188c32846058c46191a300c6230c7517f631e864e8bf318f432245f78c9a17e22f8c6570c4916d632b85fc801716d400545b18b62002a2d5c5ab0015173604885cc857f0a940a38233057d17be05c8a0481e304f407845e1807629ea2e8c1551485173e05489b08b7b161c2c84347860a27320c1c02f02db04cc1a2405d8a9624b2024c92d07aa0f742e8403380ba00cc48f8953117a24fc115818b0bde237c04b804910ba084409181f30c2a18f42e58059003a009c2ea880c8093254c2f788df127e01244068077017621fa0a0c9db03e501de04b822b146216e432a860113d50126017809d12a617bc46f8097117a04f449f818b0456014c07b8161130201242e786570c1e07cc2f08960809301dc55583db12fe0e2c4bc403380ba00cc02481411172246449a8855028e08dc152818b03ee185431e85f102da2abc1a34141845a17bc0a088b5109622dc45882110316295a0a0c147030616f40a088068b9b28dc02245bd845a062c52a80f4830708b448b8805119e214415280930246007410881828a731fec09287f881d7054c4fd404980ba012445c8919126a051c1528237031607dc30a863d0be203ac1a3c8d301e202ec43d40f1816e048408140eb82a603c400680b301d50126019805d009222dc40381470bde050646882db028202ec43c416f89aa00620a0c093024228dc5184049806601741a3895b00921ffc4588141017621ba0a0c2db0282024c0c5822d146216e42de86550ca6173430685f70c3601dc0f9816f02d229bc106820f07ee047c4598a2f1185012602480bb0a710126116818b054a07dc30786570b9e184432986050b7a16c40a380b70bda04844008093003e01dc510800b00920f3427882f3067a0d841ac88e68a7308b40c582a503ee) (ReplayFast.packedGroup 6 0x191605182310316006c0118955079201a410681f30c4a184451384f1146a298c4dc804d0682255a1a2c231031601142dc8a030c2a16ac5628a208627024409e8345112a299443d801f027a0c4a1a2c0b9068a008c4aa86450b7201341c1895c8c8b08c4501861514420f341e884f10282255a1a2c231031601142dc8a030c2a16ac51083cd07a20bcc322416d926a05b443d801f068a2572322c4f115850d161188385009616e4501866b14410c4e04a8231008a16e4353861480730c840198039122e201c1158093062621e41a289450beb00dc204434594ca224c45b81450ca618542dc804d070625220b6c15502d90c4e45b82b7016e007c18988d1024217d42dc85bb156e176c069c0f101a609d415343138c8a251405188b7016e024c115815505ca193c44981450bea16e455b861512960f7c4a384b706260d140bf4645812622dc115864511a204f42fa85b90ca61852322c093116e08ac329864f11260514322464f82aa03da204c0a302720f2c03340398812028c01c45f3812e028c0c5822903e618944fa8611144e13c42a38a3514c6011402683cd00460d841a0842307920d744c445f1804601122dbc13d012e062c11481f3144618943088a2709e228d4531804d079a0d2c1b0835d1329102601c8409064200cc2db87ff1186256c46345b78072027c4a08409006616dc2f88a6513b60fd4327895b0be6047c46088ac921b0bf419945f3841a299401b813d010e01e403d818b0452243444680b90be6166c52d8912921b0a3c4a9464f87ea08344ed890d051e04e44a945f18be2193c4adc08700f201ec11483830a9e01342dc8a570b81250600588b09183025c460838107e60132460c097133a0fcc339c38500990fd609e8097031608a40f9862507ea184451384f1146a298c02683cd06820d841ae89928be301dc441403988120c8401c87ff0be221bc4ed8a19116517c60c582290bea0ffe2dc8a03037d00e61ff84090b6e17c401b80390ce50fd611481f313ea18445138a3514c60fd4026467393b619cc09088748be323042f889db14322442460c5f10c9f01dc44245f193ee288a1ffc409031608a4190803300161ffc458815505ca05e40b6811f10de03dc00f8889016a276c4d885f486430ffc1908919126a08c4017809d00a60e340ee8361071625544ae890112ae137401684f705ea1894510820d0c0601a42f883b1063d0c861ff802f013a193c48b822b0641145e11584f50a9627740e0432180a60e340ee8361071625044a488ff128600b426e818709ee0bd40e086030c1617c4302832108aa145a327c3ff005e0274204864f00a607741c588c71166230410784f70c49102602488b487ff00cc204891912b21a9c45c89350462062c4ae83ff11a604f404c866b13d90ffe04e802f12ba014c1b08935046205541728181095619ac3128a21041a182c034860107621a9c1ff854912bd1a9e1ea895e8cd713d44af4409806619ac48b8945013622dc115802f013a014c0ee8361129223fc2a786a7041a01a41d8840911a204f432987bd8c2a2a0a329c3d5129510260c3854f013608ac0aa82e5030212ac20486530c6d1a9e0c3822b04ae186c2ff8a39038213dc4a18389128200b426e819e8cd7193c45a88c30316026c0ee88c71166153c53a464f808616da258c02f00a6025c0c582290c9e0e2c0f1866b041a0194034841309621a9c3de852d09aa256a258c13d03160b642588a3904a22882327c02f14f6193a4adc0d703460062327c09713ea193c4b445fb809200bc02985fb071627dc33545fb805e002c04b813d0092062c11485fb149e29a44fb81f28bf7002c4ad8121005e01240c5813d0bf627de1068a368d4f1a9c12786f08bf7025c11481f313ea184c2fb896907ef0fdc0b545b78016012401985b700f601e404e80a3103e025c09e818b045207d45278a690c3a07dc15182cf05b217ec12c45f385ae0a8c15985eb04f20a0408f80e28b6f00cc024800b0be604e40198049001617cc2db89f703c929ee106813900c916de0ee81390b6d29d610789f494df04f43098a27140e17dc531810502d60f34230848d095620840b184a294b70f542a68a4f0bfa150a4adc88307aa221a2f9c13d031608a44ad809d01461fec40f8121016e17ac151807900f6025c09e82cf05b205a42f985fb8a9a208a2f9c07900f608a42fd85f314af187451d8a3094a7287c3fe495b831608a44ad81f3041e08343138803007228de4f480648f7b14b426484d70379189e0178a5a83eb0f54411414185fa0d7a005c049031600cc15b800b012607d40a081f500160124019862700f602b4049818b045228dc3de4a43808a007442c4a3782aa024c11482e5146216e4022804d003a218c1c188649463062c51e8a2f83ee28ae15182ce8f7b2164108801d0f79288e049818b045218940f989f50c22143c32b49c389e20d7c43046278092062c005803302aa17740fa89c310b11776049822904220074313434588c2047c08241f583ea002c01985dd068a237250dc8e709e20d7a1a2ca65111605144ed88cd012608a450c80a311d2286c2dc83450c29286e026838311d9286609c89f6940b0a8c08149f7851e00e4033848301d917760fa800b13b6233401c80930092062c1148871016e17d400f85b90b7628f42ed81f303ee0834409811f01f6))) (q (q (ReplayFast.packedGroup 6 0xcec1e687fd010a058441083d30796207a1f8c3f107eb077c42c43f383be25821f8c18b0462047c5238345841a28a2190c025023e001c118818b04ba2034152814703ee18445138a1314c60cec1e689ff0ff9097600382310316002c12e885d054a051c0fb8611144e284c531833b079a27fc424425d8462062c523820d03e6184450982631392077c4b0833b112d067e0a381451135009608f80070016040c012880d054a0ac4295869c804b08cc118818b004a067c42e8867149a0a9401881f7144e298c1ee88610716014a012c2310316067c0128862833f047c0cf4233828e04f446f4215823e291c0328801006e04843fd41038016040c03f8178833f096c523410384ba0ba442c8a471015009642e8867054a051c1ea8568800f245c190800b122e00940818851000e22d4402819f011205b447e81d91239067e08f8123119e02ac10a4007804a201408188510112245c45a891f069622d448b8025100a040c4288089003a011409188cf123e051c1528233011216e455b8a3d0c2a07dc003810908c2067a15fc2d9057d067e1e6892d07aa0f7c4938929096e2702081c00b0142009440288b5122e067c4678091068a0d2c48f82410206008400f88fd10ee04e45284103812204f42e6804505b216e42df8a35156e17dc0b583f1112202e4081810509160a8c4948163059d0fc60af8085079a0c8431541c5838a18521a5c3130b72011400080030bd90c4e1528233156e28f4189800703ed0d1604880a1023e0484528887711fa00dc032820d117a0c8611a892c833f067c48e42e5826e29420cfc2e5004a201448b88b50016067c0998877016e007c19085b9008a012c04a8927068a17b448f824102aa2a9c491837112550d160c481d911f90c8645a80b705d2245c55b8313123e09040aa864f11220b3c0a28a0486270a940a3810285cb047c0cfc00b014222d448b8025033e247c10ac2e702aa05e20cfc80514a223f401080a104660a942ef8611146a01140258095124e247405082e912560df449085e102f10096012891c824b0b0c04240d38482058c551408d831207cc324819e80ef00bc05381db00ce120c02fc0e501da02fc148402583be002e012800b12a101261188625144208344f880650b82006c025400b804a002c49c403d803a048c2e6403987d60d7a019c22b09ea152c2a0402987d60d72005c025117601240c5822b006608440f98a690b960234012800b027a048c1898a4f024a017c014880b12ca0e344b483f113e900ce01288bb004a21640058049004a00cc01c880b00ee00f406980a312d2256c4b640d380ee00dc09e809701a617cc106806500d2047c1e483f30be22592069c13d012e08ac4b483f5041a0194034811f07620fcc2028045009a25ac011836106d625944b382fd07d60d5a03bc07710f900f65328896807300f401280490072002a01ec09d004a17ea01cc09d096100960198039004a246445c893510aa00f4469813d01160854404801d01a621ec53283451129085642a8919046222e44698123011605b40ee890082db084c32a403d926a22e442a803d1012022400e80d310f6299444a81450689049600e80890ca1034e09280b7003a02240c58231008a16e42dd8a3d0bb607cc0fb8213102500f61728155014a27ac2e84025807200cc024822b02da025c01288b71096062c10881f30c2228d401e87ff003a011201ec097116e062c115884b042207cc0ee88b3004e26cc4634025804a00f4429801d0246025c15b80450b7216ec55b85db01a621e4532863b1125034e05b80d2807b08ac0c5803d003a0c4a01ec077107e29944ed884f051e08ac04b813d109202e402c802310be01dc41f89db109e16dc432820d007a047c1f9804d06c20e0c1b8886310c206f61f18a78807b00f407180ed002606f42728329070a14b435b4059831601142dc8a030c2a16ac51083cd05e60d2c4e14025812e009442988070246077402c802711fd016611581dd129223fc0c3821500b217242e585ff1472187455940258316025c0b2822b08220c8400d802507ee02a41fc8a651092014c09181dd130100963fc87fd004a29943fd43f7812e0fdc53288490422048c32a81dd11190fde04b816507ed10460c5809704560c8400d85dd082202a40ee80530c1219341c586250246218427b886487f308ac52683f9145a00940ee88748bbb02e404b87f90422048c53781f28823062c04b822b03ba18244fa85dd02461954208854f12211776431884f041e27d42a7886487ef29341fc83f7004a28b21fbc165149a04f404b883f110608440f989f50c26289c2fb83f714c50fe61078655005620fa190c18b012e08ac18987f9145a062c115820f03e626cc4324313812e048c108865082db01241158039006605b445b884b1162062c108808d02aa07cc3088a69146a172c18987ff003a011c54389f507f2177405688c2862707742e888b3023e19520b6c049007200cc005885311a205b44038155011a08ac18980f711250c4e00e80450b720b940aa81450c2a194c4a280ad030212dc225894682db023411581dd0ba223fc08f8187042a009c02c85c90b9617fc51c861d033e070412b85091291012645a8049122d00e601983210072246445c8935101205b4469831312b2024409e86450d4f0114335c5b914062a4a1a2c0b90689) (ReplayFast.packedGroup 6 0x60a02dc8b7003e01142dc8ab700b6060c449405b8c9e0fcc46882a301e1016600e8939003a001c01c800b127e08dc0ec88ff1292061c53b85b91406070427a894a807300740058807004b077c49c401d800e002c012805b003a22ec120823105c607644598a77007216e409d8a30807309041188a770b721854518810302c6231200ec059029204f4118818b0142041442688eb003a01142dc8a03147a28840fb84f101fe16ac17988ef09f200e447341058142041402c813b048208c417381228143041402c8139038a02840a4813d00e6090411883f111d60b9406983eb11de23a447384f906d616b45104139827a04ec120823114ee16e451882e711b9041602c813b048208c41718a310b7229dc119804c80b3041409c8059056e092442c88dd05ba00f209cc10500b2090411882e702aa048e51885b9148501660c58231042a07dc151824105c60fcc09c81d9031608c410a81f300b205a42dc85bf0c2a28c42fb8163119a048c0b5890e80b308c40108213109202e402c416994ee011400e884e82730b8c1208155059d04160cf8231044216e40c58a3d03e608340fb82a30b7e17dc12e88dd0272041443e41398482028401b8065023e05a416c8139059d0b960af808484bb08842dc8a03046228840c58a3d03e608340fb82a304820b8c167813904ba0b9408288ec85cb13d408288ee827304e4453416b892205aa12ec88509ea221a110ca77008a013400d823301422414528822113d108ce0ec8385122107161728904833f055417380a1048209741e68084830312dc0c0405b804a016c0058007117619ac53b81d91165048e4278123119905b60cf885881f7054c54640779092191c436405b804a001c118818b001605b40e28147046601dc42e801d008a16e42dd8a03147a171c2ed8a2103ee03ec07f80eb00b616ac43f84c501aa10bc18a82fb09ee260a03bc147046608c403b8a0b10fe007c35341c5800e0094118818b038a08540fb82a510ba007402285b9140628844c284f5130508561188611144e28d451c8a63008a013451083cd004600741b0834109e2217c2528860838b002c0038025042a258410a81f50cd629da082c231031602dc00f8121008a16e42df8ab70b5617dc082816b0866071210ac23103160a941a581f7023e18445138a51146a28e45318a77008a013451083cd00460d841a084f112121294485419f8c8e21f20b6c2310316067c44d82a5069607dc08f8611146a29dc022888d003a05b20cfc231033e29b20fac1d9120d05b6528884880ef083411088bd120d0096003800b004a01dc02a410387be232203bc231031601dc03c80a7014202ac3fc8801024604f408187fd101629941f987fb054602dc2f54103827a0904118818b017217ac15182cf05c6202a03bc07714a6202c11881030ff20674400812302da0764401419d85c60554083ca970795040e17180b9028a0904118818b0206200408385eb05460b3c0b188210b5e0f7c411410785c6040c118818b042a08340f98611142617ba081c145048205541e5811f04ba05540fa8619103d01de03b81030462077c083812311b9040e11882e703be040c4e4811f020f05b40ed8904820705541738231152e05b41e5819c80ef041c081807687e7057c12082e3059d040e08383f502be090404283cd0462040c09e814911d6034c1f588ef11d2239c27c8a210c1618342a0854911d9040e0af8241010a0f3401782310316040c5278a6903e608344f4407787ea0fc41208231031601dc1fb888b07e60fe452785d314d217f42fb81f703e605a4151820d05b20b44138859b0a8e150c45743f982c622ac1ef88ae87ef077c1f88241046223741f9816312d616bc1ef896e87e708c404283cd04ba0b644fe407783be0fc412082310316047c0818163023e0fcc445812100ee21b21f9c44b12d50fc609e81451115041e08382e7048203160aa82cf155e0314159425d8462062c5278a69145d041e083811f04ba0f2e0aa82e7048208c40c5814501720c4e51585ea820f055412085d1112e08c40c5814510b2040e5238085041a0f3451f4025800e08c40c5800b004a029c05080ab015e1ffc40688010ff208cc40f82a50246178c2f581f7062605ac0008a270b8a298c1f7805a804b002c01280558ffe077c45d4025800e08c40c5800b004a040c1198055020e08c40b681db03be24120cec1db1119015602a82310316047c0918a4d1002237c01882a503ee184450985ff0676222c52a81db01c62334141802704260672081c18b057e040c406864714d61fec07587fc820708c40b681030ba90afe118818b023e0f2c40682a503ee18443098a130c420cec15f89c70ff90f2e1f9810384622b02012c0070462062c012810304660f2c083c80d10020a9453585e303ee1ff40b58613144e12ac5038a63020e1184246882113b220641ee88228797001c00583f3031617b453580b301ea09760ef88968207009400382310316040c40687f9054a17b453581f7016e1ff430987fb02a6188409982bf02f1040e01280070316040c42e85ed14d602cc557884882070094003800b03be040c1e5825c8207002c0ef8025000e040c1e5c133064325840c585ed016e21f2012c00b000e08c40c5811f004a0c8411983f1101a1fe440082a5024207dc3fd8611144e00dc5098a6300ce)) (q (ReplayFast.packedGroup 6 0x8dc536442f8a0e15ac28144118af6167a1d2c3a50a4d016e004800300b510262c085370b3d1016202892f124a13cc4984405880a266427a899a880b13dc27c89a287f308ac4f643f78b5a07021fac18704720702074c0e9090a038a1f9c9e70c6d00be017809d00a50fc600880171352111a1ebc4cf09fd0c361868576879711c43dd434b8cd2015c32d43498d22142c34743458b0a16421a0c5890b490b4e28882d284ab0e5412a8398867f055405c433d8642158c28f433b898e139a19cc057077d0cc613e80db05290c862478464862f0c941968018862b003455843138b12169a01ec13d00790c1e1ce89a4860306cc27441ef898207bc1ce852480ef0f5c03b42fb891e119a153c1ef054d064e0c981950aed0b962bb819505650b8e1148a4e859f02bc21242bf846e053c31542a382b60aac08a429f81560554042425d8156055c0424251847a087c119c18f040908864d381e4842b0ed41d9883a815b093c16e409f815a027c42041f78a3a00920fac51d0a8502e61228084816b02d405c882a83e708a40c4820f03e507161ee84f3069906de2a6825882b305640cfc0c301e504ce1f38132833b056c1558245059d05fe29082b703da0ab20bac13505d905be24d853d0b3d05b625f84e082d70a7c2cc40ed83560a42073c0ed001a039a0b4c57109cd04e612282d4826f028c2124133860a0d62091c33100220ce2090c5910ad613a208fc1b70529041e1368558820b06cc14b41038ae213a4273804106020cca080c32909cd03fe247846881f709b417840f1899a132c00c40eb81be0a5206ac1b3052103260ff8528818b132427440bb82ce04aa05bc4c10a490286216846a811b2894315408b87b21852044c03b00cd01de17c837100b501261f58151009211bc0ba84a280df008c0498a7080cb133c293405b869a18a40234059805e019a024c46f019100e62a484f30a81009e0a580ee804b083c0c489f4803f135c0b7401d848209c2005c309060e15da003c00b000e0074043806f004e00944038091012a0224468894510a617d445b801f11fe076449c401f90f2007c0c3803904820554553894312920dc427b804b13e6070201cc187127e00ac4498939026e03ea015c33b13f206fa012c00b004a009e00e806d010e001c005802701220254044802b1162230c42580390bea21ba01cc039111222ec0a982e9062d00e605a8a9313f203ba015c01d004e0224048806f010e001c005802b109a00e4024885d02aa0b9c5328107109101260c582a503ee1844509833b01d6212201cc83f016e00e442e815505ce090400f8a310b72012c1c288648073062c15285ed03ee047c3088a13067601dc07d816c805700ac01b801d004e0254048800700de00e420488e88073062c1a28a0a805700740138007001600ac04a809100da01bc043803910e223a446e801f016e09040c582e311da012408f85eb05460b3c04080590b72176402580d506c20df41b8843f11ca239c01d83c9121901660c58a030b56288417983491435012612082e311da01241be837111ca239c2f08aa68093062c02580490b7213c42d58a3105e602041a4835f11cd00e6036806f010e0b9c0aa864f00722a5c1208155016e0b9c0c5831280730554173810710d900ae00e8027012a0244003818b00de00ac46f887111d20a9405b801f03ee184451a8a390b620bcc0258a2106c20cf4278805511cd00ae00e8027012a01bc0438007001600ac01c887d016e007c4b0818b054a07dc3088a35147216c40258a2105e60d8419e84f100aa259a01cc08700de025401582e90072054c18b4039810e01bc04a802b007202dc00f805903ea062c037898300b6004401d897506fa012c2dc8a030b56288417a84f104aa25e202dc13700de021c0328067041a0f2404684dd12e901660c582a503ee184451a8a13147216c4025833b14420bcc1b0833d09e2228c02ac3e306b100e64e6886c8057062c4bf8883054a02dc0fb85ed0c22047c509833b115203ec4b440278016015400e8087000e002c02c802b0072009c3fc808b1002202c532819d0ff9009e0ef80bb03be021c173815503b605e408f83cb13f601bc42c8905115a023c013821312d202341c684dd114100e6015805b14ca00e202dc08700b6077c46e80990bea25a202dc133014100ae015805b0a721fe404588010796294a02dc1df00b602ee42c808b11b9016e0ef808705ce055402d89eb1391016e0aa82e7010e2a5c1e588968057021c01587fb0176016c405806f00da02dc0c585eb054609041718a1f0ffa0b3c0b1844b104102ee0aa82e70c9e041c3fe402b810e01bc05d81df0482062c015815f11ba02644b48aa70c4e08340f986250c26281c13182cf054603c444384f9110100ae037808711ba02644b481db120a225c017818b017221f401580c50c22297c0f940c5831628e42d88a2105e613c44db82508177028408f83cb05ce09040ef80c5112d02860aa82e7005e0cfc0bf405980b2001c00e806f001603fc05d80a081ff077c4b0818b00de17a202cc0070016007404380590642001c0c5800b003a021c02c81df101a190c3fd40a1831620343fe82a50201016602c82bf13a5016602c81df00b71fec090880080b3047c07d81df007327343fe401d8016007401c8059127222dc02d887914ca224c0ec88ff0042) (ReplayFast.packedGroup 6 0x115436240a1890a0282085c1a303620062069c3410ab2034c2ab40a182161dac22a80a10f0109be1378325883a1572085c4510e760286085832501421b62085c10b064a1b72085c32508f6121c08587830ee211943b0410b88f60c9408580f9090e06a438b833303360a142b3861286671d041998732821712142c2847b064a042c13982790e4e0a140cd8716816f0e7405b43ad8502193a192c0a1068a11ec24383250da61ba420a86bc864b121c1a283ad0d0e102c2b18a4b064a269452e82b7085210b407c84bd097e0abc3c7856f0a0110b62c18a4b14ba118c15b85d8882b158c349440b860e1bd21d6c47b0d150c9652e864514950c8601781e485cb0b9432742fb8982148213fc3e9094506ee205841483530a742ca410b8c9e0acc0098017087a064a050c47b0e620d1405040ff859e02bc041827081ab020421240a18142163439a40a181fe0c9405080d502161d1206ac0a101aa121422887cc81ab0c9406a867e8143028439a832501aa19ea050c48701421cd424280ff064a035439c842d064102862438735064a121406a869d014215bc2c840a18142172206ac27901a9042e13c81310f3209fc273810b09d1035614e80d48217042c530410387c20eb207fc4850d6e121c07f8325090a040c39987ad0f661ec413c842d0f7e03e43a44103890a03fc35d80ff08ba1aba07fc48501fe1b1408184530f41040e21684530f461e9c24c89ae81ff0ec4242832501fe09e43df810b035206ec22b83b10f3a1e7c1ce851f0f36161c08141bb890a0ec419280ff04f21efc07c81a90f7a0bea0d4c4850d861174359413181ba06ec14a41038262040c14a8577099606a207fc0ff0e8e1d143a0839d0b7a18a207fc48901fe1cf41ce85bd0c9103fe22e80ff0e59122639b845d0e5511a614d859881ff0e7407f845d0e5d0bee17d845d0f550c96398834506490cce1ce846909121732192c47b0e62121424384eb0b0e0cec21f859300820ccc19284c30cd50cce02084c706660bf40e7850489d7121c275873f090a17b407c858114ba1de22c0c7430ee6124c2c0474381fe0bec1ce875e89d71cfc24285ed01f213ac52e87d689d71db417d877482730acc09c82ae865b0cb4275473f8e7e0d14398473f8e7e17b63a185c909d209cc2f6473f821a03e424284870f861f043e3873f0da11f1e3d987bd0fa51f1611e82ac8f831f043d6843113551f0e3e387cf0fc21cfe21687488e6311ec39a43ab87d20eaa050c0f901411a7639885630e7d0c8634e80f904ff1724190827f05020c5a3d7c40f0aad1cd624284870e6a1ebc3e184510fa11ebe3d784510f011ebe24287c90f9a0c1c3d7473588aa1cd22a9c3b50aa51d2624c84668e6b1164242876a81430bec0508735073a1d223dfc743137a193c0078017066613aa3dec42d13550bee21682fa8f4b06d42774799899a132c33547438ae6133432744c3802610f426146b78d6e114439dc4590d9d1ade39d84550d6d1cee3e4845b0f311ade22987a48b93193c2e482b288cb0e7423246a786a210ba33ec4590cf90bbe17681d905dd1a763a0873313561d12329c653055d19ae32980190216193a32ac655130e12cc4714655895e12b4470465384fe0a0400c4643858a0bb2309c77113561d822b8c2ff0755158e1ce80fe898709fc266857682ff130c29d817f111d158624985708a4b12642b8432189ce184c27740ff891e03fc19080f90ac6158429285a303da190a232c43108c919460cc84ea87770fec02b83ba825b04b408b464f85661efc157436d86fe0de41b6898a834b13340d284e8834f13340d384e88c9b0d1c21744ed89da081a324c73f0a3e1cea323c2d50559191607c8643856e0ac231dc4590f8913b626684ec8c53147c3a145818a7616042cf4443863a110a313c2070559189602b885a89ff15bc2b984fe8c4317e4316461984da0baa309c573137918461378a9e8c13104c2ab42dd8be60b72186c30b0619147e261853b0a3d17fe0e985588bf710642ab45f780ae086a1dec057077917d61f683ba8be709242ac45f18146019a2f6c199050917ae0f585e980b208922f1c3e10ab509a613485588b5f16bc221442b81a210ac22145e1860a0f9c1d54465893211922efc5830932168a2eec08105a90476009811c882b105404245db84ce08922e4c1950b91176613985d8864f0c9c19d45d981f20aba26fc4bf0a12137a2eac42d0885174e0b384b48ba307740ef82248b9b16142d245cb81361ef2276c18f09d9105e20b855e8b93063c27445c78a6e223a2e2c0d1051116ee0d784ee8b6f06bc27445b184ce157a2d7c567050d131628584c4836f026c0db403987ba00e2015c237005512461b78490867b14cc19e429f84820a7a116c09704590e861ec83a082db14240b64105853204122d6c279055916ae12189ac8afb077c2ae44f989f2016a2b8c5830b3d15a62b685908a8715cc282453d84f20aba1fbc20f1395016e02d83f688d725b44b9851d1279027640d836f08d5016604e805889a7134c00c453985660b5a214c19108510c7e016837509ba0c7a061c0c31489141e26a83a30a4d140e0ff822289cb153c4df44c58afa163a258c97112d6147449d44a5849e0b8224dc36d06f22042248c37b070a2632246c231144111be40e8363102d11ae1c08385132d10fe26384e88867)))) (q (q (q (ReplayFast.packedGroup 6 0x1fda11dc83703ae1fdc42285fd0b8218743338839047620a40a9882d05b60fe4423466782be20a411dc23b108d192e227884287f308bc1fc45fd908a18e404986728bdf0114025809506fa0dc4420883b137220f22cec15302a217bc41442f587a62a0211dc5fd07ea1fdc41c823b0b3a20b40ab884307be192c010882f039a0bd404988348c97055c42183df047604ec50480930c73150441a459d8b3a21122fec163018517be2f7882a8b3b211c3fb80911072150441a854b045a186c3ba8a3514ee20ba2a0c1d3106d0fe62a5825885eb04ec17a8a0886d320e40af81631052030e22588428067021405c8227048e09044198831106a062c25481c101260fe430580c30c1a0e0c01988410a3a0da441f449784720f341f583e307ce15144218841107e0e0c04a82f9092e101a17ac021033d071641d82f5038900d601a83f583ae20da01ac3f5006a21140528053071a0e2442085fd10790fd64228831108e20ec2a08379028e0fd22a0c8450a9615c21fac82f0e760fd21acc36106fa0d6417e883a895313d442342a5848620cc11f8835108e089c041807f01360f542a685d714c6183450085410a8a14742cd859d107e210c254846108e220ac05a82a50211172e2a685ca80bb08a410786f500ba07c2316c44f036d188e02687f6833f20dc0e7882e814f029c042413d827604fc09e8829033e20aa310c14d0292199c414461f87aa211a174c2e9106d185e04a80468bfb211c0048571906a14660ef8836892b026c2a784068783002442243af841e095a0e2c4f310761cec1b281c50c4214521b5c09b04720dac27c43ab878215c2061c06d09ea1234305860d046a146c28e883f01861ee211ac2b70a9613d411580330a7e0f541ef859b1082210c0b182350006062c41982450d8a1fdc02385c10c3a28ec16a42358a9613d411581c10c1618144f28518828713d411a40c3827601cc06183ed06d2027c416813d02860eaa1b4c3e70a9613d411580b91066062c24685170c16280c107860d0b7220bc2a0851b0bc20f0441d806f0fee051e0ee8836818701cc4208009107a0da40a380c31071051e0a781470757210c238882a86d30c141f3854b0f760ebc1d8851b080600cc2fe8638818704ec061882b028a03dc41440c388e2210c0a680c310510be61e78a8e85e729b441441b781e620a201cc59b094d002617981b709e60da4117854d01360f44004834d0c5a28942fc85fd0c6e14642a284070c560af424b89e480131534117809b09e60da41e880090c6e192c31584070a8a12542c182bd0b45002600480050a9a08bc04d82f304ae0834279836907a228d451c8623008e070428c87f710620744417820f106610a428d80390c1e18cc3b642f389e60da4117854d01360f4430d86170c3e28943078601038a00e42a286d1080e0bcc17c84930a360ec441f83ab10851dc641a822f01360dac27c88310ee21dd60e788368ee320d442284f306d615341e8809b105e008402385c10b8617e430085190edb1164203474f87ba211a3a6c13b01ed199e0ac882a8cb3099c13b46298eb60aec3a745678c521a6225ec4bd0576159c3a344bd8eaa117c3ab43b9897a19d21dbc66d0cb2034433343b38766220c1db884087670ee41d9883e87e702541f984e08e9712742d244e18766138211ac239151d07d611a81f48223044429e47498566056c15646298c521a0a3a3c2bb0e99045606381148d4302a43504745806a014a2fac5f50ab91d0e21283988e830d7c1c7473f84ce156239ec16705c113a60ee84e88a8715bc2a1473b905e137441d47398b120f5a13bc1ab0445033e13b80cf050d1bb633b868901a2196a2b2c50b0dd90f262b2828481130f24044456388be1b6a290c5630a421b8a30cc2990c310bee12482fa8e6f141400c4735899e16242804733858a0baa37ac6f514ed1cc626785288e5f08dc0e144f987ba13e2396c3e306b91cae23081168e4f064c4ea46f594fa094a36bc3870379108e03c8081084515c61f08570866b003400a83348da704fc52c80ee8d5b03dc07a8079001a014a338c3e7060a0d7a1fac4f507ea182c3028514811b02341a6800913d9199635686e302ce19920f0c02f03c113861e7840289830fa41d444bd88b219c21e1c4bd0ce90bee26082fb09c104de1e181368da3026c54c431f87660c7a362c0a902c60f92104c243010906561048205032a149a361c3fb09691af604980468193133c06442fb85f606640f682228d670ca419d41b7845e06da357c1af087d1a86018805281a7034c189469d89ce069418b467b82ee19ae16482c701090c0626383008c9315b42b780ca8c8b09842ae462985761a02244c4550911184e2d5864c823b047410245ed847a08122f1c27905250bfe17f80188bb30bfc2f183a886170c2c1d445cd8932124c3e845c985760b7a266c2fd0b01132e27485730996133414a858581ae00622c0c27b04fa0062268c4d10d55159e22f874a8ac7124c24c86d08a43122c36b451f8b1615da282c0bf018215da275c2750e99132626485b689a71324294412585820492268c4550d41130e22a86c2897f0fac1cb445388a61b3a25ec4550cd9122622d879488a7114c35c446589020282231c07b00f20b5222ec2fd06b503ee14c80fa887b042c148442d8932167a20ac4d109a5102e08682ae8667) (ReplayFast.packedGroup 6 0x20cc000848d140616e40268035070a1fda002c05b108e00d43fb802700562a2c04a883d039a20bc03b80f3000902561e6823f004e00ac55383eb06aa210442180950036025c00c4095806a1fdc11f802b154e21041c18549012a185c2e18601095a101a02dc05b057d01de01a87f70042009c0158077107e0fa4316884280b7211c01a87f7005608e404c8a91010a20cc000848d140616e4054883d07ba016a054c0350fee0d640544099847200d43fb802b01060f34077805b107a2a9c1f583e71082210c41f854907060be404c8149029e062c415883910660aac1288187105d016e1b8805a81df00d43fb8237000902a601a862280e7006417e8305107620fc1ba84e0806b15c40a3884701de2104054802b027a0f8c042882f00e621142a58227012600d441684f5030e070428b8a39041e186c419822d048a20e209ec847107a03bc42088450a96051c1c681c481df01cc013802b036e03bc01a882d027e2114049837f0c3e08ac27240ef806a12cc41640c3906a153c04983e7108e20fc0e5818d032220bc0fb883281670e0c11783cd0b962a0410a801b05fa0062038c54107d620d41af82fd1076008c182883f07020fcc036c54f1089012e0498656808720a40a582f2800b20a40498835012a2104015804300022a9c41e8091105a021c00281810c950016049883501220ba441640018fee024c41a8071047e08f44238831106613d42468001107a0dc400240018fee08dc4148093106a08fc418884709ea08f4419848d140616e430389d1012a210403680ef0002012c1b0837d037a20ea045c02b041220cc2e0861d0b72183c0428a8b048e20d442388390126152c1ec808b07f20af40fa4033908e02cc41f88310fee0e1c41d836107c60fb401583d900660214043809f028604f44164033908a20c427a83d90fee008c015807b006620e40b08833047a20d4049814302961d3441440b3906202d43fb83871076008c4228361108e13d405980c3106a08f44198161891a280c2dc804a8187211441884f50fee0924049806f0a9607942dc85c10332280c30e848d0436095a059c3871076008c422836107c60fb40158085154e06ec043809f106a1784023882d0a96146c2dc85c10c1e187411a822d107101d62198830804f009c41e8237034101ce1fa88308073008c04a83f3080620fc1d883ca804f08dc414802707d6030a013c01506ae0d8401389d10b7e01cc3fb8039106201d441a8093009902361c3884514e620ea03ac02b048208fc024c08d108d00e603987f7004e27442df85e513e20d840b08049007220d4038824080e7009c2f38601006a0e2c416884100ea20d430f824080730d840b08039008d012635e8039800606fa013c361046e20a40158027107202cc0368073029a04fc421882d006a1fdc02488310072027c0e1c23b108d00e6120883502c20054015835f09e2070c423860b0a9a180430684070a8a12ac01c4049848e0122059c237105202cc0774027846e20a40598026848308dc41480b3053e08fc120823d108e20c441c8833108a13d424689f10bca009a14fc23710520584059802b010a021c055882d027e283a024c02b010a08dc4148015029a04fc0a28843105a20ac02480c7053d0afe2a08830853f063c1af41438286211212cc02b047700cc4224237805603da0c7c4fb09fa15da0b0c84702c208bc31c4161906202d611c8846813313d411c81c10c1618043068496812f004c01581b709e2025c0e38830812f025c11c83d5012a06144f64097829a04fc0a58843105a20e41f5829e811b0f541ee8841154e20f203ac3610966211430f8494800b182c501862f0b720d34002804a805700ac3fb807506c2023404c883c80eb01d44208095012e0f4c42180b507be1fda05ac0751082025c1e9884302c620e40b0882902ae20b40ae80b5012a12cc0c786d2812f025c1b44099810201e411b409780ea210404a8097013108de1ab821f8022014a0c7c2db0ae1026611d883100ea210404a813b046e284204ac095013217f204bc4f1011a20f403a8841012e1fdc01a882d04b20e24422883b0966023441e867100ea210411d8831027601fc41f83b305ee100431b86350c66299c3188615063e0e7c118822b105e146c4198835031e087c1034259811a20f4040835c812f0afc422408d811a20a40b084491085023603a884107a208ec418813b011a20b404c844f1086058c0ae8839016a08dc507408d82ae192a03ac075106a00ac28c87f680eb211401587f7006a20b411d8831027608ac04b807506c20e2c41e84f7011a0f6c4218161034311344144075810201e403a842708fe108a03ac02b0fee21140a38075071a1cec27786b482a70d7441e40758a8e00ac3fb838d108a1cec11d8831105e061c12481e300561fdc01a882d012e08ac4228079107600b41b2883d00a600444db84f10382180c3058a390b6a181430d81a10a260964141858d05b20a82015c845047620c403a8091105a054c0a88155105220ac41c859d005617944e8800313e216fc2f784f10e5d01d603a82bf847620c41ef8843070a013451a82bf1072057c22588288ccf133c280407580ea211a1efc23b106204ec0b08163105210cc41c407580e201d411d883102760f7c421816105e50bd61c182f4847718e411d8093812e024c2fec82d006a)) (q (ReplayFast.packedGroup 6 0x3742c2413d84f204f2075c1ab01d505760d980c48293052444e415b84f2102a0a9c5750525054633585a6829f0e2422e414d8b4a0b5a0a5c46d07d20c2a0a4c44b089a25ea0a3c7db0fd21f9c3f2833d0fa905161a884fe828715dc21d84390031050626b81fd0a5104fe22a86cc8197044c21d80ca822b056c1548114827b0b14156413780621cda096c7210e46171c38f411f8d12115434b411d8fde1fd428487e8812b1d7435c4093812a024a071c0e3034e0c5a079c44908962262078c56f0ae61402077c07d010205e206bc1fd032d023e04780d6811306bc13384ef0abe022411240e389ce03c40dc84ee818f1bfc063870081af0ed41e78a0c818f0aec38740c3818623542a588f48187153c2a488da81731b7c35481670cc102d627582868167031c08d40b18b9a1f62051c3e1026d022605180888157022c229403388e200ca054c38b0d410296135817305e1027e1cc8141072d02660ec8558812f01dc4d382ac812b02543f6853b0fe1025629985370fd5024e3f787f50a621fca046c0570439022e22d84550d61021e101819680ef091c0e5407584d60bc2039c5890e95003e007801301c901c6052833e80df1eec4da839080db02f408b4067806e17c202ec03700cd016e2e687e2809b005c283820a809706b42ed404984c21562023c69d034a03c418b87a4808b160414a4043898e0cb2020c0150022038a01cc5630c7500d601586e108a21b3a019c15d04fd00ae22c8332804f09f406b811e804b0ca40b48446804303dc324401b82c6129a004c151023a178c05e812c80070f4c0a7861480030024418854100060002004c0b50001000e41a822f108d000600080030012187c04f4009800600d400480010162008441f882d0e9e20f400d8033068d00861ec88468037067c01a87f7001220d4000808700f600ac53b85b90b8228f430e801b10660fdc01088388037170430e85b90c1e002441a8001010e269c2788847108a152c1fc8257045a0b64106883908c610a42cd851b0a7d0026001800100f600ac024400584f20a52001c2371052006c02d8001003600142dc8a3d046e20a40a2882b0012000c4188025106a021c03d80350fee009c0158039106600840cf4039854605cc0ce40218312017200dc0031062009441a8001010e00d43fb8a090036008c01080431075000e01c882f030e0ffc00280028073009441a82371052000401a87f7000604fc416809f000a16e42e18a030c0200e441e836b108d00e60008237105204fc416809f029a210c0a2882b00fa00d43fb8027008a010441d806d0071010602082fd003206140e084f1028101160008237105204fc416809f006a0e043fb4005800208dc414813f105a027c0438035000a1fda001c001010e01f401a87f70c2a18ac50485b91472000c02681c106c20d0c2788152804b08dc4148001015620b409f80af1082021c01a87f70c2a16e40024009846e20a40008087006a1fdc41c814b00ea18e40008087006a1fdc11b88291072052c03a8237105220e40a580350fee000404386150b72002441d802500360084021c82f031a000403d80350fee009c0e584f100320bfc17e883f107a16cc4224025846e20a441c814b006a1fdc00080871411002601a87f7004600040438035008a1fda002c38100990006004883d000200141f5862110850016004883d006a1fdc00082371052052c41c80250056070a000c043108200940008005106208ac01a87f70126011c41d802306ee2a02023c025001220f40008005106208ac04982fd0c56012c004883d06b613c4023404b806a1fdc00083610095016e09f882c808f00940008005106208ac0498a10808700140158001108e011c41c8831045600d43fb8093004e03cc0214047801220f41f18025006a09643fb4025801220f40008005106208ac01a87f7012600ac1e68237008620e405c88330c3e21040128847137220ec01180450b72211450184f5091900960158009107a211c1ec883f079a000400288310456024c01a87f7046e010c41c80b9106613c42468347140616e40464009908e00d43fb8001000a20c4115809306de13e2002c001049200d43fb8847004a210400287711079001602d8005108e00040128841048e20e41218833044e024c01a87f7108a0e0c02381c9105e04cc004405b800a211c0008025108215341ea82431066091c41c8227012600d43fb802700560d84023882f031a0f0441e884500b6210c03884f101e620a40a582a480b700d43fb8027029e0bd430a801b0c6601ca023c021041e062402385b90b8228f430e81f303e2016c12982b90a6a1852012c005048620cc4238001012600d43fb88450a961dd4417802500b6146c28e861b107e28d41d5806f107500260c68001006a1fdc00282431066211c1138083004e20fc28e808b00de20ec020801905fa0c0c41e852f06e213cc0e487a8800b00ac0028841142a20fc03b8009107901de002884100562a92004c005108200ac00483e5108500264228001006a1fdc42384f3045e18842d94005800209240158845010a001406180091079001601a87f7108a00040498027005601dc41e83eb07ce211c421883f038e03cc00280b280ef0004004c009108d016e11483ae800b05344144001906a211415f84a9108e00d43fb802b000a20c404c8a91010a) (ReplayFast.packedGroup 6 0x98c10285730a5208be039869683cf0fa42d241e18522079c13d81ca839b08e4118894c819f033c1c2837906fe20520c9c49109360782067c0cf06f60dcc41240cf902e0e044c7409b819e064c172809b00d9033e13c864f019e01b20dec1bd08fa0732116c6d509321bea115ca51149107362348095839a0252114c4210139089e4eb82f0838b16040e241cd8eba07320a9c153088d08860ea85428297287c0a5421d803e14a210ac29b05e1084601f81f481c71bc407186ea841f005400880e4841709e4002864f007e06520fbc1e900ee0baa0c6c2f1031a0baa0f0c49108dd073622b86e0838b068414941bd88d202aa0dac0831465006e0b18a9d0035038e0b686e480cf019c1124027804e0852044c2670369009e044802701c506d61118225134e07820d2c1c50ddd065e22a869a82f7071c0cb41318e92191a084c03f066d040618d83190d7502ee23e80aa81170684085829680eb0a642ba8437086a10f2039c001007315fc2c7400382060e3a000c0030002040423e81090003000404586b300710006000802a8073000405d84850006143401c800180e61204000407388fa06cc21f80030a1a0712035c1631535010e14c858900e601d2000c0bb000211f40de4001817611f400080030a1a1a42001c0030d290006093808b02120c9c357804300d6039c34480d102f60002021c1b5008504260848511033d02ee01580bb0a1a022c0e681a509060ca42dd8130839b069404586b30055069608080ba83171164346416f80b20882098c4770e161df43b2871b0f1e1dcc1ce83ba822715943c44109800604fa080c511038102ee00181a6816b11543e54069865213ba024c58b0a09000e39f8002808f0e5c1cc8351066d00961338659134e06ac0fb400d8c521e42001c0bb001a022c23e80030652011c13787af009226ec276808500d2116401280cd016a19f2001c00308b21b6428586da8177022c2fd802a80d30a04166810f0569003605d84810176121408480bb0902040405d808b001a058409881b309950036089810101761194001857f011616341dc803904de011c0d2800d041601a408382d1054212f42d08857126e13d410882131236253c0e6890282c315cc13d827d062e139a089c4870175040605d84850176120400181128177022c2fd81b7011600ac2bf81610202011c0d280250ae602f432781070d0605bc05d416180060d22089c0390a16070206ec1130759032e14080ca8007000c24280dc82570cac191858081f7034c0d881a3018d037600184810055034e148829701ba1602063c1610b020a4a001c0d30006196a05dc0c705be168c25787088007000c02bc58d08fa047a001c58d0006015c13c80fb006a120c09582b7055e03e434680bb02f70d2c343405781f6015c0b7c5670257278c34641098ede117c3c140fb8d06015e001808b045a03ec30c826d02aa015c23e832502f5015e30c80fb02aa015c0ce818a819f01fc103809a801f09ec007409b858616b202bc0fb0c32055420c8645033a0b5a001c08b019e0c9c069833b062210fc0cc836109e2151c26d85150c7e190431881090cfe1c9437e87130e52015c2bd83bf077a02342fb809b073a0e6c1d082290822000c2d041098116033c3598109024f11543824109824e022c1b084f10a8e033c26d85150bf210fc19d831101a60c9c35981990116042450b82490b8a1c54046875e8213171438a875f0ede1dac0848755045e02342fb83ef07fa0af41714127819e022c19d8311064e1acc136855f142e0fb4093865d08be1c12093c20f08be042638a83390ebd033e067821b08fa19f2067c0cf0436089c381870d08ee11f438383070e11033e069822b0436089c278854701160d8409385150f1a1d8c38c87870eb21904302857b019e015c500821d05c2172416f812b0496093415e810902de175a10ec16708fa1dea093c21b024e116423e8716824f089c115819b051217cc10e808d024e0b843a9422d86260b24116422b843611f411381c10cd209b4045819b046a1d9c2fb81ed14820a143a8827304560ab211ac19b04da11dc34380570bee08d44f7839d0d1508d628e85f484570b0c160822a845f1d544f1876a845b09b4163822b837e1572113c4830437115434442158cb206ac13389a706420892045c75d08fa022a107c71706721d8203ac5a702a219ec03a41fd82160012077c0ef097507de2f481e483eb1414072407b80f6020c21241f3859e278421241f18cbe059c36d41d989161f7a0e2c4550d91070e30881e48383116436c403186560e640188446837f103c20e8084834303840d041bd88aa19e20dcc267142d06de22c86e2835b106c1cc411b817a046a0d3c4590dbd068606d8018833f1154363417782ee01d20cec2790f6e0a640d889bd0bc6065605e80e48323186407d818d82aa062e452817a82d30f5c1f380648297056429e413d827a169a019c5a70b5215bc2b58033055d04f60a58168801304f40044189891612d2053c1e3014e079a007c00f05290026162829900121ccc321811104d605ea0adc2c502b6002209ec47500130b1429e813d04f20a64399864301da097c0044187849e1cf20c2c9d50a51060617d8550829709140ca814b0e4d05a629581690a5105e639c81738f7601920a5c56d02961692019c0330a4d05a626a84c082c3))) (q (q (ReplayFast.packedGroup 6 0x36c01181a109060c8c23b800b00f202043a1402381b605f416881a1064611dc08d80f50942159c2908977117e238c407889d0122008c0c1406b851a04ac0a9405b83421354217851e800711f4001403d8b3200f405540518f76149a01ec47d0079010e398861300c900f62cc8094803701fc03c82708017045c09c400983e21a92001c001139e11dc1688567094214844b1400180061204001847f0006000414c8177037a006c005849d081a010c0d981ab001206c4028847d0b020a4c23a80cd035212ec0b2803d024e130c07e8196807b1bcc36a869f0dce1afc0f786748037000414c800302ee002402181a3003615ac0d58185007a12742d4404380a2000414c800300860a5c3db856f0ae609ec2d38137058e0782028c00100120a640018177002a004423e80e5052615bc00dc5a702a20b1c164849d0299002e33582eb04be006a001c00103520a6400181a30362023c00081a9014e005414c8001001615bc1498003036206f402880e5020e0c8c241839900b60e5200dc66b010a0bb40ab85a88017000414c80030036068c0d881b3037a169c16382c9001600640e280c70b02014414981f50182277c03581bb072e0d4c0c7866b04d607a2035c315008e0e540df805b87c607ca005c00b000206a4053400b81260a640de80010006006c02885a7059201d4191800b0526120c23b857300b6089c25185a480b709ac0a8834f0726040c187400b837a0c8c146800b0729014602881db044e19ac175401b800606ac0d180010532006c2b7829300d603ec0ad80a502ea275402d866a80d700040d48035000606ac00082990362006c2b782930012068c0de810701b6120c2c4806b13aa0872035c2ed05d6275c0ed82cf013d016e1d3808a803700040d480350532000c0d181b1037a071403a832309aa15dc1468446800300040de826d142e006a000c2990002006c14b81b1052606f42b78593020a11f42c081450d2e066402d403d82ee0bac177825f02e20212000c01b0902006c01e847d036206cc0d58199053205dc0de80e5045600040ed82eb05e2166415b8155011a0b04092847f083611d418a838f07d60d4c02d806b0259023600d803d08fa06cc14c800103b60bc40d880e5002a05dc046863d066d023601e801b053200040ed82f10972023401e801b08fa0a6400081db05d606d40de81b101ca00543a0408d853200f400081db05d606ac0d189d50b321cc411740778b06168a000c03d0366006c23e828d035600040ce847f037a06c407280bd0566080403b841b062a0e640de406b8cc608b431286be800300f40d8801b034611f407280bd03560a64146800105d60bc44ea81550a72091c0f4405b834a04fc0b6819e800300f40d8801b08fa039400a81ab053206cc0cc81bd04be094402d806b08ea0002035c25f00d60bbc25b84bf04b9000600a800102e2106c1cc847f066d00062cc8249002a12ec23f89b50a56038c23580010f6a1bdc04686e680b70a6400d81bd0b32097c0bb809b02e20bb40b1847500b5026e042841b06a60e5a02dc01b097611fc4da852b045d00f600d81bd0f6e15bc2b9847d090207d4027805b04c600f202dc29903d500f60de87b70ae6006c13d8299139e11f42b7848103ea013c00882110b2617b401e81b508ea11fc1d4852f045d00f612f82ed02e206b200dc29900b60a4c2f1856f0b26006c053819080370a6402d82930ade164c053809b0532016c2f181bd000606ac14981b10b02068c4ea8145003615bc2c985730aea06cc08a80b1060a11cc297818d14a200f4000811d0a421bdc20486ee81630a6402d85e3031a0a640de800300b6178c149809b036a15bc2c981db006a120c09582cf0725029e242803481370a6402d81bd052615bc2c98003036216042ba82eb0136133422380348137076c1ca8323006901c61d1852c807b0b640ed82e709421484434882711ee00f4465405b853201c402d813505e1022e26a852e80e3022c04d8003051a016c0d880e5017a00d400181a305320854175818d03ee275c03882b28137022c14c85970069022e02d8003051a068c0d5829900ea036c04580a702d611dc2c5818d0aee135404d40a781b6000c0d18299011606f41a88323072a0744217405b80b612140b5803480b7000c0d181b10532016c0e2809388d200d2047c1c50069023628485110e22023438f4077858614f202fc3c7066d016e00181db051a06c40de801501ca01d4191816b000f0e541a883090a3d000e14c81bd052e0a442b7857304f608c409b800304da18640f1814500ed000e14c8297052215bc11881bd00a2000c003815105e204d4113402d80b6122c0584007853200b42428006805b0a6400189cf0319000e00184850532001e148856f0b2600d2001c299052209ec14b856f0ae608c409b81bd009e01442ba805f0256000c0a8834f03ce0c3a001c299037a08c40278291052e017c0958263148e15bc2b9827b026e08844e7825f040a07542c981610aea120c23b84a1016614a4001830f069e173c053813b000e000408e87930b9a12c2003c007012600b40a34007834e06dc003802d0a6e14cc22c87dc805b24cc4d08991122a253443581cd005a084c0474007800e14cc4cf40038ce2000a0a3c79313de051a110c351044108c614c81eb05320a442b785930532097c4e7829104f6) (ReplayFast.packedGroup 6 0x460a084cf0b120044145803702850046398804500c20824007c49f0681001e003847f0056120c003c00500e606ac00b89cf000e034c00c80110111001e002801504ce015c2bf800f0382001c2c740178b1a005c24080a6802f00140d580170032099c033855a8033086c0078022802f086c002801703560a542ba8446802f00140d582950ae601cc00b826708ee17642934017800a06ac14a807302561a142b98091002a077c23e8228802b00140d5822502de09da002c005001f06cc0628072800b086c23e8073002a086c2c6800508ee0004241800f0ad614a429385590aae17b400b89b4802b008c10d400f827a1692002c001007200cc16582cd0aae06fc04a400180060a7400081b3018a08ba000c001001e00142b3400f80320b740078001009a000a007c0010032003c00a847d0372122200ac001003200140078073007a1a8c26286a4801f1a34001829d08b21a5a005c7830e8e1d5a002c0190036002c013800b000609e414e8005090203ac01a40058016006400d80250906002c0d580050032099c1128037008e00fc00d8003053a083c07284d90091002e005848500161204001829d0069002e00a800b036613bc0628069001e082a005c01b04f2000c14e800b00e61bec377817f0f25002e00180190132000c00c80050016007c0ef85588017006c0008003053a11dc005401f800a083c00a80190c12042400a801b000a083c12a401580060064010801f010a026400c801b04f2000400a847d001d005604b801500a2070a00fc003053a02ec00f402183ba15f43508004803f0064001809900060a7400d8279000a01d419880e1043a007c10185270342162c186401d8c9e0144036401b800609e400c829d004201cc00d801d0356099c240847b000a089409782af005a0adc03b86fa803b006c010846480370064027801b0356099c002822504de1574209805c80370c0400c800301320004001829d004201cc027801904f2006c217878b06a60d44002801d06620684070841502f607b4241847700e61e4c3b480b70eed00760028279001e193c02881950c220072027c0190e7e021423e8019000209e4010801b085e000c04c804e80a301fc1038748809f09e4002800f041e00541ab40218006006404c804f00061cc41018005004200640278003053a17ec01a404f8006006403285ff0c99006600c807300060a7434b404783f6011a026c29d0d5500660ae8018808f06ac13c80010262096c111403f84f200040d581ff0a06096c098401980060a7434b8019004711f401c400b84f2036c070800b003e1d2410180228033000c00c829d0d2e15fc2c780070226143405a403b82b204e40af82ae804726a428f40218342024c1a8842f03ae0e5200cc003053a0064117401d809e079200dc1c9085204c200cc0030032121414e803e8033000c00e81ab00360a5413e827b0ade133c046850100ca05140e981d70032089401d8063073201bc23a80a2803b000c00e848308ee00840e78173085d008600d8023099e011c0104023811a006c00e8483000600140e7814b099e0144002402181e20a5200ec4cf003a0084011804d01e2011e2d58528804702340008003053a06c40ee8567008e0fb4011404d80360a52010c01d099e14a401085ab0ade199a010c01d0036133c02683a50a5216ac33382950466042c03f81190041014621783510216032c028401d80060a7400d800503ba06c40a5801d006a073c0468047000a133c217850106a2042c324810f0a52080420d401b8036000c14e80df007f120401a401b8006006c0eb805b011a000c147828b0036075c01f829d00be00042b3847705a2020423e817d0dc2128432a408188fa069c0e082d3036d017e06d80870d4e020202dc0a9085d0076001829d08fe00d200dc00305160a3c046801b003a00fc06d80e10906016c19183870116023c0d0405b872a0d441a9847d059e07940e381a0807f000c14e811e803b0074222805a8073069c0e085110071007602d820f007e0cdc26783c50a4d006e001828b051e023400e803f010e024c107805f0035024e19181a0810f133c043401b803a00fc064808d041e0cdc23c801b072d00760468395011a024c001828b01920a3c14e800106a2016c1f6801d03ca07240c7847d0836271408882b70047026c1e184d10046067c288813e81370f0c2688555027e1bda02dc3990119006e001828b051e00044e2818f03ca006c02d40938192000c145828f011a0a740008399003a07940e3839506a2068401a40918266149a047c4cf038e035a00ec0af003a1f14138401581060054313408d810a11f40464087838e021a046c003053a02aa045c42f099e071c2d582ff0a5d0216001829d012902060d081fc80eb000c14e86b680b701b409c40038006120402d401581061772008c011002a005c10e807501da06ac13381f9028a072c0f140758bda1562038c509030101ae18280fa809b0134038405b800612142cc803480870db4021898f06ce2632021c37306c6265a01ec5fb0085000e2cc8003023d008e05686f6800f1444089400388fa000c0d881a3007a008c2cc800703b61562003c06b052606844d48323000d008e00181b1034626a401e80030046074403582930362068c24184770b3208bc06d805b003e0142011c003034600f4000806b0526)) (q (ReplayFast.packedGroup 5 0x15bc006803b00150036006800b800a05ac1a282d1090a11f40be8021004e002c2b386548017002c00c400d800a16442b6848308fa1214010856f0b0e15ac2cc84e903ae003401880010006008c00d804301d2003c2938012804700142c8856d090611f424280210ade161c2b5859909d2075c0068031068a0c8c0a7802301f210c4233804b0099008e32982b7000a1644242834508fa05ac01080270b0e006424584050d2100662ef866505be1e5a006c005068a009c0b580190d5a010c19a874500f2118c39582af001900560238556800f10b43324003800e001423e802109060c442c8856f0ad6161c2db80150dae00fc39f8005068a009c0b5800300f60b5407b8033055a1a4434689a7080a123c0124015800a16442b585b70b0e16c400a801d072e027c00880230d21009637484df0df1008e347869500461a4a00ac0590ba1001e0028485090600040288015009e16442c38007004901462cc8004809f00140ee85910b0e009200ec0050b22161c00e40338ace00ca026c49903b100fe00285bd000a00fc34a8047820e11f4346803d07da121434c86830cb6124c2e9403f88fa00fc2848483068a05ac3be875b0eca1e44249804d090a1c2a01fc3450a8e11f402383290f0a1dec3c6803f0ac1011e2a3847d008e108419787848057043434540138056004a026c1670d85012e224844b0251010e1c780430d09007600e868480931644002402584aa0092010c4770d1500361688021001600342458404808f143c342402f833600ba022c31b0d0900160028696808300140b58696807f1e3429b8788806f03140cc8036807b00141a28696807308642a98522804b0094342401d813a117406740138026036405f801c805f0f24271401f8d0a007c141847f090211f423a8101076e19b42ea866e803f11f424084db0d0a09a401c812304ce157c20f85bd003e064c017804b00a500e61338416806f134c0f68216806b16bc1888651051100ce44f844d12f900b62cc8099024100ae00980dc80531b0437c83fb0dc5009e23084a0804b033c02a8192804714c4038402181e6052200fc02906ba1cb4077401b8ad2111a00cc35d06b601f410f4017818623cc47d854d11b1005602083f080230f9c293400f88c21eea002c0570315000e03c80d48003001400180050b2a0002003c1df0bd1001614e80018d2e1634000847f090600d2000c005035600440398001000e01942c487350e7205a40bc806b0bd609940078a8a802300140398001000e0504267858903560044283873503a6089403187370089004600280730002001c032858903561cd439c816902f20c1400881d30449) (q (ReplayFast.packedGroup 4 0x2410685b1002e106400940098cee00bc33440078c12000a002c005000700f434c8003000e000433b800903321a242e284810cb500260018001007a00340058695001e19dc00480150dda00d42b58048801303140048681002209d433482a70d2500262c184870d2614cc334824f0b421a1c15b8525007207b4004400f801a06bc00740078d2a00f434c800b001a00f400386690d1a02b40c380110cb600dc0504007800e14cc2b0868c800f000c106800d09b6132400384510db90036006848100061a2400bc4510d190036000865b002e000c33b80e70d1e0054068842b08fe00342e284dd00161a340b38872802f005432d80010cee10ac06884410d1e110c343401580061a22002c02d0009004e00f8004802301042b3400f82420012006c04102f9002e0208682800f1b1c003866c801300ac158400789921b2a001c00502d6120c23e8485004216642c883450af2161c013817d002a000c00483ed01fe001c005800d0932122c3cb84a50e39003647b88d70a9623e2005c1890efd002600285910b32121400a800302d611f42c385790ad60d140108483001600741cb809f010601f40088271000e00140b5817d068a009c00b8a1d001a1b7a003c0b90012199429b8006801b00140b5817d091623c42cf8028801700142c8816b068a) (ReplayFast.packedGroup 0 0x1000600143474003802a000c022831d000e1a1a001c0030cee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18659 : (runProg 6 (evenMask 217) (s18659,get4 s18659 0) p18659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h44 h46 h54 h58 h61 h64 h76 h84 h91 h107 h110 h116 h119 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u3 := (R (R (R (R Z3989 u12 12) u27 27) u76 76) u91 91)
  have u67 := (R (R (R (R Z3990 u12 12) u27 27) u76 76) u91 91)
  have u5 := (R (R (R (R Z3991 u12 12) u27 27) u76 76) u91 91)
  have u69 := (R (R (R (R Z3992 u12 12) u27 27) u76 76) u91 91)
  have u43 := (R (R (R (R (R Z4804 u12 12) u27 27) u76 76) u91 91) u107 107)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s18659 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6787,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1064,Z2052,Z3498⟩,⟨⟨(R u71 Z331 71),Z7152,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1280 121),(R u126 (R u110 Z2390 110) 126),(R (R (R (R Z4799 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨Z615,Z7516,Z615,Z615⟩,(R u65 Z1694 65),(R (R Z2661 u116 116) u119 119),(R (R Z4953 u27 27) u91 91)⟩,⟨⟨(R Z809 u76 76),Z7784,(R Z809 u76 76),(R Z809 u76 76)⟩,(R u44 Z1836 44),(R u57 Z3029 57),(R (R Z5492 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6871,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1114,Z2077,Z3610⟩,⟨⟨(R u71 Z363 71),Z7266,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1443 u76 76) u91 91),(R Z2448 u107 107),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨Z653,Z7606,Z653,Z653⟩,Z1736,(R (R (R Z2741 u54 54) u61 61) u181 181),Z5310⟩,⟨⟨(R Z888 u20 20),(R (R Z7848 u116 116) u119 119),(R Z888 u20 20),(R Z888 u20 20)⟩,(R Z1897 u5 5),(R (R (R Z3233 u61 61) u64 64) u191 191),Z5680⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6896,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1163 71),(R u44 Z2138 44),Z3794⟩,⟨⟨(R u65 Z422 65),Z7377,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1581,(R u57 Z2512 57),(R (R Z4858 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),Z7661,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1771,Z2848,Z5390⟩,⟨(R (R Z940 u3 3) u20 20),Z1951,Z3357,Z5761⟩⟩,⟨⟨⟨Z285,Z7016,Z285,Z285⟩,(R u84 Z1215 84),Z2295,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨Z486,Z7456,Z486,Z486⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R u71 Z749 71),(R Z7735 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1818,(R u57 Z2940 57),(R (R Z5457 u27 27) u91 91)⟩,⟨(R u84 Z1017 84),(R u71 Z2007 71),Z3425,Z5849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6833,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1073 u69 69),Z2056,Z3505⟩,⟨⟨(R u7 Z335 7),Z7182,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2401,(R (R (R (R Z4803 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨(R Z625 u5 5),Z7540,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u65 Z1701 65),Z2667,(R (R Z4959 u27 27) u91 91)⟩,⟨⟨(R u1 Z817 1),Z7797,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1848,(R u121 Z3055 121),(R (R Z5496 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6884,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1132 7),Z2082,Z3642⟩,⟨⟨(R u71 Z367 71),Z7278,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1485,(R Z2453 u107 107),(R (R Z4835 u12 12) u76 76)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z7620,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,Z1752,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R Z5326 u27 27) u91 91)⟩,⟨Z899,(R Z1919 u69 69),(R (R (R Z3261 u119 119) u125 125) u128 128),Z5698⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z6911,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z1182,(R u44 (R u43 Z2194 43) 44),Z3818⟩,⟨⟨(R u65 Z431 65),(R Z7387 u119 119),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1589,(R u121 Z2538 121),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z7676 u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u43 Z1779 43),Z2884,Z5414⟩,⟨(R u84 Z950 84),Z1963,Z3375,Z5772⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z7034 u116 116),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1223,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R (R Z4769 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨(R Z490 u76 76),Z7474,(R Z490 u76 76),(R Z490 u76 76)⟩,Z1649,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z4893 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),(R Z7754 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1824,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5462 u27 27) u91 91)⟩,⟨(R (R u84 Z1021 84) u116 116),(R u71 Z2018 71),Z3441,Z5862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6856,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1079,Z2067,Z3521⟩,⟨⟨(R u7 Z339 7),Z7221,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1336 u94 94) u122 122),(R u43 Z2406 43),(R (R (R (R Z4808 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨Z641,(R Z7555 u116 116),Z641,Z641⟩,Z1712,Z2677,Z5049⟩,⟨⟨(R u65 Z849 65),(R (R Z7817 u116 116) u119 119),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1866 u108 108),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R Z5502 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6888,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1141 7),(R u57 (R u43 Z2095 43) 57),Z3663⟩,⟨⟨Z386,Z7301,Z386,Z386⟩,(R (R Z1497 u94 94) u125 125),Z2463,(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R u110 Z685 110),(R Z7631 u119 119),(R u110 Z685 110),(R u110 Z685 110)⟩,Z1759,Z2826,Z5363⟩,⟨(R u84 Z904 84),Z1924,Z3321,Z5725⟩⟩,⟨⟨⟨(R u84 Z186 84),Z6965,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1202,(R u44 (R u43 Z2243 43) 44),Z3825⟩,⟨⟨Z459,Z7428,Z459,Z459⟩,(R Z1601 u91 91),(R u121 Z2547 121),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z7691 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1794,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z5427 u27 27) u91 91)⟩,⟨(R u84 Z999 84),(R u7 Z1984 7),Z3385,Z5821⟩⟩,⟨⟨⟨(R u7 Z306 7),Z7076,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1232,Z2336,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z7480,(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,(R (R Z1658 u94 94) u128 128),Z2613,(R (R Z4898 u12 12) u76 76)⟩,⟨⟨Z794,(R (R Z7767 u28 28) u119 119),Z794,Z794⟩,Z1828,(R u121 Z2961 121),(R (R Z5481 u27 27) u91 91)⟩,⟨(R Z1044 u5 5),Z2033,Z3447,Z5869⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6863,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R (R Z1100 u30 30) u54 54) u150 150),Z2073,Z3546⟩,⟨⟨(R u7 Z343 7),Z7258,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1431 84),(R u43 Z2413 43),(R (R (R (R Z4812 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨(R Z649 u69 69),Z7582,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1724,(R Z2691 u20 20),(R (R Z5216 u27 27) u91 91)⟩,⟨⟨Z864,(R Z7830 u116 116),Z864,Z864⟩,(R (R Z1870 u108 108) u116 116),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),Z5665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6892,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1148 7),(R u121 Z2126 121),Z3694⟩,⟨⟨(R u1 Z398 1),Z7347,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1556,(R u110 Z2495 110),(R (R Z4847 u12 12) u76 76)⟩,⟨⟨(R u110 Z696 110),(R Z7646 u28 28),(R u110 Z696 110),(R u110 Z696 110)⟩,Z1764,Z2831,Z5375⟩,⟨Z909,Z1937,Z3351,Z5741⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6995 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z1207 u20 20),(R u44 (R u43 Z2248 43) 44),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z473,(R Z7442 u116 116),Z473,Z473⟩,Z1606,Z2556,(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R u71 Z742 71),Z7718,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1814 u67 67),(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),(R (R Z5437 u27 27) u91 91)⟩,⟨(R u84 Z1007 84),(R u7 Z1993 7),Z3412,Z5837⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7112,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1268 121),(R u126 (R u110 Z2382 110) 126),(R (R Z4789 u12 12) u76 76)⟩,⟨⟨Z599,(R Z7487 u119 119),Z599,Z599⟩,(R u1 Z1672 1),Z2632,(R (R Z4902 u12 12) u76 76)⟩,⟨⟨(R Z805 u76 76),Z7776,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u44 Z1832 44),Z3018,(R (R Z5487 u27 27) u91 91)⟩,⟨Z1053,Z2042,Z3472,Z6725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6800,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1067,Z2053,Z3500⟩,⟨⟨(R u71 Z332 71),Z7158,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1288,(R u126 (R u110 Z2391 110) 126),(R (R (R (R Z4800 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨(R Z620 u5 5),(R Z7522 u28 28),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u65 Z1695 65),(R (R Z2662 u116 116) u119 119),(R (R Z4955 u27 27) u91 91)⟩,⟨⟨(R Z810 u76 76),(R Z7785 u116 116),(R Z810 u76 76),(R Z810 u76 76)⟩,Z1837,(R u57 (R u43 Z3030 43) 57),(R (R Z5493 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6873 u119 119),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1124 u94 94) u118 118),Z2079,Z3613⟩,⟨⟨(R u71 Z364 71),Z7272,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1447,(R Z2449 u107 107),(R (R Z4832 u12 12) u76 76)⟩,⟨⟨Z654,Z7612,Z654,Z654⟩,Z1740,(R (R (R Z2743 u54 54) u61 61) u181 181),Z5312⟩,⟨⟨(R u84 Z892 84),(R (R Z7852 u116 116) u119 119),(R u84 Z892 84),(R u84 Z892 84)⟩,Z1903,(R (R (R Z3234 u61 61) u64 64) u191 191),Z5689⟩⟩,⟨⟨⟨Z141,Z6898,Z141,Z141⟩,(R u71 Z1167 71),(R (R (R Z2161 u46 46) u58 58) u170 170),Z3795⟩,⟨⟨(R u65 Z424 65),Z7383,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1582,(R u57 Z2518 57),(R (R Z4860 u12 12) u76 76)⟩,⟨⟨(R u7 Z714 7),Z7667,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u43 Z1773 43),Z2849,Z5398⟩,⟨(R (R (R Z942 u3 3) u20 20) u27 27),Z1954,Z3359,Z5766⟩⟩,⟨⟨⟨Z292,Z7022,Z292,Z292⟩,(R u84 Z1219 84),Z2313,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R Z487 u76 76),Z7458,(R Z487 u76 76),(R Z487 u76 76)⟩,Z1637,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4888 u12 12) u76 76)⟩,⟨⟨(R u71 Z751 71),(R Z7738 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u44 Z1820 44),(R u57 Z2945 57),(R (R Z5458 u27 27) u91 91)⟩,⟨(R (R u84 Z1018 84) u116 116),(R u71 Z2010 71),Z3427,Z5852⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6842 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R Z1074 u69 69),Z2057,Z3506⟩,⟨⟨(R u7 Z336 7),Z7196,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1317,(R u43 Z2402 43),(R (R (R (R Z4805 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨Z631,Z7546,Z631,Z631⟩,(R u65 Z1703 65),Z2668,(R (R Z4961 u27 27) u91 91)⟩,⟨⟨(R u1 Z823 1),Z7798,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1851,(R (R Z3069 u91 91) u107 107),(R (R Z5497 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6885,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1135 7),(R u57 (R u43 Z2086 43) 57),Z3645⟩,⟨⟨(R u71 Z368 71),Z7280,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1487,Z2454,(R (R Z4836 u12 12) u76 76)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z7621 u116 116),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,Z1753,(R (R (R Z2769 u118 118) u119 119) u125 125),Z5355⟩,⟨(R u84 Z901 84),(R Z1920 u69 69),Z3317,Z5704⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z6926,(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,Z1184,(R u44 (R u43 Z2196 43) 44),Z3821⟩,⟨⟨Z436,(R Z7395 u116 116),Z436,Z436⟩,Z1594,(R u121 Z2541 121),(R (R Z4864 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z7677 u119 119),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u43 Z1782 43),Z2885,(R (R Z5421 u27 27) u91 91)⟩,⟨(R (R Z969 u67 67) u91 91),(R u110 Z1965 110),Z3378,Z5774⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z7036 u116 116) u119 119),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z1225 84),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z4771 u12 12) u76 76)⟩,⟨⟨Z491,Z7476,Z491,Z491⟩,(R (R Z1654 u94 94) u128 128),(R (R Z2610 u116 116) u122 122),(R (R Z4894 u12 12) u76 76)⟩,⟨⟨(R Z780 u12 12),(R Z7756 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1825,(R u121 Z2955 121),(R (R Z5466 u27 27) u91 91)⟩,⟨(R (R u84 Z1022 84) u116 116),(R u71 Z2021 71),Z3443,Z5864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6857,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1082,Z2068,Z3522⟩,⟨⟨(R u7 Z340 7),Z7232,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1337 u94 94) u122 122),(R u43 Z2407 43),(R (R (R (R Z4809 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨Z644,(R Z7556 u119 119),Z644,Z644⟩,Z1713,(R Z2688 u20 20),(R (R Z5193 u27 27) u91 91)⟩,⟨⟨(R u65 Z854 65),Z7818,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1867 u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z5504 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6889,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1143 7),(R u57 Z2100 57),Z3689⟩,⟨⟨Z387,Z7314,Z387,Z387⟩,(R (R Z1498 u94 94) u125 125),(R u44 Z2472 44),(R (R Z4841 u12 12) u76 76)⟩,⟨⟨Z689,(R (R Z7632 u116 116) u119 119),Z689,Z689⟩,Z1760,Z2827,Z5366⟩,⟨(R u84 Z905 84),Z1925,Z3322,Z5737⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z6976,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R Z1203 u20 20),(R u44 (R u43 Z2244 43) 44),Z3854⟩,⟨⟨(R Z461 u12 12),Z7438,(R Z461 u12 12),(R Z461 u12 12)⟩,(R Z1602 u91 91),(R u121 Z2548 121),(R (R Z4877 u12 12) u76 76)⟩,⟨⟨(R u71 Z736 71),Z7699,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1797,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z5432 u27 27) u91 91)⟩,⟨(R u84 Z1001 84),(R u7 Z1986 7),Z3386,Z5822⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z7080 u116 116),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1235,(R Z2347 u125 125),(R (R Z4781 u12 12) u76 76)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z7481 u116 116),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,Z1659,Z2619,(R (R Z4899 u12 12) u76 76)⟩,⟨⟨Z798,(R (R (R Z7768 u28 28) u116 116) u119 119),Z798,Z798⟩,(R u44 Z1829 44),(R u121 Z2962 121),(R (R Z5483 u27 27) u91 91)⟩,⟨(R Z1046 u5 5),Z2035,Z3469,Z5871⟩⟩⟩,⟨⟨⟨⟨Z35,Z6864,Z35,Z35⟩,(R (R (R Z1101 u30 30) u54 54) u150 150),Z2074,Z3547⟩,⟨⟨(R u7 Z344 7),Z7259,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1433,Z2415,(R (R Z4816 u12 12) u76 76)⟩,⟨⟨(R Z650 u69 69),(R Z7588 u28 28),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1726,Z2719,(R (R Z5217 u27 27) u91 91)⟩,⟨⟨Z882,(R Z7831 u119 119),Z882,Z882⟩,Z1877,Z3211,Z5667⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6893,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1149 7),(R u121 Z2128 121),Z3696⟩,⟨⟨(R u65 Z415 65),(R Z7356 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1557,(R (R Z2505 u108 108) u128 128),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨Z705,(R Z7649 u28 28),Z705,Z705⟩,Z1766,Z2836,Z5377⟩,⟨Z910,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3352,Z5744⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z6998 u28 28),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z1209 84),(R u44 (R u43 Z2250 43) 44),(R (R (R (R Z4736 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨Z476,(R Z7443 u119 119),Z476,Z476⟩,Z1614,Z2560,(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R u71 Z745 71),Z7720,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1815 u67 67) u107 107),(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R Z5438 u27 27) u91 91)⟩,⟨(R u84 Z1008 84),(R u7 Z1995 7),Z3413,Z5841⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7122,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1270 121),(R u126 (R u110 Z2384 110) 126),(R (R Z4791 u12 12) u76 76)⟩,⟨⟨Z602,(R (R Z7488 u116 116) u119 119),Z602,Z602⟩,(R Z1680 u161 161),Z2655,(R (R Z4903 u12 12) u76 76)⟩,⟨⟨(R Z806 u76 76),Z7779,(R Z806 u76 76),(R Z806 u76 76)⟩,(R u44 Z1833 44),(R u57 Z3019 57),(R (R Z5488 u27 27) u91 91)⟩,⟨Z1054,Z2044,Z3473,Z6742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6812,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1070 u69 69),Z2054,Z3501⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7161 u116 116),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u126 (R u110 Z2393 110) 126),(R (R (R (R Z4801 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨(R Z621 u5 5),(R Z7525 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u65 Z1698 65),(R Z2663 u116 116),(R (R Z4956 u27 27) u91 91)⟩,⟨⟨Z811,(R Z7786 u119 119),Z811,Z811⟩,(R u44 Z1838 44),(R u121 Z3045 121),(R (R Z5494 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6876 u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1128 u94 94) u118 118),Z2080,Z3633⟩,⟨⟨(R u71 Z365 71),(R Z7276 u116 116),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1461,(R Z2450 u107 107),(R (R Z4833 u12 12) u76 76)⟩,⟨⟨Z657,Z7615,Z657,Z657⟩,Z1741,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z5316 u27 27) u91 91)⟩,⟨(R u84 Z894 84),Z1905,(R (R (R Z3258 u119 119) u125 125) u128 128),Z5691⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R Z6899 u116 116),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,(R u71 Z1169 71),(R u110 Z2180 110),Z3799⟩,⟨⟨(R u65 Z427 65),Z7385,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1583,(R u57 Z2521 57),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),Z7673,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u43 Z1776 43),Z2850,Z5399⟩,⟨(R (R Z943 u3 3) u27 27),(R u110 Z1955 110),Z3372,Z5769⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7025 u116 116),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u84 Z1220 84),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R Z488 u76 76),Z7462,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1638,Z2596,(R (R Z4890 u12 12) u76 76)⟩,⟨⟨Z758,(R Z7742 u28 28),Z758,Z758⟩,Z1821,(R u57 Z2946 57),(R (R Z5459 u27 27) u91 91)⟩,⟨(R (R u84 Z1019 84) u116 116),(R u71 Z2012 71),Z3428,Z5858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6850,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,Z2061,Z3517⟩,⟨⟨(R u7 Z337 7),Z7209,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1322,Z2403,(R (R (R (R Z4806 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨Z635,Z7552,Z635,Z635⟩,(R u65 Z1704 65),Z2671,(R (R Z4962 u27 27) u91 91)⟩,⟨⟨(R u65 Z840 65),(R Z7801 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1857,Z3071,(R (R Z5498 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6886,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1137 7),(R u57 Z2089 57),Z3649⟩,⟨⟨(R u71 Z369 71),(R Z7281 u116 116),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1495 u94 94) u125 125),(R u44 Z2459 44),(R (R Z4837 u12 12) u76 76)⟩,⟨⟨Z679,(R Z7622 u119 119),Z679,Z679⟩,Z1754,(R (R Z2770 u118 118) u125 125),Z5359⟩,⟨(R u84 Z902 84),(R Z1921 u69 69),Z3318,Z5710⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),Z6940,(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,Z1196,(R u44 (R u43 Z2198 43) 44),Z3823⟩,⟨⟨Z440,Z7405,Z440,Z440⟩,Z1595,(R u121 Z2542 121),(R (R Z4865 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),(R (R Z7687 u116 116) u119 119),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1788 u3 3),Z2888,(R (R Z5424 u27 27) u91 91)⟩,⟨(R u84 Z997 84),Z1977,Z3382,Z5784⟩⟩,⟨⟨⟨(R u7 Z304 7),Z7047,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z1226 84),Z2332,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R Z492 u76 76),(R Z7477 u116 116),(R Z492 u76 76),(R Z492 u76 76)⟩,(R (R Z1655 u94 94) u128 128),(R (R Z2611 u118 118) u122 122),(R (R Z4895 u12 12) u76 76)⟩,⟨⟨Z782,(R (R Z7757 u28 28) u116 116),Z782,Z782⟩,(R u44 Z1826 44),(R u121 Z2956 121),(R (R Z5469 u27 27) u91 91)⟩,⟨Z1023,Z2030,Z3445,Z5866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6858,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1088,Z2069,Z3524⟩,⟨⟨(R u7 Z341 7),Z7242,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1339 u94 94) u122 122),(R u43 Z2408 43),(R (R (R (R Z4810 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨(R Z646 u69 69),(R (R Z7566 u116 116) u119 119),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1717,(R Z2689 u20 20),(R (R Z5212 u27 27) u91 91)⟩,⟨⟨(R u65 Z856 65),(R Z7821 u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1868 u108 108) u116 116),(R (R (R Z3120 u108 108) u122 122) u128 128),Z5588⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6890,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1145 7),(R u121 Z2117 121),Z3690⟩,⟨⟨(R u1 Z389 1),Z7326,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1499 u125 125),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨(R u110 Z691 110),Z7637,(R u110 Z691 110),(R u110 Z691 110)⟩,Z1761,Z2828,Z5372⟩,⟨(R u84 Z906 84),Z1928,Z3325,Z5738⟩⟩,⟨⟨⟨Z247,Z6986,Z247,Z247⟩,(R Z1204 u20 20),(R u44 (R u43 Z2245 43) 44),Z3866⟩,⟨⟨(R Z462 u12 12),Z7439,(R Z462 u12 12),(R Z462 u12 12)⟩,(R Z1604 u91 91),(R u121 Z2550 121),(R (R Z4881 u12 12) u76 76)⟩,⟨⟨(R u71 Z739 71),Z7706,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1803,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z5433 u27 27) u91 91)⟩,⟨(R u84 Z1002 84),(R u7 Z1987 7),Z3388,Z5826⟩⟩,⟨⟨⟨(R u7 Z316 7),Z7089,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1242 57),(R u126 (R u110 Z2377 110) 126),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R Z7482 u119 119),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,(R u1 Z1663 1),Z2620,(R (R Z4900 u12 12) u76 76)⟩,⟨⟨Z799,Z7770,Z799,Z799⟩,Z1830,(R u121 Z2963 121),(R (R Z5484 u27 27) u91 91)⟩,⟨(R Z1047 u5 5),Z2036,Z3470,Z5872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6867 u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z1102 u30 30) u54 54) u150 150),Z2075,Z3550⟩,⟨⟨(R u71 Z361 71),Z7262,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1435 84),Z2435,(R (R Z4822 u12 12) u76 76)⟩,⟨⟨(R Z651 u69 69),(R Z7591 u28 28),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1729,Z2735,Z5297⟩,⟨⟨(R Z885 u20 20),(R Z7835 u116 116),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1879,Z3231,Z5668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6894,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1158 71),(R Z2131 u107 107),Z3756⟩,⟨⟨(R u65 Z418 65),Z7364,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1563,Z2507,(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),(R (R Z7650 u28 28) u116 116),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1768,Z2839,Z5378⟩,⟨Z915,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3353,Z5745⟩⟩,⟨⟨⟨(R Z270 u5 5),Z7003,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1210,(R u44 Z2253 44),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z483,(R Z7447 u28 28),Z483,Z483⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2576,(R (R Z4885 u12 12) u76 76)⟩,⟨⟨(R u71 Z746 71),(R Z7721 u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1816 u67 67) u107 107),(R (R (R Z2929 u116 116) u119 119) u128 128),(R (R Z5447 u27 27) u91 91)⟩,⟨(R u84 Z1010 84),(R u7 Z1996 7),Z3415,Z5843⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7131 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z1271 121),(R u126 (R u110 Z2386 110) 126),(R (R Z4792 u12 12) u76 76)⟩,⟨⟨Z609,Z7495,Z609,Z609⟩,(R u65 Z1689 65),Z2659,(R (R Z4937 u27 27) u91 91)⟩,⟨⟨(R Z807 u76 76),(R Z7780 u116 116),(R Z807 u76 76),(R Z807 u76 76)⟩,Z1834,(R u57 Z3020 57),(R (R Z5489 u27 27) u91 91)⟩,⟨Z1056,Z2045,Z3489,Z6758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6823,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1072 u69 69),Z2055,Z3503⟩,⟨⟨Z334,(R Z7162 u119 119),Z334,Z334⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u126 (R u110 Z2394 110) 126),(R (R (R (R Z4802 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨(R Z623 u5 5),Z7533,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u65 Z1700 65),(R (R Z2664 u116 116) u119 119),(R (R Z4958 u27 27) u91 91)⟩,⟨⟨(R u1 Z814 1),Z7788,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1845,(R u121 Z3046 121),(R (R Z5495 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6881 u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1129,Z2081,Z3635⟩,⟨⟨(R u71 Z366 71),(R Z7277 u119 119),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z2452 u107 107),(R (R Z4834 u12 12) u76 76)⟩,⟨⟨Z663,Z7618,Z663,Z663⟩,Z1750,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R Z5320 u27 27) u91 91)⟩,⟨Z897,Z1909,(R (R (R Z3259 u119 119) u125 125) u128 128),Z5692⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z6900 u119 119),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,(R u71 Z1172 71),(R (R Z2186 u108 108) u122 122),Z3800⟩,⟨⟨(R u65 Z430 65),(R Z7386 u116 116),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1588,(R u121 Z2535 121),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),Z7675,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1777,Z2878,Z5402⟩,⟨(R u84 Z947 84),(R u110 Z1961 110),Z3373,Z5770⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z7026 u119 119),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1221 84),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R Z489 u76 76),Z7468,(R Z489 u76 76),(R Z489 u76 76)⟩,Z1640,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4892 u12 12) u76 76)⟩,⟨⟨Z774,(R Z7748 u28 28),Z774,Z774⟩,(R u44 Z1823 44),(R u57 Z2947 57),(R (R Z5460 u27 27) u91 91)⟩,⟨(R (R u84 Z1020 84) u116 116),(R u71 Z2016 71),Z3430,Z5860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6853,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1077,Z2062,Z3519⟩,⟨⟨(R u7 Z338 7),Z7220,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1328,Z2404,(R (R (R (R Z4807 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨Z637,Z7554,Z637,Z637⟩,Z1706,Z2672,(R (R Z4965 u27 27) u91 91)⟩,⟨⟨(R u65 Z843 65),(R Z7810 u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1865 u108 108) u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z5499 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6887,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1139 7),(R u57 Z2091 57),Z3651⟩,⟨⟨(R u71 Z370 71),(R Z7282 u119 119),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1496 u94 94) u125 125),(R u44 Z2461 44),(R (R Z4838 u12 12) u76 76)⟩,⟨⟨Z683,(R Z7630 u116 116),Z683,Z683⟩,Z1755,(R (R Z2771 u119 119) u125 125),Z5362⟩,⟨(R u84 Z903 84),(R Z1923 u69 69),Z3320,Z5715⟩⟩,⟨⟨⟨(R u84 Z183 84),Z6953,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1197,(R u43 Z2207 43),Z3824⟩,⟨⟨Z446,Z7417,Z446,Z446⟩,(R Z1600 u91 91),(R u121 Z2544 121),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z7688 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1792,Z2897,(R (R Z5426 u27 27) u91 91)⟩,⟨(R u84 Z998 84),(R u7 Z1981 7),Z3384,Z5819⟩⟩,⟨⟨⟨(R u7 Z305 7),Z7062,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1227 84),Z2334,(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R Z7478 u119 119),(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,(R (R Z1656 u94 94) u128 128),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z4896 u12 12) u76 76)⟩,⟨⟨(R Z783 u12 12),(R (R Z7758 u28 28) u119 119),(R Z783 u12 12),(R Z783 u12 12)⟩,(R u44 Z1827 44),(R u121 Z2957 121),(R (R Z5472 u27 27) u91 91)⟩,⟨Z1032,Z2032,Z3446,Z5868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6861 u116 116),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1098 u30 30) u54 54) u150 150),Z2070,Z3545⟩,⟨⟨(R u7 Z342 7),(R Z7251 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1340 u94 94) u122 122),Z2411,(R (R (R (R Z4811 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨(R Z647 u69 69),Z7572,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1720,(R Z2690 u20 20),(R (R Z5215 u27 27) u91 91)⟩,⟨⟨Z859,(R Z7825 u116 116),Z859,Z859⟩,(R (R Z1869 u108 108) u116 116),(R (R (R Z3121 u108 108) u116 116) u122 122),Z5637⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6891 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1146 7),(R u121 Z2119 121),Z3691⟩,⟨⟨(R u1 Z392 1),Z7337,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1553,Z2489,(R (R Z4845 u12 12) u76 76)⟩,⟨⟨(R u110 Z693 110),(R Z7643 u28 28),(R u110 Z693 110),(R u110 Z693 110)⟩,Z1763,Z2830,Z5374⟩,⟨Z908,Z1931,Z3326,Z5740⟩⟩,⟨⟨⟨Z267,(R Z6992 u28 28),Z267,Z267⟩,(R Z1205 u20 20),(R u44 (R u43 Z2247 43) 44),Z3868⟩,⟨⟨Z472,Z7441,Z472,Z472⟩,(R Z1605 u91 91),(R u121 Z2551 121),(R (R Z4882 u12 12) u76 76)⟩,⟨⟨(R u71 Z740 71),Z7712,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1813 u67 67) u107 107),(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),(R (R Z5436 u27 27) u91 91)⟩,⟨(R u84 Z1004 84),(R u7 Z1990 7),Z3390,Z5834⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z7101,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u57 Z1245 57),(R u126 (R u110 Z2380 110) 126),(R (R (R (R Z4784 u12 12) u27 27) u76 76) u91 91)⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R Z7486 u116 116),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,(R u1 Z1666 1),Z2623,(R (R Z4901 u12 12) u76 76)⟩,⟨⟨Z804,Z7773,Z804,Z804⟩,Z1831,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5486 u27 27) u91 91)⟩,⟨(R Z1049 u5 5),Z2038,Z3471,Z6713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6869,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1103,Z2076,Z3551⟩,⟨⟨(R u71 Z362 71),(R Z7263 u116 116),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1438 84),Z2443,(R (R Z4824 u12 12) u76 76)⟩,⟨⟨Z652,Z7599,Z652,Z652⟩,Z1735,(R (R (R Z2740 u54 54) u61 61) u181 181),Z5305⟩,⟨⟨(R Z887 u20 20),(R (R Z7842 u116 116) u119 119),(R Z887 u20 20),(R Z887 u20 20)⟩,(R Z1894 u5 5),(R (R (R Z3232 u61 61) u64 64) u191 191),Z5671⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6895,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1161 71),Z2136,Z3793⟩,⟨⟨(R u65 Z421 65),Z7367,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1574 u27 27),(R u57 Z2509 57),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),Z7654,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u43 Z1770 43),Z2847,Z5381⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),(R (R (R Z1950 u46 46) u54 54) u166 166),Z3355,Z5750⟩⟩,⟨⟨⟨(R Z271 u5 5),Z7010,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u84 Z1213 84),(R u44 Z2254 44),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z485,Z7455,Z485,Z485⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z4886 u12 12) u76 76)⟩,⟨⟨(R u71 Z748 71),(R Z7722 u119 119),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1817 u67 67) u107 107),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z5454 u27 27) u91 91)⟩,⟨(R u84 Z1013 84),(R u7 Z1997 7),Z3422,Z5846⟩⟩,⟨⟨⟨(R u71 Z330 71),Z7139,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1279 121),(R u126 (R u110 Z2388 110) 126),(R (R Z4795 u12 12) u76 76)⟩,⟨⟨Z611,Z7506,Z611,Z611⟩,(R u65 Z1692 65),(R (R Z2660 u116 116) u119 119),(R (R Z4952 u27 27) u91 91)⟩,⟨⟨Z808,Z7782,Z808,Z808⟩,(R u44 Z1835 44),(R u57 (R u43 Z3021 43) 57),(R (R Z5491 u27 27) u91 91)⟩,⟨Z1058,Z2051,Z3491,Z6773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18659 ok18659)
